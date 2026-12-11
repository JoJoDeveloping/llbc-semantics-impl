# Architectural & Implementation Plan: Heterogeneous Sum-with-Borrows Loop Invariants

## 1. Goal, Flagship Loop Patterns, & Zero-TCB / Zero-`IrisWP` Finding

[`Examples/LIMITATIONS.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md#L48-L55)
(§2.1, lines `198–253`) previously classified loops whose accumulator switches
heterogeneously between borrow-bearing sum variants (`Left(&mut x)` vs.
`Right(())`, or `Left(&mut x)` vs. `Right(&mut y)`) across a loop header as a
declarative `LLBCSharp` theory limitation, and
[`Examples/OptionMutLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/OptionMutLoop.lean#L60-L102)
only exercised a pre-joined `if init_some { Left(&mut x) } else { Right(()) }`
entry state borrowing a single local variable `x`.

### 1.1 Core Architectural Finding: Zero TCB / `Basic` / `StateWF` / `IrisWP` Changes Needed

For all flat borrow-bearing sum types (`τ = .sum τ₀ τ₁` with `τ.flatMut = true`,
`τ.hasBorrows = true`, `τ.noRefInRef = true`, and `τ.noRawPtrRegions = true`),
the declarative `LLBCSharp` theory and unconditional Iris soundness stack
**already contain every required rule and soundness theorem** (`0` bytes of
edits across `LeanDev/LLBC/*`, `LeanDev/PL/*`, `LeanDev/ITree/*`,
`LeanDev/LLBCSharp/Basic/*`, `LeanDev/LLBCSharp/StateWF/*`,
`LeanDev/LLBCSharp/IrisWP/*`, `LeanDev/Translation/*`, and
`LeanDev/LinkedProg*`):

1.  **Heterogeneous sum-to-`.symB` coarsening**:
    `StateRelITree.toSymbolicWithBorrows`
    ([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L2161-L2187),
    proved unconditionally sound in
    [`IrisWP/StateRelSoundNestedLift6.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelSoundNestedLift6.lean#L1-L25)
    and covered in
    [`IrisWP/StateRelCompleteNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelCompleteNested.lean))
    coarsens concrete `Left(borrow^m ℓ_x v)`, `Left(borrow^s ℓ_x τ_in)`,
    `Right(())`, and `Right(borrow^m ℓ_y w)` directly into a single matchable
    loop-header value `.symB σ_inv τ` backed by a regionless (`regions = []`)
    loop abstraction `A_loop` holding the constituent borrows and
    `.projLoans σ_inv τ [r]` for each `r ∈ τ.distinctRegions`.
2.  **Symbolic `.symB` renaming & inter-abstraction projector cancellation**:
    `StateRelITree.substSymB`
    ([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L2188-L2192)),
    `ToAbsITree.symB`
    ([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L474-L485)),
    and `MergeAbs.projCancel`
    ([`Basic/RefinementBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementBase.lean#L245-L252))
    align `.symB` identifiers and cancel matching `(.projLoans, .projBorrows)`
    pairs across branch joins and `.cont 0` loop back-edges.
3.  **Symbolic sum branching (`match opt`)**: `SymEvalStmtITree.expandSymSum`
    ([`Basic/SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3355-L3373),
    proved sound in
    [`IrisWP/StmtSoundNestedExpandSum.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNestedExpandSum.lean#L1-L20))
    is already wired into `.matchSum` (`expandSymSumInfo?` and
    `symEvalStmtITree_matchSum_symB` in
    [`Elab/TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L1453-L1514))
    and `expandSymSumFallbackITree?`
    ([`Elab/TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L1599-L1635)).
4.  **Symbolic reference expansion & regionless loop-abstraction teardown**:
    `ReorgITreeM.expandSymRefMut`, `ReorgITreeM.expandSymRef`, and
    `ReorgITreeM.endAbstraction`
    ([`Basic/SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2592-L2661),
    proved sound in
    [`IrisWP/ReorgSoundNestedExpandRefLift.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundNestedExpandRefLift.lean#L1-L20)
    and
    [`IrisWP/ReorgSoundNestedEndAbsLift.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundNestedEndAbsLift.lean))
    expand branch payload references on demand and end regionless
    (`regions = []`) loop abstractions upon loop exit.
5.  **Abstraction loan cleanup & shared-borrow deduplication**:
    `StateRelITree.absEndSharedLoan`, `absEndSharedLoanDrop`, `absClearValue`,
    `absEndDupSharedBorrow`, and `absPerm`
    ([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L2064-L2142))
    discharge ended shared loans, plain residuals, and duplicate `.borrowShr`
    entries inside `A_loop`.

### 1.2 Target Flagship Loop Patterns & Explicit Scope Boundary

This plan closes all computable-checker and elaborator gaps needed to
automatically borrow-check, compile (`#compile_llbc_prog`), and prove
`.NotStuck` Iris adequacy for three flagship loop families:

-   **Pattern A (`Either<&'a mut Int, ()>`)**: Enters the loop at concrete
    `Left(&mut x)` (with **no** pre-loop `if/else` wrapper), matches `opt`,
    mutates `*p += 1`, dynamically reassigns
    `opt = if cond { Left(&mut y) } else { Right(()) }` across both local stack
    variables `x, y : Int` and `'a` mutable-borrow parameters
    `x, y : &'a mut Int`, and exits either on `Right(())` (reading or mutating
    both `x` and `y` after the loop) or via an early `if c == n { break }` while
    `opt` is still `.symB` (followed by a post-loop `match opt` or clean drop).
-   **Pattern B (`Either<&'a Int, ()>`)**: Enters the loop at concrete
    `Left(&x)`, reads `*p` via either `p := copy (opt.Left)` or
    `p := move (opt.Left)`, and dynamically switches between `Left(&x)`,
    `Left(&y)`, and `Right(())` across both local shared borrows and `'a`
    shared-borrow parameters `x, y : &'a Int`.
-   **Pattern C (`Either<&'a mut Int, &'b mut Int>`)**: Two-variant
    mutable-borrow sum loops in both single-region (`'a = 'b`) and two-region
    (`'a ≠ 'b`) signatures, dynamically alternating between `Left(&mut x)` and
    `Right(&mut y)` across iterations and mutating both targets.
-   **Explicit non-goal / scope boundary**: Nested mutable borrows *inside* sums
    (`Either<&'a mut (&'b mut Int), ()>`, where `τ.flatMut = false` and Stage
    2b's `noNestedMutInSumDag` guard applies) remain out of scope for Wave 1
    because `StateRelITree.toSymbolicWithBorrows` requires `τ.flatMut = true`
    and `v.mutBorrowPayloadsPlain = true` (supporting non-flat nested mutable
    borrows inside sums would require extending the declarative `StateRel` /
    `IrisWP` pending-projector rules rather than computable checker heuristics).

--------------------------------------------------------------------------------

## 2. Five Computable-Checker & Elaborator Gaps and Exact Fixes

### 2.1 Multi-Pass Verified Fixed-Point Widening in `synthesizeLoopInvariant?` ([`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L3273-L3385))

-   **Root cause**:
    1.  In
        [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L3325-L3355),
        `synthesizeLoopInvariant?` defaults to `iterFuel : Nat := 1`, and
        `widen 0 Ω_cand` (`#L3354`) unconditionally returns
        `some (Ω_cand, solveStateRelSteps Ω₀ Ω_cand)` **without** evaluating
        `evalBody Ω_cand` or checking that `Ω₀` and every `.cont 0` branch
        refine `Ω_cand`.
    2.  When `opt` enters the loop at concrete `Left(&mut x)` (`Ω₀`), pass 1
        evaluates *only* the `Left` match arm, widens plain counters (`c`), and
        joins `Ω_plain` with pass-1 `.cont 0` states to form `Ω_1` (where
        `opt = .symB σ_1 τ`). With `iterFuel = 1`, `widen 0 Ω_1` exits before
        `evalBody Ω_1` ever expands `.symB σ_1 τ` across *both* `Left` and
        `Right` arms (missing second-hop borrow targets, `Right`-arm loans or
        plain updates, and inductive fixed-point verification).
    3.  Furthermore, `checkStateRelWithJoin` (`#L3214-L3223`) tested
        `joinAndCollapse? Ω_cleared Ω_target`, whereas the certified elaborator
        continuation check `stateRelWithJoinITree?` in
        [`Elab/TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L1155-L1160)
        (and `evalStmtTraceCerts?` at `#L3942-L3953`) requires
        `solveStateRelSteps` either directly on `Ω_b` or after
        `clearVarsToTargetBotSteps Ω_cand Ω_b`.
-   **Exact fix in `EvalStmt.lean`**:
    1.  Increase the default loop widening budget to `iterFuel : Nat := 4`.
    2.  Define `loopContRefines (Ω_b Ω_cand : State) : Bool` testing
        `stateRelStepsReachTarget Ω_b (solveStateRelSteps Ω_b Ω_cand) Ω_cand ||
        stateRelStepsReachTarget Ω_b (clearVarsToTargetBotSteps Ω_cand Ω_b ++
        solveStateRelSteps (clearVarsToTargetBot Ω_cand Ω_b) Ω_cand) Ω_cand`
        (matching `TranslateITree.lean`'s exact certified back-edge predicate),
        and define
        `synthInitSteps? (Ω₀ Ω_cand : State) : Option (List StateRelStep)`
        returning `some steps_init` only when
        `stateRelStepsReachTarget Ω₀ steps_init Ω_cand` holds (trying
        `solveStateRelSteps Ω₀ Ω_cand` first, then `clearVarsToTargetBotSteps
        Ω_cand Ω₀ ++ solveStateRelSteps (clearVarsToTargetBot Ω_cand Ω₀)
        Ω_cand`).
    3.  At every acceptance exit (`okNow`, `tryPlain?`, and `k = 0` after
        evaluating `evalBody Ω_cand`), verify both
        `contStates.all (fun Ω_b => loopContRefines Ω_b Ω_cand)` and
        `synthInitSteps? Ω₀ Ω_cand = some steps_init`, returning `none` at
        `k = 0` if fixed-point convergence has not yet been reached.
    4.  Preserve `widenValPlain` (`#L3273-L3309`) behavior on `.symB`: because
        `(.symB _ _).isPlainVal = false`, `widenValPlain` falls through to
        `(v₀, nextSym)` (`#L3308`) whenever either side is `.symB` or carries
        differing loans/borrows, leaving borrow-bearing sum slots untouched for
        `joinStateList?` while generalizing differing plain loop counters (`c`)
        to fresh `.sym` values.

### 2.2 Atomic Multi-Projector & Multi-Borrow Cancellation ([`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean#L451-L506), [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean#L2245-L2347), [`Elab/StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean#L1285-L1387))

-   **Root cause**:
    1.  In
        [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean#L489-L506),
        `collapseMergeProjCancel?` cancels only *one*
        `(.projLoans σ τ R, .projBorrows σ τ' R')` pair when merging `A₀` and
        `A₁` into `A_new`, unlike
        [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean#L2317)
        and
        [`Elab/StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean#L1357)
        which call `cancelMatchingProjs`. On a two-region sum
        `Either<&'a mut Int, &'b mut Int>` (`'a ≠ 'b`),
        `τ.distinctRegions = ['a, 'b]` creates two `projLoans` in `A_if` and two
        `projBorrows` in `toAbsAuto?`; cancelling only one pair merges `A₀` and
        `A₁` and traps the second marked `(projLoans, projBorrows)` pair inside
        the *same* `A_new` (causing `Ω_c.hasNoMarks` to fail because
        `MergeAbs.projCancel` is strictly inter-abstraction).
    2.  Analogously, `collapseMergeCancel?` (`JoinCollapse.lean#L451-L488`) and
        `.mergeShrCancel` / `.mergeShrCancelWaits`
        (`ReorgAndStateRel.lean#L2279-L2311`, `#L2411-L2443`;
        `Elab/StateRelITree.lean#L1319-L1351`) cancel only one
        `(.loanShr ℓ, .borrowShr ℓ)` (or `(.loanMut ℓ, .borrowMut ℓ)`) pair per
        abstraction merge, which strands any second shared/mutable borrow pair
        between the same two abstractions inside `A_new` (for example, if an
        unmatched post-early-`break` `.symB` on `Either<&'a Int, ()>` merges
        `A_loop` holding `[.borrowShr ℓ_x, .borrowShr ℓ_y]` into signature
        `A_'a` holding `[.loanShr ℓ_x, .loanShr ℓ_y]` at `FinalSym`).
-   **Exact fix**:
    1.  In `JoinCollapse.lean`:
        -   Extend the `ℓ₀ == ℓ₁ && decide (EqUpToRegions τ_b₁ τ_b₀)` identity
            fast-path of `joinValLeaf?` on
            `(.borrowShr ℓ₀ τ_b₀, .borrowShr ℓ₁ τ_b₁)`
            (`JoinCollapse.lean#L93-L98`) to return
            `some (.borrowShr ℓ₀ τ_b₀, [])` not only when
            `!h_loan₀.insideAbs && !h_loan₁.insideAbs`, **but also** when
            `h_loan₀.insideAbs && h_loan₁.insideAbs` and the looked-up
            `.loanShr ℓ₀' w₀` / `.loanShr ℓ₁' w₁` payloads satisfy `ℓ₀' == ℓ₀ &&
            ℓ₁' == ℓ₁ && (w₀ == w₁ || (w₀.isPlainVal && w₁.isPlainVal && decide
            (w₀.sizeof = w₀.ty.sizeof) && decide (w₁.sizeof = w₀.ty.sizeof) &&
            decide (w₁.ty = w₀.ty)))` (matching `collapseDup?` at `#L548-L563`).
            This keeps `p ↦ .borrowShr ℓ_p .int` untouched across intra-arm
            `if/else` joins on Pattern B (`Either<&'a Int, ()>`) instead of
            reborrowing `ℓ_p` and collapsing `(.loanShr ℓ_p, .borrowShr ℓ_p)`
            into the same regionless `A_loop` abstraction.
        -   Add `collapseElimPlainVal?` to `collapseStepAuto?`
            (`JoinCollapse.lean#L613-L621`) dropping any marked `mv ∈ A.vals`
            with
            `mv.mark.isSome && (mv.val.hasNoLoansOrBorrows || mv.val.isSymB)`
            (certified on the owning branch during `solveStateRelSteps` via
            `pickDeconstructAbsStep?`'s `.absClearValue` and `.absClearSymB` at
            `ReorgAndStateRel.lean#L3161-L3169`), so plain `.sym σ₀ τ₀`
            residuals left inside `A_loop.vals` after `ReorgStep.endShrLoan`
            never leave branch markers that block `Ω_c.hasNoMarks` (`#L773`).
        -   Unify multi-kind cancellation across `collapseMergeProjCancel?`
            (`#L489-L506`) and `collapseMergeCancel?` (`#L460-L487`): atomically
            cancel all matching explicitly-marked
            `(.loanMut ℓ' τ', .borrowMut ℓ' (.ignored τ'))` pairs
            (`mv₀.mark.isSome && mv₁.mark == mv₀.mark`) and
            `(.projLoans σ τ R, .projBorrows σ' τ' R')` pairs (via
            `cancelMatchingMarkedProjs` checking `mp₀.mark.isSome && mp₁.mark ==
            mp₀.mark && σ' == σ && projMaskMatch τ R τ' R' &&
            τ.noRawPtrRegions`) satisfying their per-side freshness guards, plus
            all top-level shared-borrow pairs
            `(mv₀ = (.loanShr ℓ' _, mark₀), mv₁ = (.borrowShr ℓ' _, mark₁))`
            with `mark₁.isSome && (mark₀ == mark₁ || (mark₀.isNone &&
            A₀.regions.isEmpty && A₁.regions.isEmpty))` whenever every
            `s ∈ [JoinSide.left, .right]` satisfying `s.keepsMark mark₁` has
            `!(Ω_rem.projMarked s).hasLoanShr ℓ'` (requiring `mark₁.isSome` and
            restricting `mark₀.isNone` strictly to regionless
            `A₀.regions.isEmpty && A₁.regions.isEmpty` keeps fixed unmarked
            signature abstractions `A_'a` separate from regionless `.symB` /
            loop abstractions while `collapseUnmarkShr?` unmarks `A_if` /
            `A_loop` `.borrowShr` entries in-place). Guard
            `collapseMergeCancel?`, `collapseMergeProjCancel?`, **and**
            `collapseMergeUnion?` (`#L507-L518`) symmetrically across `(A₀, A₁)`
            and `(A₁, A₀)` with:
            -   `!hasUncancMarkedShr` over top-level `(remVals₀, remVals₁)`
                across overlapping marks (`[.left, .right].any (fun s =>
                s.keepsMark m₀ && s.keepsMark m₁ && !(Ω_rem.projMarked
                s).hasLoanShr ℓ)` in both `(remVals₀, remVals₁)` and
                `(remVals₁, remVals₀)` directions); and
            -   per-side (`s ∈ {.left, .right}`) recursive `!hasUncancMut` and
                `!hasUncancProj` evaluated on pre-cancellation
                `(A₀.projMarked s, A₁.projMarked s, A_new.projMarked s)` in both
                `(A₀, A₁)` and `(A₁, A₀)` directions (matching
                `StateRelITree.mergeAbs` on each branch `s`, including
                unmarked-vs-marked `none` / `some s` collisions).
    2.  In `ReorgAndStateRel.lean` and `Elab/StateRelITree.lean`, run a unified
        multi-kind cancellation pass (`cancelMatchingMutBorrows`,
        `cancelMatchingShrBorrows`, and `cancelMatchingProjs`) across **all
        six** `.merge{Mut,Shr,Proj}Cancel{,Waits}` arms
        (`ReorgAndStateRel.lean#L2245-L2347`, `#L2377-L2479`;
        `Elab/StateRelITree.lean#L1285-L1387`, `#L1418-L1520`) after peeling
        each step's primary witness, and guard all eight `.mergeUnion{,Waits}` /
        `.merge{Mut,Shr,Proj}Cancel{,Waits}` arms symmetrically across
        `(A₀, A₁)` and `(A₁, A₀)` with:
        -   top-level post-cancellation `!hasUncancShr Ω_rem remVals₀ remVals₁`
            (`hasTopBorrowShr ℓ vs := vs.any (fun | .borrowShr ℓ' _ => ℓ' == ℓ |
            _ => Bool.false)`, matching `pickCancelAbsStep?` at
            `ReorgAndStateRel.lean#L3249`, evaluated on `(remVals₀, remVals₁)` —
            or `(A₀.vals, A₁.vals)` for `.mergeUnion{,Waits}` — as
            `!(remVals₀.any (fun | .loanShr ℓ _ => !Ω_rem.hasLoanShr ℓ &&
            hasTopBorrowShr ℓ remVals₁ | _ => Bool.false)) && !(remVals₁.any
            (fun | .loanShr ℓ _ => !Ω_rem.hasLoanShr ℓ && hasTopBorrowShr ℓ
            remVals₀ | _ => Bool.false))` so nested shared borrows inside
            `.loanShr _ v` payloads for `absEndSharedLoanDrop` are never falsely
            rejected); and
        -   recursive pre-cancellation `!hasUncancMut` (`!(A₀.loansMut.any fun ℓ
            => A₁.containsBorrowMut ℓ && A_new.containsLoanMut ℓ) &&
            !(A₁.loansMut.any fun ℓ => A₀.containsBorrowMut ℓ)`) and
            pre-cancellation `!hasUncancProj`
            (`!hasUncancProjITree A₀ A₁ A_new && !hasUncancProjITree A₁ A₀ A_new`,
            and analogously `hasUncancProj` in `ReorgAndStateRel.lean`),
            preserving `StateRelITree.mergeAbs` / `mergeAbsWaits`'s exact
            `hnoUncancMut` and `hnoUncancProj` premises
            (`Basic/RefinementITree.lean#L1869-L1878`, `#L1911-L1920`);
        -   `cancelMatchingMutBorrows` strips all remaining
            `(.loanMut ℓ' τ', .borrowMut ℓ' (.ignored τ'))` pairs satisfying
            `!Ω_rem.hasLoan ℓ' && !A_new.containsLoan ℓ'` — where
            `RegionAbs.containsLoan`
            ([`Basic/Val.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean#L812-L813))
            checks **both** `A_new.containsValsLoan ℓ'` (`A_new.vals`) and
            `A_new.containsProjsLoan ℓ'` (`pendingProjLoans` /
            `pendingProjBorrows` in `A_new.projs`), ensuring `hnoDupMut` in
            `StateRelITree.mergeAbs` and `StateRelITree.mergeAbsWaits`
            (`Basic/RefinementITree.lean#L1865-L1868`, `#L1907-L1910`) is
            provable in `stateRelITree_of_runStateRelStepITree?` — and enforces
            `mergeNoCancelBorrowBool Ω A₀ A₁ A_new && mergeNoCancelLoanBool Ω A₀
            A₁ A_new` whenever any mutable pair is cancelled, chaining
            `MergeAbs.mutCancel`
            ([`Basic/RefinementBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementBase.lean#L228-L232))
            over `synthesizeMergeAbsITree` / `synthesizeMergeAbsWaitsITree`
            ([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L560-L662))
            with zero `Basic/` or `IrisWP/` edits.
        -   `cancelMatchingShrBorrows` strips all `.borrowShr ℓ' τ'` from
            residual `A₁` values whenever
            `(findLoanShrVal? ℓ' A₀.vals).isSome && !Ω_rem.hasLoanShr ℓ'`,
            certified by chaining `MergeAbs.sharedCancel`
            (`Basic/RefinementBase.lean#L236-L240`) identically to
            `mergeAbs_of_cancelMatchingProjs`
            (`Elab/StateRelITree.lean#L2277-L2279`).

### 2.3 Region-Preserving Sum Type Inference in `joinValSymB?` ([`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean#L36-L62))

-   **Root cause**:
    1.  `joinValSymB?` currently sets `let τ := v₀.ty` (`#L38`). Because
        `.borrowMut ℓ w` and `.borrowShr ℓ τ_in` do not store a `RegionVar`
        (`Val.ty` defaults their region to `0`), joining
        `v₀ = .left (.borrowMut ℓ_x _) (.refMut 3 .int)` with
        `v₁ = .symB σ₁ (.sum (.refMut 2 .int) (.refMut 3 .int))` or
        `v₁ = .right (.borrowMut ℓ_y _) (.refMut 2 .int)` clobbers region `2` to
        `0`. Subsequently, `alignValAtHoleSteps`
        ([`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean#L2939),
        which requires exact `τ' == τ` for `.substSymB`) and multi-region
        signature checks fail.
    2.  Note that `stateValTy` in
        [`Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean#L1814-L1815)
        is defined as `v.ty.eraseRegions` (erasing *all* regions to `0`), so
        region recovery must inspect explicit sum/symbolic annotations and
        `Ω.abs` rather than `stateValTy`.
-   **Exact fix in `JoinCollapse.lean`**:
    1.  Define `inferLoanRegion? (Ω : State) (ℓ : Loan) : Option RegionVar` via
        a **frontier-deduplicated BFS carrying a `visited : List Loan`
        accumulator** bounded by `fuel := totalLoanOccurrences Ω + 1` steps
        (summing `v.allLoans.length` across all `Ω.env` bindings and `Ω.abs`
        values, which upper-bounds the number of distinct loans in `Ω` across
        both multi-hop `Ω.env` reborrow chains and `Ω.abs` bridge abstractions,
        with `frontier := [ℓ]`, `visited := []`, `foundRegs := []`), so every
        loan in `Ω` is expanded at most once in linear `O(|Ω|)` time:
        -   for each `ℓ_cur ∈ frontier`, if a singleton-region abstraction
            `A ∈ Ω.abs` (`A.regions = [ρ]`) contains `.loanMut ℓ_cur _` or
            `.loanShr ℓ_cur _`, record `ρ` in `foundRegs`;
        -   otherwise collect unvisited parent loans of `ℓ_cur` from any
            enclosing `.step h_outer .borrowMut` hole in `Ω.env` (`ℓ_outer`) and
            from parent `.borrowMut` / `.borrowShr` entries in `B.vals` across
            regionless (`B.regions = []`) abstractions `B ∈ Ω.abs` holding
            `.loanMut ℓ_cur _` or `.loanShr ℓ_cur _` (such as bridge
            abstractions created by `prepareStatesForJoin?` / `joinEnvList?` on
            alphabetically earlier parameters or `A_loop` after
            `.expandSymRef`), advancing `frontier` to deduplicated loans not in
            `visited ++ frontier`;
        -   once `frontier` empties (or `fuel` reaches `0`), return `some ρ` iff
            `foundRegs.eraseDups == [ρ]`, and `none` otherwise (local stack or
            mixed-region loans). Lift `inferLoanRegion?` structurally to
            `inferValTyWithAbs (Ω : State) : Val → Ty` (using `Option RegionVar`
            so an explicit signature region `some 0` is never confused with an
            unannotated `none` fallback).
    2.  Compute `let τ := mergeInferredValTy Ω_l Ω_r v₀ v₁` in `joinValSymB?`
        (via structural `Nat`-fueled `mergeInferredValTyAux` and
        `inferValTyWithFallback`):
        -   if `v₀ = .symB _ τ₀` then `τ₀`;
        -   else if `v₁ = .symB _ τ₁` then `τ₁`;
        -   else on cross-variant `.left w₀ τ_r, .right w₁ τ_l` or
            `.right w₀ τ_l, .left w₁ τ_r` (at arbitrary nesting depth inside
            pairs, sums, or borrows), combine
            `inferValTyWithFallback Ω_l w₀ τ_l` and
            `inferValTyWithFallback Ω_r w₁ τ_r` (preferring `inferLoanRegion?`
            when `some` and falling back to the opposite sum arm's type
            annotation otherwise);
        -   else merge `inferValTyWithAbs Ω_l v₀` with
            `inferValTyWithAbs Ω_r v₁` recursively across `.pair`, `.left`,
            `.right`, `.ref`, `.refMut`, `.loanShr`, and `.borrowMut` (falling
            back to `v₀.ty` for purely local region-`0` borrows).
    3.  Guard `joinValSymB?` with `h.hasLLBCAddr`,
        `(v₀.isSymB || v₀.hasNoSymB) && (v₁.isSymB || v₁.hasNoSymB)` (rejecting
        partially-expanded values such as `.left (.symB σ₀ τ_l) τ_r` inside a
        `match opt` arm that `toAbsAuto?` accepts via
        `ToAbs.sumLeft (.symB ...)` but `StateRelITree.toSymbolicWithBorrows`
        rejects via `v.hasNoSymB = Bool.true` at
        `Basic/RefinementITree.lean#L2179`), exact type equality on any `.symB`
        operand (`(match v₀ with | .symB _ τ₀ => τ₀ == τ | _ => decide
        (EqUpToRegions v₀.ty τ))` and symmetrically for `v₁`, since `.symB`
        operands align via `StateRelITree.substSymB` at
        `ReorgAndStateRel.lean#L2938-L2939` which requires exact `τ' == τ`), and
        `τ.noRefInRef && τ.noRawPtrRegions`. Also add the missing
        `v.hasNoSymB && τ.noRefInRef` check to the `.toSymWithBorrows` branch of
        `alignValAtHoleSteps` (`ReorgAndStateRel.lean#L2947-L2949`) so it
        matches `runStateRelStepITree?` (`Elab/StateRelITree.lean#L913-L919`)
        1-to-1.

### 2.4 Parameter-Reborrow `.freshMutLoanAbs` Guard & Regionless Shared-Borrow Deduplication ([`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean#L2968-L2973))

-   **`alignValAtHoleSteps` `.freshMutLoanAbs` guard (`#L2968-L2973`)**:
    -   For a mutable-borrow parameter `x : &'a mut Int`, reborrowing `&mut *x`
        places `.loanMut ℓ_t .int` at hole
        `base = (.id (.var "x")).step .borrowMut`, which has
        `base.insideBorrowedValue = true`, `base.insideSharedValue = false`, and
        `base.hasLLBCAddr = true`
        ([`Basic/Holes.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Holes.lean#L50-L105)).
    -   Line `#L2969` currently checks `!base.insideBorrowedValue`, blocking
        `alignValAtHoleSteps` on parameter borrows even though both
        `runStateRelStep?` (`ReorgAndStateRel.lean#L2144-L2148`) and
        `StateRelITree.le_fresh_mutLoan_abs`
        ([`Elab/StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean#L482-L485))
        only require `v.hasNoLoansOrBorrows && v.hasNoBorrowsOrBot &&
        !base.insideSharedValue && !base.insideAbs && base.hasLLBCAddr &&
        !(τ_t.hasBorrows && τ_t.nestedMutShapeOk)`.
    -   Replace `!base.insideBorrowedValue` at `#L2969` with those exact
        `.freshMutLoanAbs` guards (and allocate `ℓ_use := if !Ω.hasLoan ℓ_t then
        ℓ_t else max Ω.nextLoan Ω_target.nextLoan` so a subsequent `substLoan`
        pass can rename `ℓ_use → ℓ_t` if `ℓ_t` is temporarily occupied).
-   **`pickDedupShrBorStep?` (`#L3198-L3218`)**:
    -   Count duplicate shared borrows by loan ID `ℓ`
        (`isBorrowShrFor ℓ := fun | .borrowShr ℓ' _ => ℓ' == ℓ | _ => false`)
        rather than exact `.borrowShr ℓ τ` equality, match the target
        abstraction via `Ω_target.abs.find? (fun B => B.absId == A.absId ||
        (!A.regions.isEmpty && B.regions == A.regions))` with `targetCnt :=
        match ... | some B => max 1 (B.vals.countP (isBorrowShrFor ℓ)) | none =>
        1`, and permute all matching `.borrowShr ℓ _` entries to the front via
        `let (dups, others) := A.vals.partition (isBorrowShrFor ℓ); tryStep? Ω
        (.absPerm A.absId (dups ++ others))` so `.absEndDupSharedBorrow`
        reliably deduplicates regionless loop abstractions.

### 2.5 Dead `.symB` Cleanup & Post-Loop Regionless Abstraction Teardown ([`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L3147-L3180) & [`Elab/TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L1000-L1027))

1.  **Dead `.symB` expansion in `pickPostReorgStep?` across `.cont 0`, `.brk 0`,
    and `.unit` joins**:
    -   When a branch extracts `p := move (opt.Left)` (binding
        `p ↦ .symB σ₀ (.refMut r .int)` or `p ↦ .symB σ₀ (.ref r .int)`) without
        dereferencing `*p`, `p.firstBorrowLoan? = none` and
        `valAllLoanIds p = []`, so `pickPostReorgStep?` currently skips `p` and
        leaves `.projLoans σ₀` active in `A_loop`.
    -   On `.cont 0`, `clearVarsToTargetBotSteps` (`EvalStmt.lean#L3183-L3201`)
        can clear a named `p ∈ Ω_inv.botVars` via `moveVarToAnon`, `ToAbs.symB`,
        and `mergeProjCancel` (unless `p` was overwritten into `.unnamed u`),
        **but on `.brk 0`** `clearVarsToTargetBot` does not run, leaving
        `.projLoans σ₀` stuck in `A_loop` and blocking `A_loop` from ending
        after the loop!
    -   Extend `pickPostReorgStep?` (`EvalStmt.lean#L3147-L3180`) to:
        1.  end `.borrowShr ℓ _` and `.borrowRes ℓ _` holes inside `botVars` and
            `.unnamed` bindings strictly via **hole-targeted**
            `ReorgStep.endShrBorHole h_bor h_loan` (enumerating
            `v.nonBorrowedHoles (.id (.var x))` for `x ∈ botVars` alongside
            `findAnonShrResBorrow?` at `EvalStmt.lean#L3107-L3118`, `#L3159`),
            and restrict `stepToEndLoan?` in `botBorrowLoan?` and `anonBorrow?`
            (`#L3150-L3157`, `#L3167-L3172`) strictly to `.borrowMut` loans
            (`v.firstMutBorrowLoan?`) and owned `loan^{m,s}` IDs
            (`v.firstLoan?`, guarded by `!loanHasLiveBorrowOutsideBotVars`) —
            never emitting untargeted `.endShrBor ℓ`, which resolves via
            `Ω.findShrResBorrowHole? ℓ` in alphabetical `FiniteMap` key order
            and would otherwise clobber live `opt ↦ .left (.borrowShr ℓ_p _) _`
            before dead `p ↦ .borrowShr ℓ_p _` after `p := copy (opt.Left)`;
        2.  expand any dead `.symB σ` hole rooted in `botVars` or `.unnamed u`
            (`.expandSymRefMut`, `.expandSymRefMutNested`, `.expandSymRef`, or
            `.expandSymPair`) whenever some non-fixed abstraction
            (`!fixedAbs.contains A.absId`) holds `.projLoans σ _ _` and no live
            variable outside `botVars` references `σ`; and
        3.  extend `orphanShr?` (`EvalStmt.lean#L3162-L3166`) — which currently
            scans only `.var _` entries in `Ω.env` — to also scan `.unnamed _`
            bindings in `Ω.env` and `A.vals` across non-fixed abstractions
            `A ∈ Ω.abs` (`!fixedAbs.contains A.absId`), emitting `.endShrLoan ℓ`
            whenever
            `!keepLoans.contains ℓ && (runReorgStep? Ω (.endShrLoan ℓ)).isSome`
            (checking `!Ω.hasBorrowShrRes ℓ`, `!v_in.hasTopBorrowShrRes`, and
            `!Ω'.hasLoan ℓ` for abstraction holes via `reorgEndShrLoanHole?` at
            `ReorgAndStateRel.lean#L580-L588`). This discharges the
            `.loanShr ℓ_p (.sym σ₀ τ₀)` placed inside `A_loop.vals` by
            `.expandSymRef` on Pattern B (`Either<&'a Int, ()>`) once all copies
            of `.borrowShr ℓ_p` have ended, so `A_loop.hasNoActiveLoans` becomes
            `true`.
2.  **Post-loop regionless abstraction teardown on `r == Outcome.brk 0` &
    `Stmt.ret` `.symB`-sum drop fallback**:
    -   Keep `pickPostReorgStep?` at its 4-argument signature `(fixedAbs : List
        AbsId) (botVars : List Var) (keepLoans : List Loan) (Ω : State)` and
        introduce `pickBrkPostReorgStep? (fixedAbs : List AbsId) (keepLoans :
        List Loan) (Ω : State)` in `Examples/Utils/EvalStmt.lean` (invoked on
        `Outcome.brk 0` by `postReorgLoopBranchCoreITree` in
        `Elab/TranslateITree.lean`), which ends any eligible regionless
        abstraction (`!(fixedAbs.contains A.absId) && A.regions.isEmpty &&
        A.projs.isEmpty && A.hasNoActiveLoans && A.waitsOn.isEmpty`) via
        `ReorgStep.endAbs A.absId` and discharges released `.unnamed`
        shared/reserved/mutable borrows (whose loans live in `Ω.env` or
        regionless non-fixed abstractions) and orphaned shared loans outside
        `keepLoans` without prematurely ending non-empty-region `[ρ]` call
        abstractions or clobbering named variables assigned inside the loop
        before `break` (any dead loop-local named variable remaining at `break`
        is expanded and ended on demand by `pickReorgForStmt?` when post-loop
        code accesses `x`, `y`, or `Stmt.ret`).
    -   Harden `pickReorgForStmt?`'s `| .ret =>` arm
        (`EvalStmt.lean#L2971-L3007`) so that:
        1.  it searches *all* non-`retLoans` loan IDs across `Ω.env` with
            `stepToEndLoan?` and `(runReorgStep? Ω step).isSome` evaluated
            *inside* `findSome?` (chaining `.orElse` into `pendingSplitStep?`
            and `Ω.abs` cleanup at `#L2980-L3007`, rather than short-circuiting
            to `none` when an alphabetically earlier variable holds an
            un-endable loan such as an `&'a mut` parameter reborrowed into a
            returned `.symB` value);
        2.  all `Ω.abs` cleanup passes (`#L2988-L3007`) use `Ω.abs.findSome?`
            gated by `(runReorgStep? Ω step).isSome`; and
        3.  thread `(skipRetVar? : Option Var := none)` through **both**
            `stepToEndLoan?` (`EvalStmt.lean#L2637-L2644`, which internally
            calls `stepToClearAbsProjsOrLoan?` via `clearAbs` at `#L2641`,
            `#L2671`, `#L2686`) and `stepToClearAbsProjsOrLoan?`
            (`#L2603-L2634`), passing `(skipRetVar? := some retVar)` at every
            `stepToEndLoan?` and `stepToClearAbsProjsOrLoan?` call site inside
            `pickReorgForStmt?`'s `| .ret =>` arm (`#L2978`, `#L2985`, `#L2995`,
            `#L2997`, `#L3005`) so `.symB` expansion holes rooted at
            `.id (.var retVar)` are never expanded.
    -   In the `| .ret =>` arms of `evalStmtWithPolicyITree?`
        (`Elab/TranslateITree.lean#L1700-L1705`), `evalStmtWithCertITree?`
        (`#L3108-L3113`), and `evalStmtTraceCerts?` (`#L3836-L3839`), when
        `tryReorgStmtITree?` returns `none`, check
        `hasNonRetOuterEnvLoan Ω retVar` (`(Iris.Std.FiniteMap.toList (M :=
        StateF) Ω.env).any (fun (id, v) => id != .var retVar && (v.hasOuterLoan
        || v.hasSymBSum))`), try
        `expandSymSumFallback{,WithCert,TraceCerts}ITree?` (skipping holes
        rooted at `.id (.var retVar)` so a `.symB` sum returned in `retVar` is
        never split), **and chain `.orElse` back to the terminal return leaf**
        `some ([(.ret, Ω)], singleContI (fun k => k))` (or
        `some ([(.ret, Ω)], [])` in `evalStmtTraceCerts?`) whenever
        `!hasNonRetOuterEnvLoan Ω retVar` or `expandSymSumFallback*` returns
        `none` (`symEvalStmtITree_expandSymSumFallback` and
        `symEvalStmtITree_expandSymSumFallbackWithCert` at `#L1614-L1634`,
        `#L3000-L3023` already hold polymorphically for `s = .ret`, and
        `hasEarlyExitOrJump` keeps `[(.ret, Ω₀'), (.ret, Ω₁')]` unjoined for
        `finalContsITree?`). Checking `v.hasOuterLoan` together with the
        `.orElse` terminal leaf handles early `break` (`opt = .symB σ_inv`) over
        local stack borrows `x, y : Int` followed by a clean drop at `return`,
        while preserving terminal `[(.ret, Ω)]` evaluation on functions that
        reborrow `&'a mut` parameters into a returned `.symB` value.
    -   **Behavior & regression safety across all exit modes**:
        -   *Normal `Right(())` `break`*: `A_loop` has `regions = []`,
            `projs = []`, `hasNoActiveLoans = true`, and `waitsOn = []`;
            `ReorgITreeM.endAbstraction` ends `A_loop` immediately and
            subsequent post-reorg steps end all released `.unnamed` borrows (and
            local orphaned `.loanShr`s), unlocking `x` and `y` right after the
            loop.
        -   *Early `break` while `opt = .symB σ_inv`*: `A_loop.projs` is
            non-empty (`[.projLoans σ_inv ...]`), so `A_loop.projs.isEmpty` and
            `A_loop.hasNoActiveLoans` are both `false`; `A_loop` remains intact
            across `brk 0` so `opt` can either be matched after the loop or
            expanded and ended at `Stmt.ret` via the `hasNonRetOuterEnvLoan`
            fallback above.
        -   *Plain-reference loops where `p` remains live after `break`*:
            `A_loop.vals` still holds `.loanMut ℓ_inv` or `.loanShr ℓ_inv`
            (`A_loop.hasNoActiveLoans = false`), so `A_loop` is untouched;
            moreover,
            [`Examples/SharedReborrowNeeded.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedReborrowNeeded.lean#L277-L282)
            (`#L280`, `#L526`) filters `p.1 == Outcome.cont 0`, so its
            `by decide` proofs are unaffected.
        -   *Certificate synchronization*: `evalStmtWithPolicyITree?` (`#L1810`,
            `#L1818`), `evalStmtWithCertITree?` (`#L3220`, `#L3229`), and
            `evalStmtTraceCerts?` (`#L3933`, `#L3938`) all call
            `postReorgLoopBranchCoreITree`, keeping `#compile_llbc_prog`
            certificate tracing and playback identical.

--------------------------------------------------------------------------------

## 3. End-to-End Verification & Closed `.NotStuck` Adequacy Deliverables

We add a focused flagship verification suite
`lean-dev/LeanDev/Examples/SumBorrowLoops.lean` (`< 700` lines, plain
`LLBC.Prog` declarations compiled directly via `#compile_llbc_prog` with zero
annotations, concrete `ITree` `wpPure` specifications, and **4 new closed
`PL.Iris` `.NotStuck` adequacy theorems**):

1.  **`main_local_option_mut_loop_adequate` (Pattern A — Local Stack
    Concrete-Entry `Either<&'0 mut Int, ()>` + Early-`break` Clean `.symB`
    Drop)**: Exercises two local-stack callees:
    -   `local_option_mut_loop() -> Int`, entering at concrete `Left(&mut x)`
        (no pre-loop `if/else`), matching `opt`, mutating `*p += 10`,
        transitioning `Left(&mut x) → Left(&mut y) → Right(())`, breaking on
        `Right(())` (exercising regionless `A_loop` teardown on `brk 0`), and
        reading both `x` and `y` after the loop; and
    -   `local_option_mut_early_drop(n: Int) -> Int`, entering at concrete
        `Left(&mut x)` over local stack variables `x, y : Int`, dynamically
        switching between `Left(&mut x)`, `Left(&mut y)`, and `Right(())`,
        breaking early on `if c == n { break }` while `opt` is still `.symB`,
        and returning `c` directly **without** a post-loop `match opt`
        (exercising `hasNonRetOuterEnvLoan` +
        `expandSymSumFallback{,WithCert,TraceCerts}ITree?` + hardened
        `pickReorgForStmt?` on `Stmt.ret` end-to-end).
2.  **`main_param_option_mut_early_break_adequate` (Pattern A — `'a` Parameter
    Borrows + Post-Loop `match opt` After Early `break`)**: Callee
    `step_option_mut<'0>(n: Int, x: &'0 mut Int, y: &'0 mut Int) -> Int`
    entering at concrete `Left(&mut *x)` (exercising `.freshMutLoanAbs` under
    `(.id (.var "x")).step .borrowMut`), switching across `Left(&mut *x)`,
    `Left(&mut *y)`, and `Right(())`, breaking early on `if c == n { break }`
    while `opt` is `.symB`, and executing a post-loop `match opt` that mutates
    the active target before returning.
3.  **`main_option_shr_loop_adequate` (Pattern B — Shared-Borrow
    `Either<&'a Int, ()>` Loop)**: Tests both local shared borrows (`&x`, `&y`)
    and `'a` shared-borrow parameters (`x, y : &'0 Int`), reading `*p` via
    `copy` and `move` projections while transitioning
    `Left(&x) → Left(&y) → Right(())` and verifying clean regionless
    deduplication and `brk 0` teardown.
4.  **`main_either_two_mut_loop_adequate` (Pattern C — Two-Variant
    Mutable-Borrow `Either<&'a mut Int, &'b mut Int>` Loop)**: Tests both
    single-region (`regions := [0]`, `Either<&'0 mut Int, &'0 mut Int>`) and
    distinct-region (`regions := [0, 1]`, `Either<&'0 mut Int, &'1 mut Int>`)
    callees that dynamically alternate `Left(&mut *x)` and `Right(&mut *y)`
    mutations across iterations (exercising `inferJoinSymBTy` region
    preservation and `cancelMatchingMarkedProjs` atomic 2-region cancellation).

We wire `SumBorrowLoops` into
[`LeanDev/Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean#L164-L166)
(`runAllExamples` and `all_examples_main_adequate`, advancing closed `.NotStuck`
adequacy entry points from `139 → 143`) and update
[`Examples/LIMITATIONS.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md#L48-L55)
(Summary Overview bullet 2.1 and §2.1 at `#L198-L253`) to mark flat
borrow-bearing sum loops resolved while documenting the remaining non-flat
nested-`&mut`-in-sum (`!τ.flatMut`) boundary.

--------------------------------------------------------------------------------

## 4. Staged Execution Plan, File Budget, & Strict Verification Gates

1.  **Zero-TCB / Zero-`IrisWP` Diff Budget**:
    -   `LeanDev/LLBC/*`, `LeanDev/PL/*`, `LeanDev/ITree/*`,
        `LeanDev/LLBCSharp/Basic/*`, `LeanDev/LLBCSharp/StateWF/*`,
        `LeanDev/LLBCSharp/IrisWP/*`, `LeanDev/Translation/*`, and
        `LeanDev/LinkedProg*`: **`0` bytes modified**.
    -   Targeted computable-checker & elaborator edits (`~160–220` LOC total):
        [`Examples/Utils/JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean),
        [`Examples/Utils/ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean),
        [`Examples/Utils/EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean),
        [`Elab/StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean),
        and
        [`Elab/TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean).
    -   New example & docs: `LeanDev/Examples/SumBorrowLoops.lean` (`< 700`
        LOC),
        [`LeanDev/Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean),
        and
        [`Examples/LIMITATIONS.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md).
2.  **Implementation & Build Verification Gates**:
    -   **Stage 1 (Plan Review Convergence)**: Commit `PLAN_SUM_BORROW_LOOPS.md`
        and iterate `review-agent` until a confirmation pass returns `0`
        comments (`failed_reviewers: {}`).
    -   **Stage 2 (Checker & Elaborator Fixes)**: Implement §2.1–§2.5 using
        `lean-lsp` incremental diagnostics, then verify `.olean` caches and
        regression safety across existing loop/projector suites via `timeout 300
        lake build LeanDev.Elab.TranslateITree LeanDev.Examples.OptionMutLoop
        LeanDev.Examples.SharedReborrowNeeded LeanDev.Examples.MultiContinueLoop
        LeanDev.Examples.CompositeBorrowLoop LeanDev.Examples.SplitProj`.
    -   **Stage 3 (`SumBorrowLoops.lean` & Full Adequacy / Axiom Gate)**: Author
        `LeanDev/Examples/SumBorrowLoops.lean`, wire `LeanDev/Examples.lean`
        (`139 → 143`) and `Examples/LIMITATIONS.md`, and verify
        `timeout 300 lake build LeanDev LeanDev.Examples lean-dev` and
        `timeout 120 lake exe lean-dev` (`0` errors, `0` warnings, `exit 0`, and
        `#print axioms LeanDev.LLBC.all_examples_main_adequate` strictly within
        `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`,
        `bv_decide`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
        or `maxHeartbeats`).
