# Architectural & Implementation Plan: Repeated Lifetimes Inside `T` and `&mut` Inside `T`

## 1. Goal, Design Principles, & Strict TCB / Modularity Invariants

This plan extends the polymorphic `LLBC` (`LLBC#_gen`) single-pass generic
borrow-checking and verified monomorphization stack
([`LeanDev/LLBCSharp/Generic/`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean))
along **two orthogonal dimensions** — delivering **both** repeated lifetimes
inside a single type argument `T` **and** richer `&mut`-in-`T` instantiations
(multi-parameter `<T, U>`, generic-calling-generic `.callSymbolic` +
`.mergeAbs`, and 2-tier nested mutable references `T = &'a mut (&'b mut τ)`):

1.  **Zero TCB or `IrisWP/*` / `Basic/*` Edits**:
    -   `LeanDev/LLBC/*`, `LeanDev/PL/*`, `LeanDev/ITree/*`,
        `LeanDev/LLBCSharp/Basic/*`, and `LeanDev/LLBCSharp/IrisWP/*` remain
        **`0`-byte modified**. Concrete `LLBCSharp` already supports every
        target shape (`InitSym.mkNested` / `FinalSym.mkNested` in
        [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean),
        `InitSymDag` / `FinalSymDag` and `combinePairBackTy` in
        [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean),
        and `StateRelITree.mergeAbs` in
        [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean)).
2.  **Zero Churn on the `35,000`-Line Non-Fanout `SubstCore..SubstTop` Stack**:
    -   `ValidTySubst` (`τs.allRegions.length ≤ 1` in
        [`Generic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean))
        and `mapRegion` / `substGAbsProj?` in
        [`Generic/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean)
        stay untouched so `SubstCore`, `SubstInstSig`, `SubstGInstSig`,
        `SubstStateRel`, `SubstInitFinal`, `SubstInitFinalDag` (aside from a
        1-line `List.mem_eraseDups.mp` membership unwrap at `#L1946` for
        `instOutlives`), `SubstTop`, `SubstTopExpand`, and `SubstTopNestedCall`
        require **zero refactoring**.
    -   Repeated-lifetime lowering is unified cleanly inside `ValidTySubstMulti`
        (`Subst*Fanout*` + a new companion `SubstTopExpandFanoutMerge.lean`),
        while new `&mut`-in-`T` capabilities live in dedicated companion modules
        (`SubstTopExpandCall.lean` and
        `SubstNestedTvar{Core,Regions,InitFinal,Invs,StateRel,Top}.lean`, each
        `≤ 2,947` lines).
3.  **Strict File-Size & Kernel Proof Hygiene**:
    -   Every new `.lean` module is kept `≤ 3,000` lines (`< 1–2 min` compile
        time). No large proof blocks are appended to existing `> 4,500`-line
        files.
    -   Zero `sorry`, `admit`, `bv_decide`, `native_decide`,
        `Lean.ofReduceBool`, `Lean.trustCompiler`, custom `axiom`, or
        `set_option maxHeartbeats` / `maxRecDepth`; every closed `.NotStuck`
        adequacy theorem in
        [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean)
        depends strictly on `[propext, Classical.choice, Quot.sound]`.

--------------------------------------------------------------------------------

## 2. Wave A: Supporting Repeated Lifetimes Inside One `T`

### 2.1 Target Instantiations Unlocked by Wave A

From existing single-pass generic `GenDeriv`s (`idGenDeriv`, `swapGenDeriv`,
`chooseGenDeriv`, `fMut2GenDeriv`, `pairSwapGenDeriv` — with **zero** changes to
any `GenDeriv`):

-   **Same-lifetime mutable pair `T = (&'2 mut Int, &'2 mut Int)`**:
    -   `id<(&'2 mut Int, &'2 mut Int)>` (via Expand+Fan-Out + leaf-abstraction
        merging)
    -   `swap<'0, (&'2 mut Int, &'2 mut Int)>`,
        `choose<'0, (&'2 mut Int, &'2 mut Int)>`, and
        `f_mut2<'0, '1, (&'2 mut Int, &'2 mut Int)>` (via DAG Fan-Out)
-   **Mixed mutable + shared borrow on the same lifetime
    `T = (&'2 mut Int, &'2 Int)`**:
    -   `swap<'0, (&'2 mut Int, &'2 Int)>` and
        `choose<'0, (&'2 mut Int, &'2 Int)>` (exercising mixed `giveBackLLBCTy?`
        `combinePairBackTy` semantics where `(&'2 mut Int)` yields `some .int`
        and `(&'2 Int)` yields `none` on the same region `'2`)
-   **Same-lifetime shared pair `T = (&'2 Int, &'2 Int)`**:
    -   `swap<'0, (&'2 Int, &'2 Int)>` and `choose<'0, (&'2 Int, &'2 Int)>`
        (exercising 0-`DataVal` `.symProj` links in `GenDerivDagExitValidFanout`
        under `hasMutSignature = true`)
-   **3-leaf mixed repeated + distinct lifetimes
    `T = ((&'2 mut Int, &'3 mut Int), &'2 mut Int)`**:
    -   `id<((&'2 mut Int, &'3 mut Int), &'2 mut Int)>` and
        `swap<'0, ((&'2 mut Int, &'3 mut Int), &'2 mut Int)>` (exercising true
        multi-region fan-out `['2, '3]` simultaneously with multiplicity `2` on
        `'2` and multiplicity `1` on `'3`).

### 2.2 Exact Root Causes & Surgical Changes for Wave A

#### Step A1 — Deduplicate `instOutlives` in `Generic/Syntax.lean`

-   **Root cause**: While `instRegions`
    ([`Generic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean#L1062-L1066))
    already deduplicates `(toSymbolicTy (θ tp.id)).allRegions` via
    `dedupRegionsAux`, `instOutlives` (`#L1076-L1080`) maps directly over
    `(toSymbolicTy (θ tp.id)).allRegions`, emitting duplicate edges
    `[(2, 0), (2, 0)]` when `T = (&'2 mut Int, &'2 mut Int)`.
-   **Change (`~20` LOC in `Generic/Syntax.lean`)**:
    -   Export a shared public `theorem nodup_eraseDups` in
        `Generic/Syntax.lean` (Lean 4 `v4.35.0` core provides
        `List.mem_eraseDups` without `List.nodup_eraseDups`, so providing
        `Generic.nodup_eraseDups` once lets both Wave A and Sub-Wave B3 use it
        directly).
    -   Change `(LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.flatMap` in
        `instOutlives` to
        `(LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.flatMap`.
    -   Because `ρ_in ∈ xs.eraseDups ↔ ρ_in ∈ xs` and `[].eraseDups = []` by
        `rfl`, all 11 existing `instOutlives` call sites across `Generic/*` and
        `Examples/*` remain valid with zero edits aside from three 1-line
        `List.mem_eraseDups` adjustments: `have hc := List.mem_eraseDups.mp hc`
        in `SubstInitFinalDag.outlivesChildrenFor_substGFunDecl_eq_nil`
        (`SubstInitFinalDag.lean:1946`) and
        `SubstInitFinalDagFanout.outlivesChildrenFor_substGFunDecl_eq_nil_multi`
        (`SubstInitFinalDagFanout.lean:1509`, inside Lane A), plus
        `List.mem_eraseDups.mpr (by rw [hregs]; exact List.mem_cons_self)` in
        `SubstInitFinalDagFanoutTop.outlives_substGFunDecl_ne_nil_fanout`
        (`SubstInitFinalDagFanoutTop.lean:1745`, inside Lane A).

#### Step A2 — Drop `τs.allRegions.Nodup` from `ValidTySubstMulti` & Deduplicate Fan-Out Region Projection (`Subst*Fanout*.lean`)

-   **Root cause**:
    1.  `ValidTySubstMulti` and `validTySubstMultiBool`
        ([`SubstCoreFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstCoreFanout.lean#L30-L83))
        require `τs.allRegions.Nodup`, rejecting any type `T` that mentions the
        same lifetime twice.
    2.  In `SubstCoreFanout.lean`, `GRegionAbs.fanoutRegions` (`#L587-L590`)
        computes `A.regions.flatMap (mapRegion tps θ)`, and `fanoutMappedProjs`
        (`#L677-L694`, `cOpt = none` branch) calls `substGAbsProj? tps θ` (whose
        `R' := R.flatMap (mapRegion tps θ)` is non-deduplicated if `mapRegion`
        returns `[2, 2]`).
    3.  `SubstInitFinalDagFanout.giveBackLLBCTy?`
        ([`SubstInitFinalDagFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinalDagFanout.lean#L180-L198))
        returns `none` on `(.pair τ₀ τ₁)` when `τ₀ = &'2 mut Int`
        (`hasBorrows = true`, `giveBack = some .int`) and `τ₁ = &'2 Int`
        (`hasBorrows = true`, `giveBack = none`), disagreeing with
        `Basic/DataVal.giveBackDataTy?` (`combinePairBackTy`, which returns
        `some .int`).
    4.  `SubstInitFinalDagFanoutTop.lean` (`#L1326-L1330`) and
        `GenDerivDagExitValidFanout`
        ([`SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean#L4489-L4496))
        require `(gLinkLLBCTy? θ c l).isSome = true` unconditionally (blocking
        `choose<'0, (&'2 Int, &'2 Int)>` where `giveBackDataTy? = none` even
        though `hasMutSignature = true`), and check
        `1 < (toSymbolicTy (θ q.1.id)).allRegions.length` instead of
        `1 < (toSymbolicTy (θ q.1.id)).allRegions.eraseDups.length`.
    5.  In `SubstReorgFanout.lean:2521` and `SubstTopFanout.lean:2913`,
        `ReorgGen.splitPendingValidFanout` compares untainted
        `substGStateFanout tps θ (updateGAbsListMulti ...)` (`noPureShr = false`
        on `A_pipe`) against `LLBCSharp.updateAbsListMulti` (which sets
        `noPureShr = true` whenever `T` contains `.ref`, blocking
        `choose<'0, (&'2 Int, &'2 Int)>` and
        `choose<'0, (&'2 mut Int, &'2 Int)>`).
-   **Changes (`~450` LOC across `Subst*Fanout*.lean`)**:
    1.  **`SubstCoreFanout.lean`**:
        -   Delete `τs.allRegions.Nodup` (and `decide τs.allRegions.Nodup`) from
            `ValidTySubstMulti` (`12 → 11` conjuncts) and
            `validTySubstMultiBool`. Keep cross-parameter region disjointness
            (`tp'.id ≠ tp.id → ∀ ρ ∈ τs.allRegions, ρ ∉ ...`) and
            `fnRegions`-disjointness intact.
        -   Define `mapRegionDedup tps θ ρ := (mapRegion tps θ ρ).eraseDups` and
            `substGAbsProjDedup?` (using
            `(R.flatMap (mapRegionDedup tps θ)).eraseDups`), and set
            `GRegionAbs.fanoutRegions tps θ A := (A.regions.flatMap
            (mapRegionDedup tps θ)).eraseDups` and `fanoutMappedProjs`
            (`cOpt = none` branch via `substGAbsProjDedup?`) so both fanned-out
            (`cOpt = some c`) and non-fanned-out (`cOpt = none`) concrete
            abstractions and projector region lists are unconditionally `Nodup`
            via `Generic.nodup_eraseDups`.
    2.  **`SubstStateRelFanout.lean` & `SubstStateRelFanoutMain.lean`**:
        -   Migrate non-fanned-out (`cOpt = none` / `isFannedOut = false`)
            `substGAbsProj?` and `fanoutRegions` sites (including
            `synthStateRelGenITreeFanout`'s non-fanned `.absPermProjs` branch at
            `SubstStateRelFanoutMain.lean:968`, `StateRelGen.validFanout`'s
            `.toAbs` / `.toAbsSymB` guards at `#L984-1000`, and
            `SubstStateRelFanout.lean`'s `substSymB_regime{1,3}`,
            `absPermProjs_substFanout`, `toAbsGen_toITreeFanout`, and
            `toAbsSymB_substFanout` lemmas) to `substGAbsProjDedup?` and
            `(regions.flatMap (mapRegionDedup tps θ)).eraseDups`.
    3.  **`SubstReorgFanout{,Top}.lean` & `SubstGInstSigFanout.lean`**:
        -   Discharge `(mapRegionDedup tps θ r).Nodup` unconditionally via
            `Generic.nodup_eraseDups` (keeping raw `mapRegion` in
            `substGTySym_allRegions_eq_flatMap_multi` and `regionCountsGen`,
            where Section 1B's `expandByCounts` already handles multiplicity
            `≥ 1`).
        -   In `SubstReorgFanout.lean` and `SubstReorgFanoutTop.lean`, update
            `R_all` in `lowerReleaseProjsAtAux` (`#L2292-L2318`, so releasing
            from an explicit `cOpt = none` abstraction to a fanned-out ancestor
            hits the `[c]` branch when `R` maps to repeated `[2, 2]`),
            `ReleaseAbsProjsGen.validFanout` (`#L2494-L2498`), `R_c` in
            `expandGSplitTargets` (`#L2383`), the `cOpt = none` `substGAbsProj?`
            calls (`#L1311, 2313, 2317, 2387-2388, 2851, 2867, 2915`), and
            `SubstReorgFanoutTop.lean`'s non-fanned projector lemmas
            (`substGAbsProj?_isProjLoans`, `fanoutMappedProjs_false_eq`,
            `projsSliceRel_step_upd` at `#L734`, `lowerReleaseProjsAtAux_sound`
            at `#L1016-L1273`, and
            `lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh` at
            `#L1351-L1373`) to use
            `(R.flatMap (mapRegionDedup tps θ)).eraseDups` and
            `substGAbsProjDedup?`.
        -   Mirror non-fanout `SubstReorg.lean:2450, 2521` and
            `SubstTop.lean:815-840, 3040-3117` across
            `SubstReorgFanout{,Top}.lean` and `SubstTopFanout.lean`: compare
            `substGStateFanout tps θ (updateGAbsListMulti tps Ω₂ targets v_gb
            τ_in)` against `updateAbsListMultiKeepNoPureShr` in
            `ReorgGen.splitPendingValidFanout`, add
            `ReorgGen.splitPendingTaintOkFanout` to `ReorgGen.validFanout` on
            `.splitPendingMutBorrow` (`SubstReorgFanout.lean:2570`, bridging to
            `LLBCSharp.updateAbsListMulti` via
            `updateAbsListMultiKeepNoPureShr_eq_updateAbsListMulti` in
            `SubstReorgFanoutTop.reorgGen_splitPendingMutBorrow_fanout_sound`
            and `SubstTopFanout.postSplitPendingAndClear_substFanout_itree`),
            and thread `SymEvalStmtGenSplitTaintOk_fan θ g_ids b d`
            (`(b = true → ∀ t ∈ targets, t.pipeId ∈ g_ids) ∧ (b = false → ...)`)
            through `symEvalStmtGen_postSplit_fanout_tainted` (so `A_pipe_c`
            already has `noPureShr = true` under `b = true` when `T` contains
            `.ref` in `choose`).
        -   In `SubstGInstSigFanout.lean`, update `bs_c`, `g_c`, and
            `split_proj_parts_congr` in `projPartition_bs_congr`
            (`#L1950, 1957, 2021`), `projPartition_ls_congr` (`#L2308, 2392`,
            `substGAbsProjDedup?` on non-fanned abstractions), and
            `projPartitionOkGen_substFanout` (`#L2441, 2445, 2519`) to use
            `mapRegionDedup tps θ` and `substGAbsProjDedup?` so positional
            bitmasks `projPosMask τ [c]` are summed once per unique concrete
            region `c` rather than double-counted on repeated lifetimes.
    4.  **`SubstInitFinalDagFanout{,Abs,Top}.lean` & `SubstTopFanout.lean`**:
        -   Fix `SubstInitFinalDagFanout.giveBackLLBCTy?` on `.pair τ₀ τ₁` to
            match `DataVal.combinePairBackTy`: `match giveBackLLBCTy? R τ₀,
            giveBackLLBCTy? R τ₁ with | some a, some b => some (.pair a b) |
            some a, none => some a | none, some b => some b | none, none =>
            none`.
        -   Replace raw `.allRegions` with `.allRegions.eraseDups` in
            `remSlotTysForSubstFanout` (`SubstInitFinalDagFanout.lean:209`,
            avoiding duplicate `(c, tys)` entries on
            `choose<'0, (&'2 mut Int, &'2 mut Int)>`),
            `instRegions_eq_append_flat_multi`
            (`SubstInitFinalDagFanout.lean:554`),
            `dagNestedInner_substGFunDecl_eq_multi`
            (`SubstInitFinalDagFanout.lean:1378`), `fanoutDagAbsIds`,
            `fanoutDagPipeIds`, `fanoutDagBuildAbsIds`
            (`SubstInitFinalDagFanoutTop.lean:540-549`),
            `remSlotTysFor_substGFunDecl_of_remSlotTysForSubst_fanout`
            (`SubstInitFinalDagFanoutTop.lean:1950, 1967`), and
            `1 < ...allRegions.eraseDups.length` (plus an explicit-region /
            `Nodup` hypothesis on `A.regions` in
            `SubstTopFanout.substGAbsListFanout_explicit_eq_map` at `#L631`).
        -   Relax `himpLinksValid` / `GenDerivDagExitValidFanout` (`#L4489`) to
            `((substGFunDecl θ gfd rem remE).toSymbolicFunDecl.hasMutSignature =
            true ∨ (gLinkLLBCTy? θ c l).isSome = true) ∧ (match l with |
            .symProj _ τ => (substGTySym θ τ).containsRegion c = true | .mutLoan
            _ _ => True)` (manifestly `Decidable` without quantifying over
            `(σ, τ)`, keeping `Examples/GenericSafeInstMulti.lean:658`'s
            `by decide` proof intact while preserving
            `buildGenAbsList_subst_dag_fanout`'s `himp_symProj_cr`), and weaken
            `remSlotTysFor_substGFunDecl_of_remSlotTysForSubst_fanout`'s
            `hvalid` (`SubstInitFinalDagFanoutTop.lean:1857`) to `(gLinkLLBCTy?
            θ c l).map (LLBCSharp.eraseTyData ∘ LLBCSharp.toSymbolicTy) =
            (substGInternalLink θ l).dataTy c` (handling both `some` and `none`
            for `choose<'0, (&'2 Int, &'2 Int)>`).

#### Step A3 — Companion Module `Generic/SubstTopExpandFanoutMerge.lean` for Expand+Fan-Out Grouping (`id<(&'2 mut Int, &'2 mut Int)>` & `id<((&'2 mut Int, &'3 mut Int), &'2 mut Int)>`)

-   **Root cause in `SubstTopExpandFanout*.lean`**:
    -   Once `fanoutRegions` deduplicates `[2, 2] → [2]` (and
        `[2, 3, 2] → [2, 3]`), `substGRegionAbsExpandFanout?`
        ([`SubstTopExpandFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanout.lean#L172-L181))
        already emits **1 concrete `RegionAbs` per unique region `c`**, and
        `fanoutExtraValsExpandPath` (`#L125-L137`) already collects **all** leaf
        `.borrowMut (loanOf σ path) _` / `.loanMut (loanOf σ path) _` slots with
        `ρ == c` into that single abstraction!
    -   Two places still assumed `(tyRefMutRegionsEF τc).Nodup`:
        1.  `flatExpandFanoutAbsIds`
            ([`SubstTopExpandFanoutTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutTop.lean#L3137))
            and `instRegions_eq_append_flat_ef` / `flatRegions_nodup_ef`
            ([`SubstTopExpandFanoutFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutFinal.lean#L781))
            counted `.allRegions.length` instead of
            `.allRegions.eraseDups.length`.
        2.  `StateRelGen.toAbsSymB` (`SubstTopExpandFanoutTop.lean:2743-2769`,
            `SubstTopExpandFanout.lean:4274, 5932`) equated `ToAbsITree`'s raw
            per-leaf list `expandSymBValAbsList` (`1` `RegionAbs` per `.refMut`
            leaf) syntactically with `substGRegionAbsExpandFanout?` (`1`
            `RegionAbs` per unique region).
-   **Clean Companion Solution (`Generic/SubstTopExpandFanoutMerge.lean`,
    `~900–1,400` LOC)**:
    -   Keep `ToAbsITree` untouched. Because `StateRelITree.mergeAbs`
        (`Basic/RefinementITree.lean:1855-1895`) removes both merged
        abstractions and **appends** the merged abstraction `A` at the tail of
        `Ω.abs` (`(((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)`),
        and `State` equality requires exact `Ω.abs` list ordering matching
        `substGRegionAbsExpandFanout?` (`(tyRefMutRegionsEF τc).eraseDups` order
        `j = 0, ..., k_uniq - 1` at `fanoutAbsId absId j`), allocate fresh
        temporary `AbsId`s `fanoutAbsId absId (k_uniq + m)` (all fresh in `Ω_c`
        by `substGStateExpandFanout_freshAbsId` and disjoint from target IDs
        `fanoutAbsId absId j` for `j < k_uniq` by `fanoutAbsId_inj`) to **all**
        raw leaves in `As_raw := expandSymBValAbsList ...`!
    -   Prove `expandSymBVal_toAbs_grouped_itree`: after `StateRelITree.toAbs`
        erases `.unnamed u` and pushes `As_raw` (`Ω₁ (.unnamed u) = none`),
        process unique regions `c_j ∈ (tyRefMutRegionsEF τc).eraseDups` in
        left-to-right order `j = 0, ..., k_uniq - 1` so every `A_{c_j}` is
        appended to the tail of `Ω.abs` in exact `eraseDups` order with final
        `absId := fanoutAbsId absId j`:
        1.  **Multiplicity `≥ 2` (`≥ 2` raw leaves for `c_j`)**: fold
            **`StateRelITree.mergeAbs`** (`MergeAbs.union`) left-to-right across
            the leaves of `c_j` (using fresh temporary IDs
            `fanoutAbsId absId (k_uniq + ...)` for intermediate merges and
            `fanoutAbsId absId j` on the final merge; every leaf has
            `waitsOn = []`, `projs = []`, `edgeOutTys = []`,
            `noPureShr = false`, and pairwise-distinct `loanOf σ path`
            `.borrowMut`s with no `.loanMut`s, so every `StateRelITree.mergeAbs`
            side condition holds!).
        2.  **Multiplicity `1` (single raw leaf `L` for `c_j`, as on `'3'` in
            `((&'2 mut Int, &'3 mut Int), &'2 mut Int)`)**: materialize a fresh
            empty dummy abstraction
            `{ absId := dummyId, regions := [c_j], vals := [], projs := [] }`
            via `StateRelITree.anonValue` (`v := .lit .unit` at the unoccupied
            `.unnamed u`) → `StateRelITree.toAbs`
            (`ToAbsITree.plain dummyId [c_j]`) → `StateRelITree.absClearValue`
            (`Basic/RefinementITree.lean:2128, 419, 2107`), and apply
            `StateRelITree.mergeAbs`
            (`MergeAbs.union L Dummy (fanoutAbsId absId j)`), cleanly renaming
            `L` to `fanoutAbsId absId j` and appending `A_{c_j}` at the tail in
            exact `eraseDups` order with zero `Basic/*` edits!
    -   Move `synthStateRelGenITreeExpandFanout`
        (`SubstTopExpandFanout.lean:5980-6050`, which sits at the tail of
        `SubstTopExpandFanout.lean` with zero internal callers) into
        `SubstTopExpandFanoutMerge.lean` alongside the grouped `.toAbsSymB`
        continuation transformer (avoiding any import cycle while shrinking
        `SubstTopExpandFanout.lean` below `6,000` lines), and make thin (`~150`
        LOC total) call-site updates in `SubstTopExpandFanout{,Top,Final}.lean`
        (`fanoutMappedProjsExpandPath` using `substGAbsProjDedup?`,
        `flatExpandFanoutAbsIds` using `.allRegions.eraseDups.length`, importing
        `SubstTopExpandFanoutMerge.lean` in `SubstTopExpandFanoutTop.lean`, and
        dropping `(tyRefMutRegionsEF τc).Nodup` from
        `validForConcreteExpandFanout`).

--------------------------------------------------------------------------------

## 3. Wave B: Supporting `&mut` Inside `T` (Multi-Param, Generic Calls, & 2-Tier Nested `&mut &mut`)

### 3.1 Sub-Wave B1 — Multi-Parameter & Repeated-Lifetime `&mut` Inside `<T, U>`

-   Using `SubstTopExpandFanoutDeriv` (enhanced by Wave A), instantiate
    `pairSwapGenDeriv` (`pair_swap<T, U>(p: (T, U)) -> (U, T)`) with zero
    re-borrow-checking at:
    1.  `pair_swap<&'2 mut Int, &'3 mut Int>` (two distinct mutable-reference
        type arguments), and
    2.  `pair_swap<(&'2 mut Int, &'2 mut Int), &'3 mut Int>` (combining
        **multi-parameter `<T, U>` + `&mut` inside `T` and `U` + repeated
        lifetime `'2` inside `T`**!).

### 3.2 Sub-Wave B2 — Companion `Generic/SubstTopExpandCall.lean` (`expandRefMut = true` Across `.callSymbolic` & `.mergeAbs`)

-   **Goal**: Unlock generic-calling-generic composition when `T` is a bare
    mutable reference (`apply_id_twice<&'2 mut Int>`, and by extension flat
    `.refMut` wrappers calling flat generic callees), which `SubstTop.lean`
    (`expandRefMut = false`) rejects because `Ty.isSymProjHead` is `false` on
    `.refMut`, and `SubstTopExpand.lean` previously excluded because
    `symEvalStmtGen_validExpand` and `StateRelGen.noMerge` rejected
    `.callSymbolic` and `.mergeAbs`.
-   **Companion Module Design (`Generic/SubstTopExpandCall.lean`, `~1,800–2,600`
    LOC, importing `SubstTopExpand.lean` & `TaintFloor.lean`)**:
    1.  **Expand-Mode `GInstSig` Lowering (`gInstSig_subst_expand`)**:
        -   For each parameter/return slot of type `.tvar α` instantiated to
            `.refMut ρ τ_in` (`!τ_in.hasBorrows`, `loanOf : SymId → Loan`
            injective and above explicit loans):
            -   `WellTypedArgGen.symProj` lowers to `WellTypedArg.mut`
                (`SemanticsBase.lean:518-524`).
            -   `ProjInputGen.symProj` lowers to `ProjInput.mut`
                (`SemanticsBase.lean:422-424`, emitting
                `[.borrowMut (loanOf σ) (.ignored τ_in)]` in `vals` and `[]` in
                `projs`, matching `substGRegionAbsWith? true`).
            -   `ProjOutputGen.symProjTvar` lowers to `ProjOutput.mut`
                (`SemanticsBase.lean:690-696`, emitting
                `.borrowMut (loanOf σ) (.sym σ τ_in)` and
                `[.loanMut (loanOf σ) τ_in]` in `vals`).
        -   Threads `taintAbsIds` (`noPureShr := !fd.isPureShrCallee` on new
            call abstractions and signature abstractions, matching
            `SubstTop.lean` flat tainting) so `SymEvalStmtITree.callSymbolic`'s
            `hnoPureShr` obligation holds cleanly.
    2.  **Expand-Mode `MergeAbsGen.projCancel` Lowering
        (`mergeAbsGen_subst_expand`)**:
        -   Keep `SubstStateRel.lean` and `SubstStateRelMain.lean` **`0`-byte
            modified**: in `Generic/SubstTopExpandCall.lean`, reuse
            `SubstStateRelMain.synthStateRelGenITree true loanOf` together with
            the exported per-constructor
            `SubstStateRel.stateRelGen_*_substWith true loanOf` lemmas (and
            `SubstTopExpand.stateRelGen_substWith_noMerge` for non-merge steps),
            while defining a local `StateRelGen.validExpandCall` (conjoining
            `A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = []`
            and `loanOf` injectivity onto merge steps — satisfied automatically
            on all implicit call and signature abstractions where
            `isImplicit = true → vals = []`) and local
            `stateRelGen_mergeAbs*_substExpand` / `stateRelGen_substExpandCall`
            lemmas that invoke `mergeAbsGen_subst_expand` directly on the
            specific `(A₀, A₁, A)` of each merge step!
        -   Handle all 3 `MergeAbsGen.projCancel` regimes cleanly:
            1.  `(R.flatMap (mapRegion tps θ)).isEmpty = true` (erased
                projector, e.g. `(substGTySym θ τ).hasBorrows = false`) → lower
                directly via the IH.
            2.  Non-empty `R'` with `substGTySym θ τ = .refMut ρ τ_in`
                (`!τ_in.hasBorrows`), where `.projLoans σ τ R` in `A₀` and
                `.projBorrows σ τ R` in `A₁` have expanded into
                `.loanMut (loanOf σ) τ_in ∈ A₀_c.vals` and
                `.borrowMut (loanOf σ) (.ignored τ_in) ∈ A₁_c.vals` → lower via
                in-place **`LLBCSharp.MergeAbs.mutCancel`**
                (`RefinementBase.lean:228-232`, canceling `loanOf σ` at
                arbitrary `pre ++ [x] ++ suf` positions).
            3.  Non-empty `R'` with unexpanded borrow-bearing `substGTySym θ τ`
                (remaining in `mappedProjs`) → lower via
                `LLBCSharp.MergeAbs.projCancel`.
    3.  **Top-Level Theorem**:
        `borrowChecksSafeNested_of_genDeriv_flat_expand_call_with`, applied to
        `Decls.idGenDeriv` + `applyIdTwiceGenDeriv` at `θ_mutInt 2` to prove
        closed `.NotStuck` adequacy **`id_twice_mut_int_adequate`** (`= 42`).

### 3.3 Sub-Wave B3 — Companion `Generic/SubstNestedTvar{Core,Regions,InitFinal,Invs,StateRel,Top}.lean` (2-Tier Nested `&mut` Inside `T`: `T = &'2 mut (&'3 mut Int)`)

-   **Goal**: Relax `τs.flatMut = true` for top-level type-parameter positions
    (`id<T>`, `pair_swap<T, U>`) so `T` itself can be a **2-tier nested mutable
    reference** `T = &'a mut τ_in` where `τ_in.hasBorrows = true ∧
    τ_in.flatMut = true ∧ τ_in.noRefInRef = true ∧ !τ_in.containsRegion a ∧
    τ_in.allRegions.eraseDups = [b] ∧ τ_in.nestedPairCleanAt b = true ∧
    giveBackDataTy? [b] τ_in = some (eraseTyData τ_in)` (such as
    **`T = &'2 mut (&'3 mut Int)`** or `T = &'2 mut (&'3 mut Int, &'3 mut Int)`
    — whereas inner shared-borrow shapes like `&'2 mut (&'3 Int)` fail Stage
    1b's `nestedChildEraseOk` and belong to Stage 2b `BorrowChecksSemDag`),
    lowering single-pass `GenDeriv`s directly into Stage 1b
    `BorrowChecksSemNested` → `BorrowChecksSafeNested` → closed `.NotStuck` `PL`
    adequacy!
-   **Why 2-Tier Nested `T` Works Without Editing `Basic/*` or `IrisWP/*` (and
    Exact Boundary for 3-Tier `&'0 mut T`)**:
    -   In
        [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L815-L870),
        `ProjOutputNested.refMutNested` and `InitExternNested.refMutNested`
        require `τ_in.hasBorrows = true ∧ τ_in.flatMut = true` — they do **not**
        require `τ_in.isSymProjHead`! Thus
        `id<'2, '3>(x: &'2 mut (&'3 mut Int)) -> &'2 mut (&'3 mut Int)` is a
        standard Stage 1b signature (`nestedInner = [3]`, `outerOf 3 = [2]`,
        identical to `id_nested` in `Examples/NestedMutSwap.lean`), whose
        concrete callers compile and prove closed `.NotStuck` adequacy today.
    -   By contrast, instantiating `swap<'0, T>(x: &'0 mut T, y: &'0 mut T)` at
        `T = &'2 mut (&'3 mut Int)` produces a **depth-3** signature
        `&'0 mut (&'2 mut (&'3 mut Int))`; as documented in
        [`DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean#L619-L626)
        and
        [`LIMITATIONS.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md)
        §3.2, concrete local-root `main` callers of depth-3 borrows remain
        blocked on `IrisWP/OwnVal.lean`'s hop-by-hop `ProjResMut` `resBor`
        propagation at `endMut`. Scoping Sub-Wave B3 to 2-tier nested `T` on
        bare-`T` / tuple-`T` generics (`outerRegionsOfImplicit r_tp = []`)
        unlocks genuine nested `&mut &mut` inside `T` with **full closed `main`
        `.NotStuck` adequacy** and **zero `IrisWP/*` monolith edits**.
-   **Companion Module Design
    (`Generic/SubstNestedTvar{Core,Regions,InitFinal,Invs,StateRel,Top}.lean`,
    `≤ 2,600` LOC each)**:
    1.  **`ValidTySubstNested2` & `FunDeclNested2SubstWF`**:
        -   `ValidTySubstNested2` enforces all five declared type-parameter
            bound obligations on every `tp ∈ tps`
            (`(tp.isCopy = true → τ.isCopy = true)`,
            `(tp.isFreeze = true → τ.isFreeze = true)`,
            `(tp.isSend = true → τ.isSend = true)`,
            `(tp.isSync = true → τ.isSync = true)`, and
            `(tp.noBorrows = true → τs.hasBorrows = false)`), pairwise region
            disjointness across `tps` and `fnRegions`, and permits each
            `τs := toSymbolicTy (θ tp.id)` to be either:
            -   borrow-free (`τs.hasBorrows = false ∧ τs.noRefInRef = true ∧
                τs.isFlatSymForget = true ∧ τs.noRawPtrRegions = true`), or
            -   2-tier nested mutable `.refMut ρ_out τ_in` with
                `τ_in.hasBorrows = true`, `τ_in.flatMut = true`,
                `τ_in.isFlatSymForget = true`, `τ_in.noRefInRef = true`,
                `τ_in.noRawPtrRegions = true`,
                `τ_in.containsRegion ρ_out = false`,
                `τ_in.allRegions.eraseDups = [ρ_in]`,
                `τ_in.nestedPairCleanAt ρ_in = true`, and
                `LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some
                (LLBCSharp.eraseTyData τ_in)` (guaranteeing Stage 1b
                `nestedChildEraseOk` and `wellShapedNested2Sig`).
        -   `FunDeclNested2SubstWF` enforces the standard `GFunDecl` syntactic
            closure guards (`(gfd.tyParams.map TyParamDecl.id).Nodup`,
            implicit-region completeness/uniqueness/disjointness from
            `gfd.regions`, `tvarIn gfd.tyParams`, `explicitRegsIn gfd.regions`,
            and top-level/`.pair`-only placement with `adtTyArgsNoBorrows` on
            `gfd.params` and `gfd.retTy`), plus `gfd.outlives = []`,
            `tp.outlivesRegions = []` on borrow-bearing `tp` (so
            `fd.outlives = []` for `InitSym.mkNested.houtlives`),
            `outerRegionsOfImplicit r_tp = []`, `fd.nestedInnerRegions ≠ []`,
            and `wellShapedNested2Sig fd.regions (fd.params.map Prod.snd)
            fd.retTy = true`.
    2.  **Value & Abstraction Lowering (Both Borrow-Free & 2-Tier Nested
        Branches, Preserving `SymId`s via `innerSymOf := id`)**:
        -   Parameterized by injective `(outerLoanOf : SymId → Loan)` (above
            explicit loans), while **preserving generic `SymId`s directly**
            (`innerSymOf := id`, since 2-tier nested lowering produces at most
            one concrete `.symB` per generic `.symB σ`, avoiding any
            cross-domain `SymId` collision between 2-tier nested `T` and
            borrow-free `U = Int` and discharging `FreshSym`,
            `DisjProjOutputNested`, and `InitSym.mkNested.hdisjExtParamsSym`
            directly from generic freshness/disjointness!). Branching on
            `(substGTySym θ (.tvar α)).hasBorrows`:
            -   **Borrow-free branch
                (`(substGTySym θ (.tvar α)).hasBorrows = false`,
                `τs := substGTySym θ (.tvar α)`)**: `.symB σ (.tvar α)` lowers
                to `.sym σ τs` (matching
                `ProjOutputNested.base (.symbolic ...)`), and the implicit
                `main` abstraction `A` for `r_tp` erases to `[]`.
            -   **2-tier nested branch (`θ α = .refMut ρ_out τ_in`)**:
                `.symB σ (.tvar α)` lowers to
                `.borrowMut (outerLoanOf σ) (.symB σ τ_in)`, and the generic
                implicit `main` abstraction `A` (`regions = [r_tp]`, holding
                `.projBorrows σ_ext (.tvar α) [r_tp]` and
                `.projLoans σ_in (.tvar α) [r_tp]`) lowers to the exact Stage 1b
                triple `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]` (at
                `[fanoutAbsId A.absId 0, fanoutAbsId A.absId 1, fanoutAbsId
                A.absId 2]` in `fd.regions = [ρ_out, ρ_in]` order) produced by
                `buildNestedAbsList` (`InitSym.mkNested` / `FinalSym.mkNested`
                with `pipeChildTys := fun _ => []` and
                `outerEdgeTys := fun _ _ => []`):
                -   `main_{ρ_out}` (`regions = [ρ_out]`, `waitsOn = []`,
                    `edgeOutTys = [(pipe_{ρ_in}.absId, [])]`): `vals =
                    [.borrowMut (outerLoanOf σ_ext) (.ignored τ_in), .loanMut
                    (outerLoanOf σ_in) τ_in]`, `projs = []`
                -   `pipe_{ρ_in}` (`regions = [ρ_in]`,
                    `waitsOn = [main_{ρ_out}.absId]`,
                    `edgeOutTys = [(main_{ρ_in}.absId, [])]`): `vals = []`,
                    `projs = [.pendingProjLoans (outerLoanOf σ_ext) τ_in [ρ_in],
                    .pendingProjBorrows (outerLoanOf σ_in) τ_in [ρ_in]]`
                -   `main_{ρ_in}` (`regions = [ρ_in]`,
                    `waitsOn = [pipe_{ρ_in}.absId]`, `edgeOutTys = []`):
                    `vals = []`, `projs = [.projBorrows σ_ext τ_in [ρ_in],
                    .projLoans σ_in τ_in [ρ_in]]` (with `noPureShr := true` via
                    `taintAllNoPureShr` since `hasMutSignature = true`).
    3.  **Statement & `StateRelGen` Lowering**:
        -   Straight-line `EvalOpGen` (`.move`, `.copy` plain, `.pair`),
            `EvalRvalGen`, `UpdatePlaceGen`, `SymEvalStmtGen` (`.assign`,
            `.seq`, `.ret`, `.skip`).
        -   `StateRelGen.toAbs (.empty)`, `StateRelGen.moveValue`,
            `StateRelGen.substSymBAt` (when
            `(substGTySym θ τ).hasBorrows = false`, lowered via
            `StateRelITree.toSymbolic`; when 2-tier nested, lowered to
            **`StateRelITree.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)`**
            composed with **`StateRelITree.substSymB σ_new σ_old`**, using the
            fact that `Val.substSymB` recurses inside `.borrowMut`!), and
            `StateRelGen.absPermProjs` (when `A` is erased, lowered via
            `StateRelITree.refl`; when 2-tier nested, lowered to
            `StateRelITree.absPerm` on `main_{ρ_out}` +
            `StateRelITree.absPermProjs` on `pipe_{ρ_in}` and `main_{ρ_in}`).
    4.  **Top-Level Theorem**: `borrowChecksSafeNested_of_genDeriv_nested2_with`
        (via `borrowChecksSafeNested_of_nested_compiled`), applied to
        `idGenDeriv` and `pairSwapGenDeriv` at `T = &'2 mut (&'3 mut Int)`!

--------------------------------------------------------------------------------

## 4. End-to-End `.NotStuck` Adequacy Deliverables (`Examples/`)

All new examples will be proved as closed, unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` theorems (with zero monomorphic
re-borrow-checking on any generic callee!) in two new modular example files
(`≤ 2,500` LOC each) and wired into
[`Examples/GenericSafe.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafe.lean)
and
[`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean):

1.  **`Examples/GenericSafeRepeatedLifetimes.lean` (plus modular companions
    `Examples/GenericSafeRepeatedChooseMut.lean` &
    `Examples/GenericSafeRepeatedMixedShr.lean` — Wave A, `7` new closed
    `.NotStuck` adequacy theorems)**:
    -   `id_same_mut_pair_adequate` (`id<(&'2 mut Int, &'2 mut Int)>`, mutating
        both aliased-lifetime fields to `100, 200`, asserting & returning `300`)
    -   `id_rep_mut_triple_adequate`
        (`id<((&'2 mut Int, &'3 mut Int), &'2 mut Int)>`, 3 borrows with
        repeated `'2` + distinct `'3`, returning `600`)
    -   `swap_same_mut_pair_adequate` (`swap<'0, (&'2 mut Int, &'2 mut Int)>`,
        swapping two pairs of `'2` borrows, asserting all 4 locals, returning
        `1000`)
    -   `choose_same_mut_pair_adequate`
        (`choose<'0, (&'2 mut Int, &'2 mut Int)>`,
        `remSlotTys = [(2, [.pair .int .int])]`, returning `330`)
    -   `swap_mixed_same_reg_adequate` (`swap<'0, (&'2 mut Int, &'2 Int)>`,
        mixed mutable + shared borrow on the same lifetime `'2`, returning
        `142`)
    -   `choose_mixed_same_reg_adequate` (`choose<'0, (&'2 mut Int, &'2 Int)>`,
        `remSlotTys = [(2, [.int])]`, directly exercising `giveBackLLBCTy?`'s
        `combinePairBackTy` fix and mixed `postSplitPendingAndClear` tainting on
        region `'2`, returning `142`)
    -   `choose_same_shr_pair_adequate` (`choose<'0, (&'2 Int, &'2 Int)>`,
        0-`DataVal` `.symProj` link on repeated shared lifetime `'2`, returning
        `99`)
2.  **`Examples/GenericSafeMutInT.lean` (plus modular companions
    `Examples/GenericSafeMutPairSwap.lean` &
    `Examples/GenericSafeComposeMut.lean` — Wave B, `5` new closed `.NotStuck`
    adequacy theorems)**:
    -   `pair_swap_mut_pair_adequate` (`pair_swap<&'2 mut Int, &'3 mut Int>`,
        multi-param mutable references, mutating both swapped references,
        returning `142`)
    -   `pair_swap_same_mut_pair_adequate`
        (`pair_swap<(&'2 mut Int, &'2 mut Int), &'3 mut Int>`, combining
        multi-param `<T, U>` + repeated lifetime `'2` inside `T` + `&mut` inside
        `T` and `U`, returning `342`)
    -   `id_twice_mut_int_adequate` (`apply_id_twice<&'2 mut Int>`,
        generic-calling-generic composition over `&'2 mut Int` via
        `SubstTopExpandCall`, mutating `*r = 42`, returning `42`)
    -   `id_nested_mut_int_adequate` (`id<&'2 mut (&'3 mut Int)>`, 2-tier nested
        `&mut` inside `T` via `SubstNestedTvar`, replacing inner `*r = &mut b`
        and mutating `**r = 30`, returning `40`)
    -   `pair_swap_nested_mut_int_adequate`
        (`pair_swap<&'2 mut (&'3 mut Int), Int>`, swapping 2-tier nested
        `&'2 mut (&'3 mut Int)` with `Int`, replacing inner borrow, returning
        `52`)

*(Total closed `.NotStuck` adequacy theorems in `Examples.lean`: `125 → 137`,
with `GenericSafe.lean`: `38 → 50`.)*

--------------------------------------------------------------------------------

## 5. Parallel Execution Order, `.olean` Checkpoints, & Verification Gates

All Lean implementation work is delegated to MCP-enabled `hydrogen-lean-lsp`
subagents (`Model="flash"`, using `call_mcp_tool(ServerName="lean-lsp", ...)`
for incremental checking):

1.  **Stage 1 (Plan Review Loop)**:
    -   Format this plan with `mdformat`, commit, and run `review-agent`
        (`review_timeout_seconds=3600`) iteratively until `review-agent` returns
        `0` comments.
2.  **Stage 2 (Parallel Core `Generic/*` Waves — 3 Disjoint Subagent Lanes)**:
    -   **Lane A** (`Generic/Syntax.lean` `instOutlives` +
        `Subst*Fanout*.lean` + `Generic/SubstTopExpandFanoutMerge.lean`): Wave A
        repeated-lifetime support.
    -   **Lane B2** (`Generic/SubstTopExpandCall.lean`): Sub-Wave B2 expand-mode
        `.callSymbolic` + `.mergeAbs`.
    -   **Lane B3** (`Generic/SubstNestedTvarCore.lean` +
        `Generic/SubstNestedTvarTop.lean`): Sub-Wave B3 2-tier nested
        `&mut &mut` inside `T`.
    -   *(First apply `Syntax.lean`'s `nodup_eraseDups` + `instOutlives`
        `.eraseDups` change and `SubstInitFinalDag.lean:1946`'s 1-line
        `List.mem_eraseDups.mp` unwrap — while Lane A applies the two fan-out
        1-line `List.mem_eraseDups` adjustments at
        `SubstInitFinalDagFanout.lean:1509` and
        `SubstInitFinalDagFanoutTop.lean:1745` — lock in upstream `.olean`s with
        targeted `timeout 300 lake build
        LeanDev.LLBCSharp.Generic.SubstTopExpand
        LeanDev.LLBCSharp.Generic.TaintFloor
        LeanDev.LLBCSharp.Generic.SubstInitFinalDag`, then run Lanes A, B2, and
        B3 completely in parallel on frozen upstream `.olean`s; run a single
        `timeout 300 lake build` checkpoint once all three lanes report `0`
        `lean-lsp` diagnostics.)*
3.  **Stage 3 (Parallel `Examples/*` Adequacy Waves — 2 Disjoint Subagent
    Lanes)**:
    -   **Lane E-A**: `Examples/GenericSafeRepeatedLifetimes.lean` (`7` adequacy
        theorems).
    -   **Lane E-B**: `Examples/GenericSafeMutInT.lean` (`5` adequacy theorems).
4.  **Stage 4 (Wiring, `LIMITATIONS.md` Refresh, Full Build Gate, &
    Implementation `review-agent` Loop)**:
    -   Wire all `12` new adequacy theorems into `Examples/GenericSafe.lean`
        (`50`) and `Examples.lean` (`137`), update `Examples/LIMITATIONS.md`
        §3.3 (and run `mdformat`), verify `lake build LeanDev LeanDev.Examples`
        +   `lake exe lean-dev` (`0` warnings, `exit 0`,
            `[propext, Classical.choice, Quot.sound]`, `0` TCB edits), and run
            `review-agent` loops on the implementation until `0` comments
            (`approve`).
