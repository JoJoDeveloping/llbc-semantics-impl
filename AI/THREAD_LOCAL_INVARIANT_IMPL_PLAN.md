# Detailed Implementation Specification: Thread-Local State Authority, Non-Atomic `PL`, `UnsafeCell`, & Concurrency

This document elaborates `AI/THREAD_LOCAL_INVARIANT_PLAN.md` (v18) with exact module boundaries, Lean 4.35.0 / `iris-lean` type signatures, and all implementation refinements from the Carbon High (#651) and Fable 5.2 XHigh (#653) reviews.

## Global Rules for All Implementation Workers

1. **Toolchain Invocation**: Always run Lean / Lake via `lake +leanprover/lean4:v4.35.0 --dir lean-dev ...` from `/usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe`.
   - When working in parallel with other workers, check individual files via `lake +leanprover/lean4:v4.35.0 --dir lean-dev env lean lean-dev/LeanDev/Path/To/File.lean` (avoid running concurrent full `lake build` while a peer worker is building).
2. **Zero `sorry` / Zero Admits**: Every theorem and instance in every `.lean` file you own must compile with **zero `sorry`s** and **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only).
3. **Blocker Protocol**: Do **not** paper over an unprovable statement by weakening soundness, adding `sorry`, or changing public adequacy theorems without reporting. If you discover a genuine mathematical blocker or unprovable theorem, **stop immediately and post `[blocker] @coordinator ...`** with the exact Lean goal and counterexample/obstruction.
4. **Scratch Hygiene**: Never leave temporary/scratch `.lean` files inside `lean-dev/`. Put any temporary probes in your own conversation artifact `scratch/` directory.

---

## Wave 0 — Leaf Cell Extraction (`LeanDev/PL/Cell.lean`)

- **Goal**: Break the `PL/Syntax.lean → LLBC/Syntax.lean` dependency for `Addr`, `Lit`, `Cell`, and `PLVal` so `LLBC.Val` can store `vs : PL.PLVal` directly without cyclic imports.
- **Files Owned**:
  - `lean-dev/LeanDev/PL/Cell.lean` (new)
  - `lean-dev/LeanDev/PL/Syntax.lean`
  - `lean-dev/LeanDev/PL.lean` (if needed to export `LeanDev.PL.Cell`)
- **Exact Specification**:
  - Move `BlockId`, `Offset`, `Addr` (with `Addr.shift` and its `@[simp]` lemmas `shift_blockId`, `shift_offset`, `shift_zero`, `shift_shift`), `Lit` (`int | unit`), `Cell` (`lit | ptr | bot`, plus `@[match_pattern] abbrev Cell.true` / `Cell.false`), and `PLVal := List Cell` (plus `PLVal.unit`, `PLVal.int`, `takeExact`, `getSlice`, `replacePrefix`, `setSlice` and all their lemmas from `PL/Syntax.lean:142–238`) into `LeanDev/PL/Cell.lean` **inside `namespace LeanDev.PL`** (with zero imports other than `Init`!).
  - Import `LeanDev.PL.Cell` at the top of `LeanDev/PL/Syntax.lean` so every existing `PL.Addr`, `PL.Lit`, `PL.Cell`, `PL.PLVal` name, constructor, notation, and theorem stays in the exact same `LeanDev.PL` namespace with zero downstream breakage.
  - Verify `lake +leanprover/lean4:v4.35.0 --dir lean-dev build LeanDev.PL` succeeds cleanly.

---

## Wave 1A — Parallel Roots: Layer 1 (`PL/Iris`) & Pure Syntax / `DataVal` / `SpecE`

### Slice `w1-pl` — Non-Atomic Race-Detecting `PL.Iris` & Discrete `NaHeapView`
- **Files Owned**: `lean-dev/LeanDev/PL/Iris/{Syntax,Semantics,Language,SemanticFacts,Equivalence,GhostState,WeakestPre}.lean`
- **Exact Specification**:
  1. **`PL/Iris/Syntax.lean`**:
     - Define `abbrev PosNat := { n : Nat // 0 < n }`, `inductive AccessState | idle | reading (n : PosNat) | writing` (`DecidableEq, Repr, Inhabited`), `structure MemCell where val : Cell; state : AccessState := .idle` (`DecidableEq, Repr, Inhabited`), and `abbrev RtMem := MemF (List MemCell)` (with `RtMem.ofMem (m : PL.Mem) : RtMem` mapping cells to `{ val := c, state := .idle }` and `RtMem.eraseAccessState : RtMem → PL.Mem` mapping `.val`).
     - Change `RtState.heap` from `PL.Mem` to `RtMem`. Provide `(∅ : RtMem)` empty-heap helpers.
     - Add intermediate runtime expressions `Expr.endLoad (a : Addr) (sz : Nat)` and `Expr.endStore (a : Addr) (v : PLVal)` (`toVal = none`, `isBubbleCtx` unchanged — **no `EctxItem` descends into `endLoad` or `endStore`**!).
  2. **`PL/Iris/Semantics.lean`, `Language.lean`, `SemanticFacts.lean`, `Equivalence.lean`**:
     - `initCallFrame` and `allocS`/`allocDynS` initialize all cells with `state := .idle`.
     - `freeS` and `popCallFrame` require `∀ mc ∈ blk, mc.state = .idle` (stuck = UB if any cell in a freed/popped block is mid-read or mid-write).
     - `outputS` checks block existence and `0 ≤ a.offset ≤ blk.length` without modifying `AccessState`.
     - Split `loadS` into 2-step `beginLoadS` (from `Expr.load (.val (.val [.ptr a])) sz` to `Expr.endLoad a sz`: checks `0 ≤ a.offset ∧ a.offset + sz ≤ blk.length` and per-cell `state ≠ .writing`, incrementing `idle ↦ reading ⟨1, _⟩`, `reading n ↦ reading ⟨n.val + 1, _⟩`; at `sz = 0` modifies 0 cells) and `endLoadS` (from `Expr.endLoad a sz` to `.val (.val vs)`: checks per-cell `∃ n_i : PosNat, state = .reading n_i`, decrementing `1 ↦ idle`, `k+2 ↦ k+1` independently per cell!).
     - Split `storeS` into 2-step `beginStoreS` (from `Expr.store (.val (.val [.ptr a])) (.val (.val v))` to `Expr.endStore a v`: requires `v ≠ []`, bounds, and per-cell `state = .idle`, setting `state := .writing`) and `endStoreS` (from `Expr.endStore a v` to `.val .unit`: requires per-cell `state = .writing`, writes `v[i]` with `state := .idle`).
     - Prove `Language.Atomic` (`WeaklyAtomic`) for `Expr.endLoad a sz` and `Expr.endStore a v` (note `Expr.load` and `Expr.store` are **no longer** `Atomic`). Update `Equivalence.lean` (relating `PL` big/small step on idle states to `PL.Iris` 2-step traces).
  3. **`PL/Iris/GhostState.lean` & `PL/Iris/WeakestPre.lean`**:
     - Define discrete UCMRA `NatAdd` (`val : Nat`, `op x y := ⟨x.val + y.val⟩`, `pcore _ := some ⟨0⟩`, `Valid _ := True`, `unit := ⟨0⟩`, `CoreId ⟨0⟩`, `IsInc`).
     - Define `CellFrag := Csum (Excl (DiscreteO Unit)) (DFrac × NatAdd × Agree (DiscreteO Cell))` and `NaHeapR` (`IsViewRelDiscrete NaHeapR` inside `Iris.Algebra.View`) replacing `HeapView Addr (Agree (DiscreteO Cell)) AddrMapF` in `PLGpreS` / `PLS`.
     - Keep existing notation `a ↦cell{dq} c` / `a ↦slice{dq} vs` as aliases (or primary names alongside `↦na_cell` / `↦na_slice`) so downstream syntax stays clean, preserving **100% of existing `Fractional`, `AsFractional`, `Timeless`, `Persistent (.discard)`, agreement, slice append/cons/singleton, alloc, and free lemmas**! (Note: `free` and `popCallFrame` use `a ↦slice{.own 1} vs`, where `.own 1` exclusivity proves `mc.state = .idle` via `NaHeapR`!)
     - Prove 1-step `twp_begin_load` / `twp_end_load` / `twp_begin_store` / `twp_end_store` (and `wp_*` counterparts), compose them via `twp.lift_base_step` + `twp.lift_atomic_base_step_no_fork` (and `twp.wp_step` for 1-`▷` `wp_load`/`wp_store`) so existing `twp_load`, `twp_load_with_size`, `twp_store`, `wp_load`, `wp_store` keep their exact signatures!
     - Add heterogeneous slice predicate `pointsToSliceHet (a : Addr) (dcs : List (DFrac × Cell)) : IProp GF` (with `pointsToSliceHet_nil`, `pointsToSliceHet_cons`, `pointsToSliceHet_append`, `pointsToSlice_eq_het`) + `twp_load_het` (`dcs ≠ []`, returning `dcs.map Prod.snd` and restoring `pointsToSliceHet a dcs`), plus `twp_output_of_cell` (proving `TWP (Expr.output [.ptr a])` from any single `a ↦cell{dq} c` without needing `bi ↦sz`!).

### Slice `w1-syntax` — Pure `LLBC` / `LLBCSharp` Syntax (`UnsafeCell` + Open `AdtSpec`), `DataVal`, & `SpecE`
- **Files Owned**:
  - `lean-dev/LeanDev/LLBC/{Syntax,DataVal,Holes,HoleLemmas,Extern}.lean` (`LeanDev/LLBC.lean`)
  - `lean-dev/LeanDev/LLBCSharp/Basic/*.lean`, `LeanDev/LLBCSharp/{Extern,StateWF/*,HLLC/*,Join/*}.lean`, `LeanDev/LLBCSharp.lean`
  - `lean-dev/LeanDev/Translation/Syntax.lean`
  - `lean-dev/LeanDev/ITree/Effect.lean`, `lean-dev/LeanDev/ITree/Iris/WeakestPre.lean`
- **Exact Specification**:
  1. **`LLBC/Syntax.lean` (importing `LeanDev.PL.Cell`)**:
     - Add `structure ThreadId where locName : Nat; naPool : Nat deriving DecidableEq, Repr, Inhabited`.
     - Add `abbrev CellId := Nat`, `abbrev AdtName := String`, `ModelTy` (`nat | int | bool | unit | prod | sum | list`), non-nested `ModelVal` (`nat | int | bool | unit | prod | inl | inr | listNil | listCons` with `DecidableEq, Repr, Inhabited`), `ModelTy.LeanTy`, `ModelValHasTy`, `defaultModelLeanVal`, `toModelVal`, `ofModelVal`, and codec bijection lemmas (`ofModelVal_toModelVal`, `ofModelVal_eq_some_iff`, `exists_of_modelValHasTy`).
     - Add `AdtFlags` (`isFreeze isSend isSync : Bool`) and mutual `TyList / AdtSpec / Ty` (replacing `ExternTy` / `ExternVal` and `.extern`), with `Ty.mkAdt` helper, leaf `@[induction_eliminator] theorem Ty.leaf_ind` so existing `induction τ` proofs work unchanged, `Ty.sizeof` (`1 ≤ τ.sizeof`), `Ty.isFreeze`, `Ty.isSend`, `Ty.isSync`.
     - Keep `LLBC.Val` **non-mutual**, replacing `| extern e ev ptrs` with:
       - `| unsafeCell (τ : Ty) (cid : CellId) (vs : PL.PLVal)`
       - `| unsafeCellShr (τ : Ty) (cid : CellId) (γ_sh : Nat)`
       - `| adt (s : AdtSpec) (mv aux : ModelVal) (vs : PL.PLVal)`
       - `| adtShr (s : AdtSpec) (mv aux : ModelVal)`
       (`isLLBC = true`, `hasOuterLoan = false`, `hasNoLoanShr = true`, `stripShrLoans = self` on all four; `CopyVal` has no constructors for them since `!isCopy`).
     - Update `ValConcretizes` (legacy pure helper if still referenced before Wave 1B, or keep clean for `Holes`/`HoleLemmas`).
  2. **`LLBCSharp/Basic/Syntax.lean`, `DataVal.lean`, `LLBC/DataVal.lean`, `Translation/Syntax.lean`, `StateWF/*`, `HLLC/*`, `Join/*`**:
     - Keep `LLBCSharp.Ty` **non-mutual**: add `| unsafeCell (τ : Ty)` (`sizeof := τ.sizeof`, `containsRegion ρ := τ.containsRegion ρ`, `hasBorrows := τ.hasBorrows`, `hasShrBorrows := τ.hasShrBorrows`, `hasMutBorrows := τ.hasMutBorrows`, `isCopy := false`, `tyNoNestedRef (.unsafeCell τ) := !τ.hasBorrows`) and `| adt (s : LLBC.AdtSpec)` (replacing `| extern (e : LLBC.ExternTy)`).
     - In `LLBCSharp/Basic/DataVal.lean`: `DataTy` has `| cellId | adt (name : LLBC.AdtName) (model : LLBC.ModelTy)` (`eraseTyData (.unsafeCell _) := .cellId`, `eraseTyData (.adt s) := .adt s.name s.model`); `DataVal` has `| cellId (cid : LLBC.CellId) | adt (name : LLBC.AdtName) (mv : LLBC.ModelVal)` (**7 constructors total**).
     - `defaultValOfDataTy (.cellId) := .cellId 0`; `defaultValOfDataTy (.adt n m) := .adt n (LLBC.toModelVal m (LLBC.defaultModelLeanVal m))`.
     - Prove all `eraseDataTy`, `eraseTy`, `toDataVal`, `ofDataVal`, `toDataValD`, `ofDataValD` bijection lemmas (`toDataVal_unsafeCell_eq`, `toDataVal_adt_eq`, `ofDataVal_toDataVal`, `ofDataVal_eq_some_iff`, `exists_of_dataValHasTy`).
     - Define pure `OwnPlainValTyLLBC`, `ShrPlainValTyLLBC`, and `ShareRel` in `LeanDev/LLBC/DataVal.lean` (with `ShareRel v_own u_shr → (OwnPlainValTyLLBC τ v_own hv ↔ ShrPlainValTyLLBC τ u_shr hv)`).
  3. **`ITree/Effect.lean` & `ITree/Iris/WeakestPre.lean`**:
     - Define `SpecRetShape` (`data (τ : DataTy) | optData (τ : DataTy) | scopeJoin | shrAllocWitness | shrReadWitness (τ : DataTy)`) — wait: since `ITree/Effect.lean` is imported *before* `LLBCSharp/Basic/DataVal.lean`, put `SpecE` (`SpecRetShape`, `SpecCall`, `SpecE`) in a new leaf file **`LeanDev/LLBCSharp/SpecE.lean`** (importing `ITree/Iris/WeakestPre.lean` and `LLBCSharp/Basic/DataVal.lean`), and put domain-agnostic `MagicSpecs.empty`, `MagicSpecs.ofAtomic` (`(M \ ↑(N i), ∅)`), and `OFE` / `IsCOFE (MagicSpecs GF Eff)` + `wpWith` `NonExpansive` in `LeanDev/ITree/Iris/WeakestPre.lean`! *(Verify import DAG has zero cycles!)*

---

## Wave 1B — Parallel: `LLBC/Iris` (`NaCInv` + `GhostState` + `Reorg` + `WeakestPre`) & `Elab` (`CompileLLBC`)

### Slice `w1-llbc-iris` — `NaCInv`, VerusBelt `PCell`, Open `SemAdtEnv`, `LLBCThread γt`, & `LTWP`/`LWP`
- **Files Owned**: `lean-dev/LeanDev/LLBC/Iris/{NaCInv,Syntax,GhostState,Reorg,WeakestPre}.lean`, `lean-dev/LeanDev/LLBC/Iris.lean`
- **Exact Specification**:
  1. **`LLBC/Iris/NaCInv.lean`**: Implement single-functor `NaCInvF`, `NaCInvG` (extending `NaInvG`), `NaCInv.own` (`Fractional`, `Timeless`, `own_valid`, `own_one_l`), `na_cinv` (`Persistent`, `Contractive`), `NaCInv.alloc_strong`, `NaCInv.alloc`, `NaCInv.acc` (returning `NonAtomicInvariant.own p (F \ ↑N)` and closing wand), and `NaCInv.cancel` (`na_cinv p N γ P -∗ own γ 1 ={E}=∗ ▷ P`).
  2. **`LLBC/Iris/GhostState.lean`**:
     - Namespaces: `syncN : Namespace`, with pairwise disjoint sub-namespaces `pcellN := syncN .@ "pcell"`, `unsyncN := syncN .@ "unsync"`, `libSyncN := syncN .@ "lib"`, `chanN := syncN .@ "chan"`.
     - Persistent loan addresses: `LoanAddrF := constOF (Agree (DiscreteO PL.Addr))`, `ℓ ↦addr a := iOwn (E := loanAddrElem) ℓ (toAgree ⟨a⟩)`, `loanAddrTok_alloc` (`⊢ |==> ∃ ℓ, ℓ ↦addr a` and cofinite `∀ L : List Loan, ⊢ |==> ∃ ℓ ∉ L, ℓ ↦addr a`), `loanAddrTok_agree` (zero `ownAddrMap`!).
     - `PCellF := ProdOF (ExclAuth.ExclAuthURF (constOF (Option (DiscreteO PL.PLVal)))) (constOF (Option (Prod Qp (Agree (DiscreteO Qp)))))`, `pcellAuth`, `pcellFrag`, `pcellPark`, `P_pcell`.
     - Stratified `LLBCBaseGpreS` / `LLBCBaseGS` (including `loc_pre`, `loanAddrElem`, `pcellElem`, `NaCInvG`, `CInvG`; canonical bundle `LLBCS` updated with all functors!) and `LLBCGS` extending `LLBCBaseGS` with `(adtEnv : SemAdtEnv hlc GF)` + `(adtEnv_wf : WellFormedSemAdtEnv adtEnv)` and constructor `LLBCGS.ofBase`.
     - `SemTyInterp`, `SemAdtEntry`, `SemAdtEnv` (`SemAdtEnv.empty`), `evalTyListSem` / `evalAdtSpecSem` / `evalTySem`, `HasValConcretizes` (`PlainValConcretizes` bridge), `ownValCellsNoAddr γt v`, `ownValCells γt a v`, `ownVal γt v vs := HasValConcretizes v vs ∗ ownValCellsNoAddr γt v`, `ℓ ↦mut[γt] v`, `shrValCells γt q a u`, `ℓ ↦shr[γt]{q} u`.
     - Prove `pcell_checkout`, `pcell_checkin`, `pcell_atomic_acc`, `pcell_unshare`, `shareValCells` (`|={E}=>`, any `E`), `unshareValCells` (`|={E}=>`, `↑syncN ⊆ E`), `ownVal_send`, `ownValCells_send`, `UnsafeCellPerm_send`, `shrValCells_sync`.
     - Define `loc ↦llbc[γt]{dq} v` (`γt.locName ↪◯MAP[loc]{dq} v`, plus `b ↦var[γt]{dq} v` and `u ↦anon[γt]{dq} v`), `ownStateCells γt Ω`, and 6-line `LLBCThread γt`! Prove `llbcThread_checkout_place` / `checkin_place` and `unpack_anon` / `pack_anon` / `unpack_var` / `pack_var` (`==∗`).
  3. **`LLBC/Iris/Reorg.lean` & `WeakestPre.lean`**:
     - Define `LUpd γt E P`, `LTWP γt e s E Φ`, `LWP γt e s E Φ` (`LUpd_LTWP`, `LUpd_LWP`, `LTWP.to_LWP`).
     - Port all reorganization view-shifts in `Reorg.lean` to `LUpd γt E` (`↑syncN ⊆ E` only where `unshareValCells` is invoked; `E` unconstrained elsewhere!).
     - Port all operand, rvalue, assignment, branch, loop, call (`wp_call_invoke`, `wp_pl_call_invoke`), and `llbc_adequacy_empty` rules in `WeakestPre.lean` from `LLBCInv` + `TWP`/`WP` to `LTWP γt` / `LWP γt` (holding `LLBCThread γt` linearly across 2-step `PL.Iris` loads/stores with zero `Language.Atomic` assumptions!).

### Slice `w1-elab` — `#compile_llbc` & Translation Elaborators (Parallel with `w1-llbc-iris`!)
- **Files Owned**: `lean-dev/LeanDev/Elab/{TranslateITree,StateRelITree,CompileLLBC,Tests}.lean`
- **Exact Specification**:
  - Add mutual `Lean.ToExpr` instances for `LLBC.ModelTy`, `LLBC.AdtFlags`, `LLBC.TyList`, `LLBC.AdtSpec`, `LLBC.Ty`, and `LLBCSharp.Ty` / `DataTy`.
  - Add `LLBC.toModelVal` and `LLBC.ofModelVal` to `stage1OpaqueList` (`CompileLLBC.lean:537`).
  - Update `isDataValScrutReduced`, `reduceDataValScrut?` (`toDataVal_unsafeCell_eq` with `recStep := true`, `toDataVal_adt_eq` with `recStep := false`, plus `toDataValD` counterparts), `matchDataValCases` (7 constructors including `.cellId` and `.adt`), and bump the `DataVal.rec` scrutinee index in `abstractDataValRec?` / `normalizeDataValRec?` (`args.size < 9`, `args[8]!`).
  - Verify `LeanDev.Elab.Tests` compiles cleanly with zero `sorry`s.

---

## Wave 1C → 1F — Porting `LLBCSharp/IrisWP`, `LinkedProg`, `Adequacy`, & Existing Examples

- **Wave 1C (`OwnVal.lean`, `OwnState.lean`, `LLBCBridgeRules.lean`)**:
  - `OwnVal.lean`: Lift `OwnPlainValTyLLBC` / `ShrPlainValTyLLBC` to `OwnPlainValTy` / `ShrPlainValTy` (adding `.unsafeCell` and `.adt` cases + inversion lemmas); split `ValMatchesLLBCOwn` / `ValMatchesLLBCShr`; thread `γt : LLBC.ThreadId` into `shrValCellsN γt`, `OwnShrPayload γt`, `OwnValLoanFrac γt`, `OwnValFrac γt`; replace synchronous `OwnShrPayload.one_equiv` with plain-`fupd` `OwnShrPayload.share_from_own` (`|={M}=>`) and `OwnShrPayload.unshare_to_own` (`↑syncN ⊆ M → ... ={M}=∗ ...`).
  - `OwnState.lean` & `LLBCBridgeRules.lean`: Parameterize `OwnStateWith γt` / `OwnStateFrameAt γt` (never containing `LLBCThread γt`!); replace `∃ u_pl, u_pl ↦anon ...` in `absMutLoanInputs γt` and `absMutBorrowOutputs γt` with detached `(L ℓ) ↦mut[γt] v`; keep `InterpAbs γt M` as a `LLBCThread`-free plain `|={M}=>`; port bridge rules to `LTWP γt` / `LWP γt` / `LUpd γt`.
- **Wave 1D (Parallel Disjoint `LLBCSharp/IrisWP` Middle Tier)**:
  - `w1-reorg-rb`: Port `ReorgSound.lean`, `SharedReborrowBase.lean`, `Reborrow*.lean`, `StateRelReborrow*.lean`, `StateRelSound.lean` (unpacking `optAnonPt` up front in `stateRel_toAbs_sound` via `LUpd γt E`!), `StateRelComplete.lean`, `PureReorgRelFacts.lean`, `PureCallSpecFacts.lean`.
  - `w1-eval-assign`: Port `EvalAssignSound.lean` (`ShrPlainValTy` symbolic subst + 2-step `Copy-SharedLoan` via closing-wand heterogeneous slice assembly feeding `twp_load_het` and `twp_output_of_cell`, deleting all 1-step `HeadStep.loadS`/`PLStateInterp` bypasses!).
- **Wave 1E (`StmtSound.lean`, `FnSound.lean`, `Adequacy.lean`, `LinkedProg.lean`)**:
  - `StmtSound.lean` & `FnSound.lean`: Replace `HasValConcretizes v vs ∗ (u ↦anon v)` in `funSpecPre γt` / `funSpecPost γt` with detached `ownVal γt v vs`; prove `tyMatchesLLBC_send` & `shrTokMatch_send`; port `StmtGoal` & `fn_body_sound_sym` to `LWP γt` (`↑syncN ⊆ E`); drop unused `v_llbc` from `InitSymLeaf` & `RetSymLeaf`.
  - `Adequacy.lean`: Preserve **exact public signatures** of `pl_adequate_of_itree_wp`, `pl_not_panic_of_itree_wp`, etc. for pure safe `LLBC` programs (`EmptyE`, `SemAdtEnv.empty`) so all 32 safe `Examples/*.lean` files compile with **zero edits**!
  - `LinkedProg.lean`: Add `adtEnv : ∀ {hlc GF} [LLBC.Iris.LLBCBaseGS hlc GF], LLBC.Iris.SemAdtEnv hlc GF := fun => .empty` (and `adtEnv_wf`) to `LinkedProg`; parameterize `ExternFnBodySound` & `linkedProg_fnSpecs_sound` over `[LLBC.Iris.LLBCBaseGS hlc GF]` (binding `letI : LLBC.Iris.LLBCGS hlc GF := .ofBase lp.adtEnv lp.adtEnv_wf`!) and `MSpecs : LLBC.ThreadId → MagicSpecs GF Eff`, proving `□ (∀ γt E, ⌜↑syncN ⊆ E⌝ -∗ @ProgFnSpecs ... { mspecs := MSpecs γt } γt st E ...)`.
- **Wave 1F (Port 5 Existing Unsafe Examples + Full Phase-1 Build Verification)**:
  - Port `Examples/Utils/*`, `UnsafeCastSumToPair.lean`, `UnsafeRawPtrAsMutFromMut.lean`, `UnsafeRawPtrAsRefFromRef.lean`, `UnsafeExternIntList.lean` (defining `IntList` as an external `SemAdtEnv` module!), and `UnsafeExternIntVec.lean` (defining `IntVec` as an external `SemAdtEnv` module!), deleting all `.rawPtr` tombstones and `plainCells` boilerplate. Run full `lake build` on all 725+ jobs!

---

## Phase 2 — Atomics, Fork/Scope, & `UnsafeCell` Library Suite (Waves 2A → 2C)

- **Wave 2A (Concurrency & Atomic Infrastructure)**:
  - Add 1-step `atomicLoad`, `atomicStore`, `cas` and `Stmt.fork` (`Expr.forkDetached`, `Expr.forkChan`, `Expr.threadRoot`) + `WP` lifting rules in `PL/` & `PL/Iris/` (`ThreadPool` concurrent adequacy in `Adequacy.lean` / `LinkedProg.lean`).
  - Add `mkThreadMSpecs` Banach fixpoint (`COFE (ThreadId → MagicSpecs GF SpecE)`, using `(BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist` for `"spawn"`/`"scope"`) in `LLBCSharp/SpecE.lean` / `LinkedProg.lean`.
- **Wave 2B (Parallel Independent Library & Example Modules Built on `UnsafeCell`!)**:
  - `w2-unsafecell-cell`: `LeanDev/Examples/Lib/UnsafeCell.lean` (`unsafe_cell_new`, `into_inner`, `get_mut`, `from_mut`, `get` with `emitBack := true`) + `LeanDev/Examples/UnsafeCellAndCell.lean` (Verus-style tracked `UnsafeCell` example + `Cell<T>` via `NaCInv` + safe aliasing test `alias_test(&c, &c) == 20` & `alias_test(&a, &b) == 10`!).
  - `w2-refcell-rc`: `LeanDev/Examples/UnsafeRefCellAndRc.lean` (`RefCell<T>` `with_borrow` / `with_borrow_mut` combinators + `Rc<T>` `new`/`clone`/`deref`/`drop` + `Rc<Cell<Int>>` / `Cell<Rc<Int>>`!).
  - `w2-atomic-mutex`: `LeanDev/Examples/UnsafeAtomicAndMutex.lean` (`AtomicI32` 1-step `load`/`store`/`cas` + spin-locked `Mutex<T>` `with_lock` combinator with `unsafe impl Sync`!).
  - `w2-spawn-scope`: `LeanDev/Examples/UnsafeSpawnAndScope.lean` (detached `spawn`, `JoinHandle<T>` joinable `spawn`, and `thread::scope` sharing `&'env T`, `&'env mut T`, and `&'env Mutex<Int>` across threads!).
- **Wave 2C (Final Integration & Axiom Audit)**:
  - Register all Phase-2 examples in `LeanDev/Examples.lean`, run full `lake +leanprover/lean4:v4.35.0 --dir lean-dev build`, and verify `#print axioms` shows only `[propext, Classical.choice, Quot.sound]`.
