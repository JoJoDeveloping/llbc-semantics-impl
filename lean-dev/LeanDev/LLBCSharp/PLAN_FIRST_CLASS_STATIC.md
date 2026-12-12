# Architectural & Implementation Plan: Streamlined First-Class `'static` Lifetimes

> **Status: Implemented & Verified (`feat/first-class-static`, Waves W1–W6
> Complete)** — All core `Basic/*`, `StateWF/*`, `IrisWP/*`, `Elab/*`,
> `Generic/*` (`SubstStatic.lean`, regionless `BoxLeakGenDeriv.lean`),
> `Examples/Lib/SpawnStaticSound.lean`, and flagship case studies
> (`Examples/StaticLifetimes.lean`, `Examples/GenericSafeInstBoxLeak.lean`)
> compile with `0` errors, `0` warnings, and standard axioms
> `[propext, Classical.choice, Quot.sound]`.

## 1. Architectural Overview, Core Invariants, & Zero-Churn Scope Boundary

[`Examples/Lib/BoxLeakVal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakVal.lean#L33-L59)
and
[`Generic/BoxLeakGenDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BoxLeakGenDeriv.lean#L23-L57)
currently approximate `'static` using a caller-quantified finite lifetime `'0`
(`fn box_leak_val<'0>(x: T) -> &'0 mut T`, emitting a dummy backward closure and
forcing `main` to declare an unused region parameter `'0`), while
[`Examples/Lib/SpawnSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean#L1071-L1090)
restricts `spawn_detached` to borrow-free environments
(`τ_Env.hasBorrows = Bool.false`), blocking idiomatic Rust patterns that leak a
heap allocation into `&'static mut U` or `&'static U` and share `'static`
references across detached threads or `T: 'static` generics.

### 1.1 Two Crisp Design Invariants

1.  **Zero Backward Closures for `'static` (`staticRegion := 0xFFFFFFFF`)**:
    `staticRegion : LLBC.RegionVar := 0xFFFFFFFF` is never listed in
    `fd.regions`, implicitly outlives every lifetime (`'static : 'a`), and never
    emits a backward closure in ITree semantics (`EraseReturn*`,
    `wrapReturnData*`, `applyCallSymbolic*`, `finalCont*ITree`) or Iris
    postconditions (`funSpecPost`, `funSpecPostNested`).
2.  **Flat-Pointee Top-Level/Pair `'static` Type Discipline
    (`Ty.staticShapeOk`)**: Directly under `&'static U` or `&'static mut U`, the
    pointee `U` is borrow-free (`!U.hasBorrows && U.noRawPtrRegions`, e.g.
    `Int`, `(Int, Bool)`, `Option<Int>`, `Cell<Int>`, `Mutex<Int>`,
    `AtomicI32`), and `staticRegion` is forbidden inside `.sum`, `.adt`,
    `.unsafeCell`, and non-static `.ref` / `.refMut` (`ρ ≠ staticRegion`). Thus
    `staticRegion` occurs **only** at top-level or `.pair`-nested `&'static U` /
    `&'static mut U` leaves with `!U.hasBorrows`.

### 1.2 Complexity Eliminated by Construction

-   **Zero TCB / translation edits**: `LeanDev/LLBC/*`, `LeanDev/PL/*`,
    `LeanDev/ITree/*`, and `LeanDev/Translation/*` stay **`0`-byte modified**
    (`RegionVar` is `Nat` in
    [`LLBC/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Syntax.lean#L142),
    and `MemSwapBorrow.lean` needs zero nested-`'static` swap logic — only
    1-line `hasNonStaticMutSignature` / `regionsStaticWF` alignment in W4).
-   **Zero `.symB` or `AbsProj` carrying `staticRegion`**: `Ty.isSymProjHead`
    ([`Basic/SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L329-L331))
    holds only on `.adt`/`.sum`, and nested `.refMut` projectors require
    `τ_in.hasBorrows = true`. With `staticShapeOk` and
    `!τ.containsRegion staticRegion` on `ToAbs.symB` /
    `StateRel.toSymbolicWithBorrows` / `joinNestedMutBor`, **no `.symB` or
    `AbsProj` in `Ω` ever mentions `staticRegion`**, and every `A_static`
    (`A.isStatic := A.regions == [staticRegion]`) has **`A_static.projs = []`
    invariantly**.
-   **Zero Stage 1b/2b nested-DAG classifier edits**: `isStage1aFlatSig` /
    `isStage1bNested2Sig`
    ([`IrisWP/StmtSoundDagContract.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagContract.lean#L377-L390)),
    `wellShapedNested2Sig`
    ([`Basic/SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1304-L1325)),
    `wellShapedDagSig`
    ([`Basic/SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean#L570-L589)),
    `splitPendingMutBorrow{,Multi}`, and `expandSymRefMutNested` stay **`0`-byte
    modified**.

### 1.3 Scope Boundary & Explicit Non-Goals

-   **In scope** (verified end-to-end in §5): true `'static` `box_leak_val` &
    regionless `leak_and_swap<T: NoBorrows + 'static>` (`Int`, `Cell<Int>`);
    mutable-to-shared `freezeStatic`
    (`make_static_mutex -> &'static Mutex<Int>`); detached `spawn_detached` over
    `Send` `'static` references (`&'static AtomicI32`, `&'static Mutex<Int>`,
    pairs); and polymorphic `TyParamDecl.isStatic` (`id<T: 'static>`,
    `pair_swap<T: 'static, U: 'static>` at `&'static Int`, `&'static mut Int`)
    via `Generic/SubstStatic.lean` (`< 500` lines).
-   **Out of scope (explicit non-goals)**: nested borrows under `'static`
    (`&'static (&'a U)`, `&'static mut (&'static Int)`), mutable borrows
    wrapping `'static` (`&'a mut (&'static U)`), `'static` inside `.sum` or
    `.adt` arguments (`Option<&'static Int>`, `MutexGuard<'static, Int>`),
    reborrowing `&mut *p` or `&mut (*p).0` from `p : &'static mut _` into a new
    `'static` mutable reference outliving `p` (finite `'a` reborrows
    `let q: &'0 mut _ = &mut *p` work unchanged via `Reorg.endMutBorrow`),
    return-position `'static ↦ 'a` lifetime coercion
    (`fn coerce<'0>(p: &'static [mut] U) -> &'0 [mut] U { p }`, whereas
    call-argument `'static ↦ 'a` coercion works unchanged once any inner shared
    sub-borrows have ended), passing an outer `&'static U` reference `q` to a
    call (or freezing `p` via `freezeStatic`) while an inner shared sub-borrow
    `sub = &((*q).0)` is simultaneously still live (passing `sub` itself works
    directly, and once `sub` dies `Reorg.endSharedLoan` restores plainness on
    `q`/`p`), returning duplicated `'static` shared references
    `(p, p) : (&'static U, &'static U)` sharing a single loan ID or returning
    `'static` shared sub-borrows `&((*q).0) -> &'static U`, retaining `'static`
    typing across `if cond { p1 } else { p2 }` joins of two pre-existing
    simultaneously live `&'static U` shared borrows (usable at finite `'a` via
    `reborrowSharedBorrow` `regions := []` when both loans pre-exist on both
    branches), and heterogeneous branch joins mixing a branch-local newly leaked
    `'static` borrow with a stack or still-live outer `'static` borrow
    (`if cond { box_leak_val(1) } else { &mut local_y / p1 }`, out of scope even
    at finite `'a`).

--------------------------------------------------------------------------------

## 2. `staticRegion`, `Ty.staticShapeOk`, & Zero-Backward-Closure Alignment

### 2.1 Core Definitions (`Basic/{Syntax,Val,State,RefinementBase}.lean`)

1.  **Reserved `'static` region & non-static region filter** (in
    [`Basic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean)
    and
    [`Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean)):

    ```lean
    abbrev staticRegion : LLBC.RegionVar := 0xFFFFFFFF
    def Ty.nonStaticRegions (τ : Ty) : List RegionVar :=
      τ.allRegions.filter (· != staticRegion)
    ```

2.  **Flat-pointee `'static` shape check (`Ty.staticShapeOk` &
    `llbcTyStaticShapeOk`)** (placed after `Ty.noRawPtrRegions` in
    [`Basic/RefinementBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementBase.lean#L153-L159),
    with a mirrored `llbcTyStaticShapeOk : LLBC.Ty → Bool` so `LLBC/*` stays
    untouched):

    ```lean
    def Ty.staticShapeOk : Ty → Bool
      | .bool | .int | .unit | .rawPtr _ => Bool.true
      | .pair τ₀ τ₁ => τ₀.staticShapeOk && τ₁.staticShapeOk
      | .sum τ₀ τ₁ =>
          !τ₀.containsRegion staticRegion && !τ₁.containsRegion staticRegion &&
          τ₀.staticShapeOk && τ₁.staticShapeOk
      | .ref ρ τ | .refMut ρ τ =>
          if ρ == staticRegion then !τ.hasBorrows && τ.noRawPtrRegions
          else !τ.containsRegion staticRegion && τ.staticShapeOk
      | .unsafeCell τ => !τ.containsRegion staticRegion && τ.staticShapeOk
      | .adt s => !s.containsRegion staticRegion
    ```

    Scoping `noRawPtrRegions` strictly to `'static` pointees gives unconditional
    bridge lemmas `staticShapeOk_of_not_containsStatic`
    (`!τ.containsRegion staticRegion → τ.staticShapeOk = Bool.true`, hence
    `τ.hasBorrows = Bool.false → τ.staticShapeOk = Bool.true`, preserving
    existing parametric `hasBorrows = Bool.false` WF theorems in
    `BoxLeakVal.lean`, `RefMutSpecs.lean`, and `MemSwapBorrow.lean`) and
    `nonStaticRegions_eq_allRegions`
    (`!τ.containsRegion staticRegion → τ.nonStaticRegions = τ.allRegions`).

3.  **Static abstraction & reserved-borrow helpers** in
    [`Basic/Val.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean#L298-L303)
    and
    [`Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean#L264-L267):

    -   `RegionAbs.isStatic (A : RegionAbs) : Bool := A.regions ==
        [staticRegion]`.
    -   `Hole.insideStaticAbs (Ω : State) (h : Hole) : Bool` checking whether
        `h.absId?` resolves to `some A` with `A.isStatic = true`.
    -   `Val.containsBorrowRes`, `RegionAbs.containsBorrowRes`, and
        `State.containsBorrowRes (Ω : State) (ℓ : Loan) : Prop` (matching
        `.borrowRes ℓ' _` only, used by `freezeStatic`).

4.  **Signature WF (`FunDecl.regionsStaticWF`) & non-static mutable signature
    (`FunDecl.hasNonStaticMutSignature`)** in
    [`Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean#L1435-L1453):

    ```lean
    def FunDecl.regionsStaticWF (fd : FunDecl) : Bool :=
      !fd.regions.contains staticRegion &&
      (!fd.regions.isEmpty || !fd.emitBack) &&
      fd.outlives.all (fun (r₁, r₂) => r₁ != staticRegion && r₂ != staticRegion) &&
      fd.params.all (fun (_, τ) =>
        τ.staticShapeOk && τ.nonStaticRegions.all fd.regions.contains) &&
      fd.locals.all (fun (_, τ) => τ.staticShapeOk) &&
      fd.retTy.staticShapeOk &&
      fd.retTy.nonStaticRegions.all fd.regions.contains &&
      fd.body.staticShapeOk

    def Ty.hasNonStaticMutBorrows : Ty → Bool
      | .bool | .int | .unit | .rawPtr _ => Bool.false
      | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNonStaticMutBorrows || τ₁.hasNonStaticMutBorrows
      | .ref _ τ | .unsafeCell τ => τ.hasNonStaticMutBorrows
      | .refMut ρ τ => (ρ != staticRegion) || τ.hasNonStaticMutBorrows
      | .adt s => s.hasMutBorrowsIn (s.allRegions.filter (· != staticRegion))

    def FunDecl.hasNonStaticMutSignature (fd : FunDecl) : Bool :=
      fd.emitBack ||
      fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) ||
      fd.retTy.hasNonStaticMutBorrows
    ```

    (where `Stmt.staticShapeOk` recursively checks `Ty.staticShapeOk` on all
    type annotations in `Place.var` and `Operand.{left,right}`). Under
    `fd.regionsStaticWF = true`, if `fd.regions = []` then `fd.emitBack = false`
    and every parameter/return `nonStaticRegions` is `[]`, giving the key
    identity `(fd.hasNonStaticMutSignature && !fd.regions.isEmpty) =
    fd.hasNonStaticMutSignature`.

### 2.2 Zero-Backward-Closure Alignment Across Semantics, Linking, & Elaboration

Replace `fd.hasMutSignature` (and `allRegions ⊆ fd.regions`) with
`fd.hasNonStaticMutSignature` (and `fd.regionsStaticWF` /
`nonStaticRegions ⊆ fd.regions`) across all backward-closure gates:

-   [`Basic/SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean):
    -   `EraseReturn` (`#L285`), `wrapReturnData` (`#L312`), `EraseReturnNested`
        (`#L384`), `wrapReturnDataNested` (`#L425`), `EraseReturnDag` (`#L538`),
        and `wrapReturnDataDag` (`#L579`): gate on
        `fd.hasNonStaticMutSignature && !fd.regions.isEmpty`.
    -   `SemEnv.restrictBacks` (`#L2902-L2909`) &
        `SemEnv.restrictToState_eq_of_live_agree` (`#L2995-L3060`): canonicalize
        static abstraction closures inside `SemEnv.restrictBacks` to `(absId, if
        (Ω.findAbs? absId).any RegionAbs.isStatic then (fun _ => .ret []) else
        b)`, scope exact `SemEnv.getBack_restrictToState` to `!A.isStatic` (with
        `isSome` preservation when `A.isStatic`, updating
        `Elab/CompileLLBC.lean#L2032` and `Generic/TaintFloor.lean#L618`), and
        relax `SemEnv.restrictToState_eq_of_live_agree` (`#L3034`) to require
        only `(ρ₁.getBack A.absId).isSome = (ρ₂.getBack A.absId).isSome` when
        `A.isStatic` (so post-`mergeAbs` / `absPerm` static closures normalize
        cleanly across `ITree.loop`).
    -   `bindCallBacksFor` (`#L3164`) and `bindCallBacksDagAux` (`#L3198`): bind
        returned `backs` onto `(As.filter (!·.isStatic))` (1-to-1 with
        `fd.regions`) and bind `fun _ => .ret []` onto any `A ∈ As` with
        `A.isStatic = true`.
    -   `applyCallSymbolicITree` (`#L3187`), `applyCallSymbolicDagITree`
        (`#L3239`), `finalContITree` (`#L3587`), `finalContNestedITree`
        (`#L3794`), and `finalContDagITree` (`#L4032`): gate on
        `fd.hasNonStaticMutSignature`.
    -   `SymEvalStmtITree.callSymbolic` (`#L3324-L3331`) and `callSymbolicDag`
        (`#L3344-L3352`): relax `hret_regs` to `fd.retTy.nonStaticRegions`,
        check `hchild_call` / `hedge_call` / `hnoPureShr_call` on
        `As.filter (!·.isStatic)` (requiring `A.noPureShr = false` when
        `A.isStatic`), and use `fd.hasNonStaticMutSignature` in `noPureShr`.
    -   `initSymWrapITree` (`#L3520-L3526`), `BorrowChecksSem` (`#L3601-L3611`),
        `BorrowChecksSemNested` (`#L3808-L3818`), and `BorrowChecksSemDag`
        (`#L4047-L4057`): in `initSymWrapITree`, bind `fun _ => .ret []` when
        `(As.find? (·.absId == absId)).any RegionAbs.isStatic` and
        `fun vals => .ret vals` otherwise (so every `A_static` closure uniformly
        returns `[]` of length `outSlotData.length = 0`, matching
        `synthesizeAbsPermITree`); replace raw `allRegions ⊆ fd.regions` with
        `fd.regionsStaticWF = Bool.true`; pass `(Ω₀.abs.map RegionAbs.absId)` to
        `initSymWrapITree` in flat `BorrowChecksSem` (`#L3605`, plus producers
        in `Elab/TranslateITree.lean`, `Elab/CompileLLBC.lean`,
        [`Generic/SubstTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTop.lean#L1296),
        and `Generic/SubstTopExpand*.lean`) so `ρ₀.getBack staticInId` is bound
        for flat `'static`-parameter functions (while keeping `absIds` on
        `finalContITree fd absIds` `#L3611`); and pass
        `((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId)` to
        `finalContNestedITree` / `finalContDagITree`.
-   [`Basic/SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L2178-L2331):
    use `fd.hasNonStaticMutSignature` across `InitSym.mkNested`,
    `InitSymDag.mk`, `FinalSym.mkNested`, and `FinalSymDag.mk` (`noPureShr`,
    `hlinksValid`, and `FinalSymDag.mk`'s `hnoMutRemEmpty` `#L2311-L2312` +
    `noPureShr` `#L2330`, matching
    [`Examples/Utils/BorrowCheckDag.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/BorrowCheckDag.lean#L378),
    `Generic/SubstTop.lean#L4137` `hnoMutRem`, and
    [`IrisWP/FnSoundDagFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSoundDagFinal.lean#L2738-L2817)).
-   [`IrisWP/StmtSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSound.lean#L2018),
    [`IrisWP/StmtSoundNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean#L402),
    [`IrisWP/Stage1bSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/Stage1bSound.lean#L155-L680),
    and
    [`IrisWP/FnSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSound.lean#L226):
    set `let hasMut := i.fd.hasNonStaticMutSignature` in `funSpecPost` /
    `funSpecPostNested`, align `FnSound.itree_wpWith_to_pl_wp` to
    `hasNonStaticMutSignature`, and thread `fd_s.regionsStaticWF = Bool.true`
    (`staticShapeOk` + `nonStaticRegions ⊆ fd_s.regions`) through
    `hasNestedMut_eq_false_of_flat_regions` (`#L155-L202`, ruling out
    `&'a mut (&'static U)`) and `stage1b_fn_body_sound_sym_{flat,nested,dag}`.
-   [`LinkedProg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProg.lean#L67-L73),
    [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L85-L1548),
    [`LinkedProgNestedLift.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNestedLift.lean#L85-L100),
    [`AdequacyNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/AdequacyNested.lean#L266-L383),
    [`UnsafeAutomation.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/UnsafeAutomation.lean#L4911-L6180),
    [`UnsafeAutomationProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/UnsafeAutomationProj.lean#L306-L1124),
    [`Elab/CompileLLBC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean#L151-L5266),
    [`Elab/TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L354-L4070),
    [`Elab/TranslateITreeDag.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITreeDag.lean#L353-L354),
    [`Examples/Utils/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/BorrowCheck.lean#L134-L265),
    [`Examples/Lib/MemSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MemSwap.lean#L195-L200),
    [`Examples/Lib/MemSwapBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MemSwapBorrow.lean#L314-L593),
    and
    [`Examples/Lib/MemSwapShrBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MemSwapShrBorrow.lean#L135-L510)
    (`+ BorrowCheckDag.lean`): require `fd.regionsStaticWF` in
    `funDeclNestedSigWF`, `funDeclDagSigWF`, `ExternFun.isFlatWF`
    (`LinkedProg.lean#L67-L73`, appending
    `(hbs : b ≠ staticRegion := by decide)` to
    `memSwapBorrowExternOf_{funDeclDagSigWF,wellFormedDag}_{refMut,ref,refInt}`),
    and all `synthesizeFunSem{,WithCert}{,Nested,Dag}ITree?` /
    `extractSynthCerts{,Nested,Dag}?` region-closure gates
    (`Elab/TranslateITree.lean#L2201, #L2347, #L3757, #L4055, #L4069`,
    `Elab/TranslateITreeDag.lean#L353`); append `mkStaticOutAbs` (and check
    `!fd.regions.contains staticRegion` + `staticShapeOk`, relaxing
    `fd.retTy.allRegions` to `fd.retTy.nonStaticRegions`) in
    `Elab/TranslateITree.lean`'s `finalFlatStateAuto?` (`#L2095-L2131`) and all
    three flat / Stage 1b / DAG branches of `stepCallITree?` &
    `symEvalStmtITree_call_of_stepCallITree?` (`#L354-L746`); filter
    `((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = absIds` in both
    `borrowChecksSemNested_to_borrowChecksSem_of_flat`
    (`LinkedProgNested.lean#L853-L888`) and its converse
    `BorrowChecksSem.to_borrowChecksSemNested`
    (`Elab/CompileLLBC.lean#L5221-L5266`); in `Elab/CompileLLBC.lean`, split
    `restrictToState_eq_of_lists` (`#L151-L160`) into non-static `absIds`
    (`ρ₁.getBack a = ρ₂.getBack a`) and `staticAbsIds`
    (`(ρ₁.getBack a).isSome = (ρ₂.getBack a).isSome`), filter out
    `RegionAbs.isStatic` from `absInfos` in `loopNeedsTypedBacks`
    (`#L4182-L4198`) and `mkLoopSchemaInfo` (`#L2858-L2885`) while tracking
    `staticAbsIds` / `staticAbsExpr` separately on `LoopSchemaInfo` so
    `LoopSchemaInfo.mkRawEnv` (`#L2886-L2894`) binds every `a ∈ staticAbsIds` to
    `fun _ => .ret []` even when non-static `s.absIds` is empty and
    `extractStateAndProof` (`#L2971-L3080`) proves
    `(ρ.getBack a).isSome = Bool.true` for `a ∈ staticAbsIds`; switch
    `expectedBackCountNested`, `PLCallPostITree{,Nested}Sig`,
    `linkedProg{,Nested}_itree_wpWith_to_pl_wp*`,
    `wrapFnToSem_nil_{unit,int,bool}_eq` / `wrapFnToSem_llbc_nil_unit_eq`,
    `extern_post_{mut,shr}_0{,'}`, `extern_post`,
    `toSymbolic*_hasMutSignature_false_of_all`, `hnoMut`, `#compile_llbc_prog`,
    `MemSwap{,Borrow,ShrBorrow}` `funSpecPost{,Nested}` reductions, and
    `noPureShr` synthesis to `hasNonStaticMutBorrows` /
    `hasNonStaticMutSignature` (updating any `Examples/{Lib,Unsafe}*.lean`
    callers of `extern_post_{mut,shr}_0`); and prove
    `hasNonStaticMutSignature_false_of_hasMutSignature_false` inside
    `extern_post_plain{,'}` / `extern_post_proj_single` so `SpawnSound.lean`
    (`#L1171-L1175`) and existing `extern_post_plain` callers stay `0`-byte
    modified.

--------------------------------------------------------------------------------

## 3. Minimal `'static` Borrow Lifecycle (`A_static`), Isolation, & `IrisWP` Soundness

### 3.1 `A_static` Representation & Signature Boundary Rules (`InitSym*`, `FinalSym*`, `InstSig*`, `WellTypedArg*`)

Every static region abstraction `A` (`A.isStatic = true`, i.e.,
`A.regions = [staticRegion]`) satisfies a strict flat invariant
`RegionAbs.staticWF`:

-   `A.projs = []`, `A.waitsOn = []`, `A.edgeOutTys = []`,
    `A.noPureShr = Bool.false`;
-   Every `v ∈ A.vals` is **either** `.loanMut ℓ U`
    (`U.hasBorrows = Bool.false && U.noRawPtrRegions = Bool.true`) **or**
    `.loanShr ℓ v_s` where
    `v_s.outerLoanShr?.isNone && v_s.isStaticShrPayload = Bool.true` (with
    `Val.isStaticShrPayload` a recursive borrow-free plain-or-`loanShr`
    predicate permitting `.lit`, `.rawPtr`, `.sym`, `.pair`, `.left`, `.right`,
    and non-stacked `.loanShr ℓ' w` where
    `w.outerLoanShr?.isNone && w.isStaticShrPayload`, accommodating shared
    sub-borrows like `&((*q).0)` on `q : &'static (Int, Bool)` while
    self-containedly ruling out top-level stacked `.loanShr` so
    `A.staticWF = Bool.true` entails
    `∀ v ∈ A.vals, v.noStackedLoanShr = Bool.true`). Keeping `Val.isShrDropVal`
    ([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L1262-L1268))
    unchanged (`Bool.false` on `.loanShr _ _`),
    `v_s.isStaticShrPayload = Bool.true` unconditionally entails
    `v_s.hasNoBorrows = Bool.true ∧ v_s.noStackedLoanShr = Bool.true`, and once
    inner shared sub-loans have ended (`v_s.hasNoLoans = Bool.true` /
    `v_s.allLoansShr = []`) entails
    `v_s.isPlainVal = Bool.true ∧ v_s.isShrDropVal = Bool.true` (discharging
    `StateRel.absEndSharedLoanDrop`'s `hdrop` side condition). `A_static`
    **never** holds `.borrowMut`, `.borrowShr`, `.borrowRes`, top-level plain
    values, or `.symB`.

Signature judgments in
[`Basic/SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean)
and
[`Basic/SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean)
wire `A_static` with zero overhead when no `'static` borrows occur:

1.  **`mkStaticOutAbs (id : AbsId) (vals : List Val) : List RegionAbs`**:
    non-optional `id : AbsId`, returning `[]` if `vals.isEmpty`, else
    `[{ absId := id, regions := [staticRegion], vals := vals, projs := [] }]`
    (eliminating any `none` drop branch while staying `[]` when `vals.isEmpty`).
    Computable synthesizers (`BorrowCheck{,Dag}.lean`, `EvalStmt{,Dag}.lean`,
    `Elab/TranslateITree{,Dag}.lean`: `initStateAuto*`, `finalFlatStateAuto?`,
    `final*StateAuto?`, `stepCallITree?`) allocate `staticInId`, `staticOutId`,
    and `staticCallId` densely from `(absIds ++ pipeIds).foldl max 0 + 1` /
    `Ω.nextAbsId` — **never** `staticRegion` (`0xFFFFFFFF`) — keeping
    `State.nextAbsId` small for unary Peano `withNat`.
2.  **`InitSym` (`mk`, `mkNested`) & `InitSymDag.mk`**: append
    `mkStaticOutAbs staticInId (A_out_params staticRegion).1` to `A_in`
    (`staticInId ∉ absIds ++ pipeIds`), and add `:= by decide` guards
    `!fd.regions.contains staticRegion` and
    `(fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true`.
    `(A_ext staticRegion)` is omitted because `'static` inputs never return via
    backward closures.
3.  **`FinalSym` (`mk`, `mkNested`) & `FinalSymDag.mk`**: append
    `mkStaticOutAbs staticOutId (A_out_ret staticRegion).1` to `A_sig`
    (`staticOutId ∉ absIds ++ pipeIds`, reusing any surviving
    `A_s.absId ∈ Ω'.abs`), and add `:= by decide` guards
    `!fd.regions.contains staticRegion` and
    `fd.retTy.staticShapeOk = Bool.true`.
4.  **`InstSig` (`mk`, `mkNested`) & `InstSigDag.mk`**: append
    `mkStaticOutAbs staticCallId (A_out staticRegion).1` to `As` (fresh
    `staticCallId ∉ absIds ++ pipeIds`, `Ω.FreshAbsId staticCallId`), and add
    `:= by decide` guards `!regions.contains staticRegion`,
    `paramTys.all Ty.staticShapeOk = Bool.true`, and
    `retTy.staticShapeOk = Bool.true` (establishing `A.staticWF = Bool.true` and
    `(A_out staticRegion).2 = [] ∧ P_out staticRegion = []` locally in
    standalone `StateWF` theorems, while `v_out.expandShrLoans As` binds
    `.sym σ U` for `&'static U` returns with `0` edits).
5.  **Preventing `'a ↦ 'static` Escalation in `WellTypedArg{,Dag}`**:
    -   `staticShared` (`allowAny = false` in `WellTypedArgDag`): types
        `.borrowShr ℓ τ` at `.ref staticRegion τ`
        (`!τ.hasBorrows && τ.noRawPtrRegions`) **only** when `∃ h_loan v_shr,
        h_loan.insideStaticAbs Ω = true ∧ Ω.lookup h_loan = some (.loanShr ℓ
        v_shr) ∧ v_shr.isPlainVal = true ∧ v_shr.sizeof = τ.sizeof ∧ v_shr.ty =
        τ` (matching `WellTypedArg.shared` and `freezeStatic`: an inner
        sub-borrow `sub = &((*q).0)` satisfies `v₀.isPlainVal = true` at its
        inner `h_loan` directly, while passing outer `q` succeeds once dead
        inner sub-loans on `q` end via `Reorg.endSharedLoan`).
    -   `staticMut` (`allowAny = false` in `WellTypedArgDag`): types
        `.borrowMut ℓ v₀` at `.refMut staticRegion τ`
        (`!τ.hasBorrows && τ.noRawPtrRegions`, `v₀.isPlainVal = true`,
        `v₀.sizeof = τ.sizeof`, `v₀.ty = τ`) **only** when
        `∃ A ∈ Ω.abs, A.isStatic = true ∧ .loanMut ℓ τ ∈ A.vals` (`InstSig` runs
        on `Ω_n` where `Ω_n.abs = Ω₀.abs`, rejecting stack/finite loans).
    -   Call-argument `'static ↦ 'a` coercion (`'static : 'a`) works unchanged
        via existing `WellTypedArg.shared` (`v_shr.isPlainVal = true` once dead
        inner sub-loans on `q` have ended via `Reorg.endSharedLoan`) and
        `WellTypedArg.mut` for any `ρ ∈ fd.regions`.

### 3.2 Minimal `'static` Reorganization & Refinement Rules

Because `Reorg.endSharedReservedBorrow`
([`Basic/SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2329-L2336)),
`StateRelITree.absEndSharedLoanDrop`
([`Basic/RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L2070-L2079)),
and `StateRelITree.clearAbs` (`#L1991-L1996`) **already** drop `'static`-backed
shared borrows in `Reorg`, drop unreferenced `.loanShr ℓ v_plain` from
`A_static`, and remove empty abstractions in `StateRel`, only **six tiny rules**
are needed across `Reorg{CoreI,ITreeM}` and `StateRel{CoreI,ITree}`:

1.  **`dropStaticMut`** (in `Reorg` & `StateRel`, `k ↦ k`): given
    `Ω.lookup h_bor = some (.borrowMut ℓ v_plain)` with `!h_bor.insideAbs`,
    `!h_bor.insideBorrowedValue`, `v_plain.isPlainVal = true`, and
    `∃ A ∈ Ω.abs, A.isStatic = true ∧ .loanMut ℓ τ ∈ A.vals`
    (`!τ.hasBorrows && τ.noRawPtrRegions`), updates `h_bor` to
    `.bot (.refMut 0 v_plain.ty)`.
2.  **`dropStaticLoanMut`** (in `Reorg` & `StateRel`, `k ↦ k`): given
    `Ω.findAbs? A.absId = some A`, `A.isStatic = true`,
    `A.vals = pre ++ [.loanMut ℓ τ] ++ suf`, `¬ Ω.containsBorrowMut ℓ`,
    `(Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ`, and
    `Ω.UniqueAbsAt A.absId`, updates `A.vals` to `pre ++ suf` (`FreshLoan` rules
    out `.pendingProjBorrows ℓ _ _` for `PendingProjWF` and `L_ext ℓ = none` for
    `OwnStateNested`).
3.  **`freezeStatic`** (in `Reorg`, `k ↦ k`): given
    `Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain))`
    (`!h_bor.insideAbs`, `!h_bor.insideBorrowedValue`,
    `v_plain.hasPlainTy τ = Bool.true` — equivalent to
    `v_plain.isPlainVal = true ∧ v_plain.ty = τ`, `v_plain.sizeof = τ.sizeof`),
    `Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁`,
    `¬ Ω₁.containsBorrowMut ℓ_leak`, `Ω₁.findAbs? A.absId = some A`,
    `A.isStatic = true`, `A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf`
    (`!τ.hasBorrows && τ.noRawPtrRegions`, `Ω₁.UniqueAbsAt A.absId`),
    `(Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak`, and
    `¬ Ω₁.containsBorrowRes ℓ_s`, transitions to
    `Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)`.
4.  **`dropStaticShr`** (in `StateRel`, `k ↦ k`, mirroring
    `Reorg.endSharedReservedBorrow`): given
    `Ω_l.lookup h = some (.borrowShr ℓ_s τ)` (`!h.insideAbs`,
    `!h.insideBorrowedValue`) and
    `∃ A ∈ Ω_l.abs, A.isStatic = true ∧ A.containsLoanShr ℓ_s = true`, updates
    `h` to `.bot (.ref 0 τ)`.
5.  **`clearStaticAbs`** (in `Reorg`, `k ↦ k`, mirroring
    `StateRelITree.clearAbs`): given `Ω.findAbs? A.absId = some A`,
    `A.isStatic = true`, `A.vals = []`, `A.projs = []`, `A.waitsOn = []`, and
    `∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn`, removes `A.absId` via
    `Ω.removeAbs A.absId`.
6.  **`introEmptyAbs`** (in `StateRel`,
    `k_r ↦ fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))`): given
    `Ω_l.FreshAbsId absId` and `(hstaticReg : !regions.contains staticRegion ||
    regions == [staticRegion] := by decide)`, pushes
    `{ absId := absId, regions := regions, vals := [] }` directly (replacing the
    `ToAbsITree.plain` `.lit .unit` detour in `StateRelITree.le_intro_empty_abs`
    at
    [`Elab/StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean#L330-L354)
    while preventing `[staticRegion, staticRegion]` `eraseDups` escalation).

### 3.3 `A.isStatic` Isolation Guards & Computable Checker / Join Integration

Add 1-line `:= by decide` isolation guards (establishing global invariant `∀ A ∈
Ω.abs, A.regions.contains staticRegion = true → A.isStatic = true ∧ A.staticWF =
true` in `StateWF/StaticWF.lean`):

-   **`ToAbs` / `ToAbsITree`**: require `!regions.contains staticRegion` on
    `plain`, `sharedBorrow`, `sharedLoan`, `mutLoan`, `mutBorrow`, and `symB`,
    plus `!τ.containsRegion staticRegion` on `ToAbs.symB`.
-   **`MergeAbs`**: add `(hstatic : (!A₀.regions.contains staticRegion &&
    !A₁.regions.contains staticRegion) || (A₀.isStatic && A₁.isStatic) := by
    decide)` on `MergeAbs.union` (`mutCancel`, `sharedCancel`, `projCancel`
    inherit it via `hmerge`), so `MergeAbs A₀ A₁ A` unconditionally entails
    `A.isStatic = A₀.isStatic ∧ A.isStatic = A₁.isStatic` (preventing
    `[staticRegion, staticRegion]` `eraseDups` escalation in
    `stateRel_mergeAbs*_nested_sound` without relying on `StaticWF`) while two
    `A_static` entries merge cleanly into `regions = [staticRegion]`.
-   **`Reorg` & `StateRel`**: require `!h_loan.insideStaticAbs Ω` on
    `Reorg.endMutBorrow`;
    `(h.insideStaticAbs Ω = true → h.insideSharedValue = true)` (`:= by decide`)
    on `Reorg.endSharedLoan` and `StateRel.absEndSharedLoan` (blocking top-level
    static `.loanShr` ending while letting inner `&((*q).0)` sub-loans end back
    to plain payloads before `absEndSharedLoanDrop`);
    `(h.insideAbs = false ∨ h.insideSharedValue = true)` (`:= by decide`) on
    `StateRelCoreI.freshSharedLoan` (`RefinementITree.lean#L1585-L1592`,
    blocking new top-level `.loanShr` creation in abstractions while preserving
    `PartialStateWF.sharedLoanStep` at `IrisWP/StmtSound.lean#L1394` and
    `StateRelITree.toCoreI`); `!A.isStatic` on `Reorg.endAbstraction{,Nested}`
    and `StateRel.absTaintNoPureShr` (`RefinementITree.lean#L1565, #L1985`);
    `!regions.contains staticRegion` on `StateRel.reborrowShared{Loan,Borrow}`
    and `StateRel.toSymbolicWithBorrows` / `joinNestedMutBor`; and
    `!τ.containsRegion staticRegion` on `StateRel.toSymbolicWithBorrows` /
    `joinNestedMutBor`.
-   **Computable checker & `if/else` join
    ([`Examples/Utils/ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean#L1779-L3796),
    [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean#L142-L1079),
    [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L2625-L3558),
    [`Elab/StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean))**:
    -   Filter out `staticRegion` in `Ty.nextRegionBound` (`τ.nonStaticRegions`)
        and `State.nextRegionBound` (`A.regions.filter (· != staticRegion)`,
        `#L1779-L1788`), and guard `EvalStmt.lean`'s loop-widening `forceState`
        (`forceTy` `#L3451-L3452`, `forceAbsProj` `#L3476-L3479`,
        `forceRegionAbs` `#L3483`) via `forceRegionVar r k := if r ==
        staticRegion then k staticRegion else withNat r k` so unary Peano
        `withNat` never recurses over `0xFFFFFFFF`.
    -   In `EvalStmt.lean` (`+ EvalStmtDag.lean`): (i) in
        `clearVarsToTargetBotSteps` (`#L3272-L3291`, shared by loop widening,
        joins, and exit certification), **first** emit `.moveVarToAnon x τ u`
        (setting `x ↦ .bot τ` with exact target type `τ`) and **then** drop
        `'static`-backed `.borrowMut` / `.borrowShr` leaves on
        `.id (.unnamed u)` via `.dropStaticMut` / `.dropStaticShr`, emitting
        `.anonToAbs u []` **only** if non-`'static` borrows/loans remain (else
        letting `#L3288`'s `.eraseAllAnons` erase `u` once
        `hasNoLoansOrBorrows`); (ii) exclude `!A.isStatic` alongside
        `!fixedAbs.contains A.absId` when selecting finite abstractions in
        `pickReorgForStmt?` (`.ret` `#L3018`), `stepToClearAbsProjsOrLoan?`
        (`#L2625, #L2636`), `stepToEndLoan?` (`#L2689, #L2705, #L2711`),
        `pickLoopInvariant` (`#L3075`:
        `Ω.abs.find? (fun A => !fixedAbs.contains A.absId && !A.isStatic)`), and
        `pickPostReorgStep?` (`#L3261`); in `stepToEndLoan?` (`#L2666-L2694`),
        bind `| some h_loan =>` at `#L2667`, emit `.dropStaticMut h_bor` at
        `#L2682` (inside `| some h_bor =>`) when
        `h_loan.insideStaticAbs Ω && v.isPlainVal`, exclude `A.isStatic` at
        `#L2689`, and emit `.dropStaticLoanMut` in the `#L2694` `| none =>`
        fallback once neither `Ω.env` nor any finite abstraction holds
        `.borrowMut ℓ`; guard `.ret` candidates with
        `(runReorgStep? Ω step).isSome`, and add a post-finite `.ret` fallback
        ending unreferenced inner `.loanShr ℓ' w` sub-loans inside `A_static`
        bottom-up (`Reorg.endSharedLoan` with `h.insideSharedValue = true`)
        before dropping remaining non-returned `'static` borrows/loans and empty
        `A_static` entries (`clearStaticAbs`); (iii) before retrying `.call` or
        firing `freezeStatic`, `pickReorgForStmt?` ends any dead inner shared
        sub-borrows/sub-loans (`Reorg.endSharedReservedBorrow` +
        `Reorg.endSharedLoan` with `h.insideSharedValue = true`) on `p`/`q` so
        the outer `.loanShr` payload satisfies `isPlainVal = true`, and triggers
        `freezeStatic` demand-driven (zero lookahead) — threading
        `(prog : Prog := [])` through `pickReorgForStmt?` (`#L2952`) and
        `reorgAutoITree?` (`Elab/StateRelITree.lean#L4085`) and forwarding
        `prog` from `evalStmtWithPolicyITree?`
        (`Elab/TranslateITree.lean#L1725`), `evalStmtWithCertITree?`, and
        `evalStmtTraceCerts?` (`#L3909`) through `tryReorgStmtITree?` (`#L1670`)
        and `reorgRetryITree?` (`#L1697`) so `| .call dest fnName args =>`
        resolves `(prog.findFun? fnName).map (·.params.map Prod.snd)`: in
        `pickReorgForStmt?` at `.call` (`#L2984`, reached only on
        `reorgRetryITree?` after `stepCallITree?` fails, recursively traversing
        `.pair`/`.sum` structure across `(argOperand, paramTy)` — resolving
        `Operand.{pair,left,right}` as well as `move`/`copy` places in `Ω` — to
        locate any leaf `(.borrowShr ℓ_s _, .ref staticRegion _)` whose shared
        loan `ℓ_s` still resides in
        `h_bor : .borrowMut ℓ_leak (.loanShr ℓ_s v_plain)` backed by
        `.loanMut ℓ_leak τ ∈ A_static.vals`, so finite `&'0 U` calls succeed on
        pass 1 without freezing `p` while `.pair`-nested `'static` arguments in
        `spawn_detached` and `pair_swap` freeze automatically), at `.ret`
        (`#L2994`) when `ℓ_s ∈ retLoans`, and in `pickPostReorgStep?` (`#L3223`)
        / post-finite `.ret` cleanup when `h_bor` is rooted in `botVars` or
        `.unnamed _`.
    -   Add `| botCongr (h : Hole) (τ : Ty)` to `StateRelStep`
        (`ReorgAndStateRel.lean#L1889-L1941`), `runStateRelStep?`, and
        `stateRelITree_of_noopStep` (`Elab/StateRelITree.lean#L2357-L2366`). In
        `solveStateRelSteps` & `simplifyAbsSteps` (sharing the same
        `'static`-leaf drop helper as `EvalStmt.clearVarsToTargetBotSteps`
        above): (i) in Stage 1 (`#L3740-L3747`), drop `'static`-backed leaves on
        `borrowAnons` directly, and on `(x, τ) ∈ borrowBotVars` **first** run
        `.moveVarToAnon x τ u` (preserving exact `x ↦ .bot τ` for
        `State.stateBeq`) and **then** drop `'static`-backed `.borrowMut` /
        `.borrowShr` leaves inside `.id (.unnamed u)` before `.anonToAbs u []`
        (skipping `.anonToAbs u []` when `hasNoLoansOrBorrows` so Stage 2's
        `.eraseAllAnons` erases `u`); (ii) add a `v, .bot τ_t` sub-hole arm to
        `alignValAtHoleSteps` (`#L3019-L3233`, when
        `v != .bot τ_t && !base.insideBorrowedValue && !base.insideAbs`) that
        drops `'static`-backed `.borrowMut` / `.borrowShr` leaves under `base`
        via `dropStatic{Mut,Shr}` and dispatches on the resulting `v'` at
        `base`: no step if `v' == .bot τ_t`, `.botCongr base τ_t` if `v'.isBot`
        (atomic `.bot τ₁`), or `.moveHoleToAnon base τ_t u` + (`.eraseAnon u` if
        `v'.hasNoLoansOrBorrows` else `.anonToAbs u []`) if `!v'.isBot`
        (covering composite `.pair (.bot _) (.bot _)` `.bot`-trees and mixed
        pairs), so Stage 4 clears partially moved pair sub-holes and Stage 5
        frees their static loans; (iii) add a `some (.loanMut ℓ _)` arm to
        `pickDeconstructAbsStep?` (`#L3244-L3273`) emitting
        `.dropStaticLoanMut A.absId idx` when
        `A.isStatic && !Ω.hasBorrowMut ℓ && !Ω_target.hasLoanMut ℓ`, and relax
        the `hasTopBorrowShrRes` guard in `freeUnusedAbsLoan` (`#L3008`),
        `pickDeconstructAbsStep?` (`#L3258`), and `pickNestedEndShrLoanStep?`
        (`#L3288`) to `(v.hasTopBorrowShrRes || A.isStatic)` so
        `pickNestedEndShrLoanStep?` ends unreferenced inner `.loanShr ℓ' w`
        sub-loans inside `A_static` bottom-up via `StateRel.absEndSharedLoan`
        (`h.insideSharedValue = true`, restoring `isShrDropVal = true` on the
        outer payload) before `pickDeconstructAbsStep?` fires
        `StateRel.absEndSharedLoanDrop` on the top-level `.loanShr ℓ`; (iv) pass
        `B.regions` instead of `[]` to `.pushEmptyAbs` in Stage 6
        (`#L3778, #L3790`).
    -   In `JoinCollapse.lean`: guard `joinValSymB?` (`#L142`) with
        `!τ.containsRegion staticRegion`; guard `mergeMarkedAbs` (`#L686`) with
        `(!A₀.regions.contains staticRegion && !A₁.regions.contains
        staticRegion) || (A₀.isStatic && A₁.isStatic)`; preserve
        `(Ω.findAbs? oldId)`'s `A.regions` (instead of `[]`) in `renameAbsId?`
        (`#L930-L941`); teach `normalizeAnonsToAbsList?` (`#L966, #L975`) to
        drop `'static`-backed leaves before `.anonToAbs u []`; at the entry of
        `joinAndCollapse?` (`#L1051-L1079`) — **before `prepareStatesForJoin?`
        (`#L1054`)** — (1) drop `'static`-backed leaves on dead `.unnamed`
        slots, one-sided `.bot`-paired variables (via `.moveVarToAnon x τ u` +
        `dropStatic{Mut,Shr}`), **and** matching sub-holes `h`
        (`!h.insideBorrowedValue && !h.insideAbs`, e.g. partially moved pair
        fields `x.0`) where one branch has `.bot τ` and the other holds
        `'static`-backed leaves (via `dropStatic{Mut,Shr}`, followed on
        post-drop `v'` by `.botCongr h τ` if `v'.isBot` or
        `.moveHoleToAnon h τ u` + `.eraseAnon u` / `.anonToAbs u []` if
        `!v'.isBot`), **immediately followed** by `dropStaticLoanMut`, bottom-up
        `StateRel.absEndSharedLoan` (`h.insideSharedValue = true`) on
        unreferenced inner sub-loans inside `A_static`, `absEndSharedLoanDrop`
        on unreferenced top-level static `.loanShr`s, `clearAbs`, and per-branch
        `MergeAbs.union` + shared `A_static.absId` alignment across both
        branches, then (2) scan matching environment holes `h` holding `'static`
        `.borrowMut ℓ_l w_l` vs `.borrowMut ℓ_r w_r` — and `'static`
        `.borrowShr ℓ_l τ` vs `.borrowShr ℓ_r τ` whose set of holder holes in
        `Ω_l` equals that in `Ω_r` — unify `ℓ_l, ℓ_r ↦ ℓ_fresh` via `substLoan`
        when `ℓ_l ≠ ℓ_r`, `absPerm` `A_static.vals` into canonical loan-ID
        order, and coarsen any differing plain payloads (`w_l ≠ w_r`, both on
        `.borrowMut` holes `h` and at `.step (.abs A_static.absId idx) .loanShr`
        for all aligned `.loanShr ℓ` pairs in `A_static`, including when
        `ℓ_l == ℓ_r`) via `toSymbolic` so `joinStateAuto?` (`#L498-L506`) sees
        `A_l == A_r` and `joinValAuto?` (`#L356`) / `joinValLeaf?` (`#L201-L214`
        `sameInsideAbs`) keep aligned `'static` borrows unmarked.

### 3.4 `OwnStateNested` Semantic Model for `A_static` ([`IrisWP/OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean#L1016-L1104))

Keep `TriplesAddrAgree L S (NestedShrTriple A.vals)` (`#L1023`) outside the
split and branch the remainder of `OwnAbsEntryNested` on `if A.isStatic`:

```lean
iprop(TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
  if A.isStatic then
    ∃ (v_back : BackClosure Eff),
      ⌜ρ.getBack A.absId = some v_back ∧
       (∀ ℓ, q_req ℓ = none) ∧ (∀ ℓ, f_out ℓ = none) ∧
       A.staticWF = Bool.true ∧
       extraOuts = [] ∧ extraIn = [] ∧ extraShrOuts = [] ∧ extraShrIn = []⌝
  else
    -- existing OwnAbsEntryNested body unchanged
)
```

(Add `A_new.regions = A.regions` to `OwnAbsEntryNested.transform_waitsOn` at
`OwnStateNested.lean#L1768-L1820`; add `A'.regions = A.regions` and
`(A.isStatic = Bool.true → A'.staticWF = Bool.true ∧ ∀ ℓ, q_req' ℓ = none)` to
`OwnAbsEntryNested.{congr_abs, move_req_to_rawHeld, deposit_req_to_rawHeld,
precompose_req_ag, precompose_req, carve_subloan_from_pool}` — plus
`extract_dom`, `of_shareSymRel`, and `of_unshareSymRel` — in
[`IrisWP/ReorgSoundNestedLift.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundNestedLift.lean#L127-L760);
pass `(∀ ℓ₀ w₀, v ≠ .loanShr ℓ₀ w₀)` and `z_r'.noStackedLoanShr = Bool.true`
(already established at `#L3432-L3435`) into `OwnIntermNested.mint_loanShr_abs`
in
[`IrisWP/EvalAssignNestedLift2.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/EvalAssignNestedLift2.lean#L2687-L3529);
thread `(h.insideStaticAbs Ω = true → h.insideSharedValue = true)` into
[`IrisWP/ReorgCompleteNestedBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgCompleteNestedBase.lean#L336-L340),
[`IrisWP/ReorgSoundNestedEndShrLift.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundNestedEndShrLift.lean#L1207-L1615),
and `StateRelSoundNestedLift2.lean#L2595`; thread `!A.isStatic` into
`stateRel_absTaintNoPureShr_nested_{frame_,}sound` in
[`IrisWP/StateRelCompleteNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelCompleteNested.lean#L2094-L2365)
and `StateRelSoundNestedLift6.lean`; thread the new `:= by decide` hypotheses
through `ReorgITreeM.IsNonNested` in
[`IrisWP/ReorgSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSound.lean#L39-L130);
and update `OwnAbsEntryNested` destructuring across
[`IrisWP/ReorgSoundNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundNested.lean#L480)
(relaxing `OwnStateNestedOpen.congr_env` to
`(ρ'.getBack B.absId).isSome = (ρ.getBack B.absId).isSome` when
`B.isStatic = Bool.true` for
[`IrisWP/StmtSoundNestedDriver.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNestedDriver.lean#L2891-L2908)),
`ReorgSoundNestedMain.lean`,
[`IrisWP/ReborrowNestedLift.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReborrowNestedLift.lean#L1591-L1972),
`ReborrowLoanNestedLift.lean`, `StateRelSoundNestedLift{,2..6}.lean`,
`StateRelSoundJoinNested.lean`, `StateRelSoundMergeParentChild.lean`,
`StateRelSoundJoinMutBor.lean`, and `StateRelSoundSplitProj.lean`.)

Why this makes every soundness proof 5–25 lines with **zero** changes to
`OwnStateNested`'s top-level resource layout:

-   `∃ v_back, ρ.getBack A.absId = some v_back` preserves
    `EnvStateITree.abs_bound` across `initSymWrapITree`, `bindDefaultCallBacks`,
    `synthesizeMergeAbsITree`, and `synthesizeAbsPermITree`, while `v_back` is
    **never invoked** (`endAbstraction` and `finalCont*ITree` exclude
    `A.isStatic`).
-   For `.loanMut ℓ U ∈ A_static.vals`, `(L ℓ ↦mut[γt] v_llbc)` lives in the
    holder's `OwnIdEntry` (affine in `IProp GF`, so `dropStaticMut` simply drops
    it, and `dropStaticLoanMut` removes `.loanMut ℓ U` from `A.vals` purely).
-   For `.loanShr ℓ_s v_s ∈ A_static.vals`, `EvalRval.sharedBorrow` (before
    `freezeStatic`) or `InitSym` / `InstSig` establishes
    `optFracIsPos (f_pool ℓ_s)` in `shrTokBag γt L S f_pool ls_pool` and
    `S ℓ_s = some (u_pl, hv_s)`. `freezeStatic` drops the affine
    `(L ℓ_leak ↦mut[γt] (.loanShr (L ℓ_s) u_pl))` from `OwnIdEntry`;
    `dropStaticShr` drops `fracsEnv` (`qTargets ℓ_s = none`); and once inner
    sub-loans end bottom-up (`v_s.isShrDropVal = true`),
    `stateRel_absEndSharedLoanDrop_nested_sound`
    ([`StateRelSoundNestedLift2.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelSoundNestedLift2.lean#L3048))
    handles `absEndSharedLoanDrop`.
-   Boundary accounting in `IrisWP/FnCallSoundStatic.lean`:
    1.  *Callee entry* (`FnSoundBase.lean`,
        [`IrisWP/FnSoundDagTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSoundDagTop.lean#L148-L340),
        `FnSound{Nested,Dag}*.lean`): generalize `InitParamsBundle*` `muts`
        region-membership / `ℓ_pl`-nodup lemmas (`FnSoundDagTop.lean#L148-L340`,
        `FnSoundDagFinal.lean#L2998-L3041`, and Stage 1a/1b counterparts) from
        `fd_sym.regions` to `staticRegion :: fd_sym.regions`, and filter `muts`
        and `paramShrs.flatten` to `ρ != staticRegion` when building `L_ext`,
        `qTargets`, and `S_ext` (keeping all `shrs` in `shrPoolFracFold` /
        `ls_pool` so `optFracIsPos (f_pool e.ℓ_out)` holds).
    2.  *Callee exit* (`FnSound{Nested,Dag}*.lean`): replace `hmap_ids_eq`
        (`FnSoundDagFinal.lean#L2687-L2763`, `FnSoundNestedTop.lean`) with
        `((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = ((A_sig.filter
        (!·.isStatic)).map RegionAbs.absId)` for `lookupBacksITree` /
        `backs_adapt`, generalize `hregs_r'` / `muts_ret_nodup_of_ownVal_dag`
        (`#L2684, #L2723`) to `staticRegion :: fd_sym.regions`, and extract
        `funSpecPostNested`'s `rawShrTokBag` tokens for `e.ρ = staticRegion`
        return leaves directly from `f_pool e.ℓ_ret` via
        `shrLoanTokFrac_extract_uniform`.
    3.  *Caller pre/post-call*
        ([`IrisWP/StmtSoundNestedCallFront.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNestedCallFront.lean#L91-L1288),
        [`IrisWP/StmtSoundNestedCallExec.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNestedCallExec.lean),
        [`IrisWP/StmtSoundDagPre.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagPre.lean),
        `StmtSound{NestedCall,Dag}Final.lean`): generalize
        `ownIntermNested_focus_pool_nl` via a companion lemma in
        `IrisWP/FnCallSoundStatic.lean` allowing `callArgs*_extract` /
        `call_dag_pre_extract` to affinely drop `OwnIntermNested`'s `f_held`
        fractions on `x.1 = staticRegion` loans `ℓ` backed by `A ∈ Ω_n.abs` with
        `A.isStatic = true ∧ A.containsLoanShr ℓ = true` (`.loanShr ℓ` absent
        from `Ω_n.env` by `UniqueLoanShr` even when copied `.borrowShr ℓ U`
        values remain in `Ω_n.env`, `fracsAbsReq _ ℓ = none`,
        `qTargets ℓ = none`, `optFracIsPos (f_pool'' ℓ)` unchanged, keeping
        `f_held_new` scoped to `x.1 ∈ fd.regions`); in `FlatCallPostHook`,
        `NestedCallPostHook`, `h_ext`, and `DagCallPostHook`, index `effBackHVs`
        against `As.filter (!·.isStatic)` with
        `∀ A ∈ As, A.isStatic = true → (ρ_backs.getBack A.absId).isSome = true`,
        relax `allShrs.Perm ...`
        (`StmtSoundNestedCallFront.lean#L102, #L266, #L1248`,
        `StmtSoundDagPre.lean#L1463`) to `(allShrs.filter (·.1 !=
        staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++
        symShrs)`, restrict `∀ r` in `h_inShr_dom` and `h_ext_{pm,ps}_out`
        (`StmtSoundNestedCallFront.lean#L112-L143, #L276-L280, #L1281-L1285`,
        `StmtSoundDagPre.lean#L1471-L1474`) to `∀ r ∈ fd.regions` (updating
        `flatCall_r_not_mem_regions_mut` `#L1640, #L1700` to
        `nonStaticRegions`), and relax `hregs_r` to `nonStaticRegions`; and in
        post-call `StmtSoundNestedCallFinal.lean` (`#L1414-L1424, #L1610`),
        [`IrisWP/StmtSoundDagPost.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagPost.lean#L635-L662)
        (`callDagCtxExt`), and `StmtSoundDagFinal.lean` (`#L4484-L4520`),
        explicitly map `staticCallId ↦ FracMap.empty` in `fracsReq'` and
        `fracsOut'` (preserving
        `foldAbsFrac As fracsOut' = shrFoldNested inShrs`), clear
        `consumers staticCallId := []` and `edgeChildTys staticCallId cid := []`
        in `ctx'` / `callDagCtxExt` (preventing stale transpose entries when
        `staticCallId` reuses an ended `AbsId`), cover the full `As` (including
        `mkStaticOutAbs staticCallId (A_out staticRegion).1`) in
        `findSharedLoan?` / `hAs_ls_iff`, and split callee-returned
        `ρ = staticRegion` `rawShrTok` leaves into `q.half` for destination
        `fracsEnv` and `q.half` added to `f_pool` / `ls_pool`.

--------------------------------------------------------------------------------

## 4. Polymorphic `T: 'static`, `Box::leak`, & Detached `std::thread::spawn`

### 4.1 `TyParamDecl.isStatic` & `Generic/SubstStatic.lean` (`< 500` Lines)

1.  **`TyParamDecl.isStatic : Bool := false`** in
    [`Generic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean#L36-L45)
    (distinct from `noBorrows : Bool := false`):
    -   Update `instRegions` (`#L1061-L1065`) and `instOutlives`
        (`#L1217-L1222`) to collect `(toSymbolicTy (θ tp.id)).nonStaticRegions`
        instead of `.allRegions`. Any `'static` region in `θ tp.id` adds `0`
        declared regions to the monomorphized `FunSig`/`SafeFunDecl` and emits
        `0` outlives edges (vacuously discharging `'static : 'a`).
    -   Keep `ValidTySubst` / `validTySubstBool` (`#L1258-L1295`),
        `ValidTySubstMulti` / `validTySubstMultiBool`
        ([`Generic/SubstCoreFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstCoreFanout.lean#L30-L75)),
        and `ValidTySubstNested2` / `validTySubstNested2Bool`
        ([`Generic/SubstNestedTvarCore.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstNestedTvarCore.lean))
        scoped to `staticRegion`-free types by **adding** both
        `τs.containsRegion staticRegion = false` and
        `(tp.isStatic = true → τs.nonStaticRegions = [])`
        (`!tp.isStatic || τs.nonStaticRegions.isEmpty`, preventing finite `'a`
        instantiation of `tp.isStatic = true` while preserving
        `.nonStaticRegions = .allRegions`, `τs.allRegions.length ≤ 1`, and
        cross-param `allRegions` disjointness across all existing
        `Generic/Subst*.lean` proofs and `leak_and_swap` at `Int`/`Cell<Int>`),
        and define a dedicated `ValidStaticTySubst` / `validStaticTySubstBool`
        for `tp.isStatic = true` (`τs.staticShapeOk = true ∧
        τs.noRawPtrRegions = true ∧ τs.nonStaticRegions = []`, plus trait
        bounds) consumed by `Generic/SubstStatic.lean`
        (`pair_swap<&'static Int, &'static mut Int>` passes `by decide`).
    -   In
        [`Generic/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean#L2063-L2560),
        [`Generic/SubstInitFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinal.lean#L63-L69),
        [`Generic/SubstInitFinalDag.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinalDag.lean#L41-L46),
        [`Generic/SubstGInstSigMain.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstGInstSigMain.lean#L1986-L2260),
        [`Generic/SubstStmtHelpers.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstStmtHelpers.lean#L2246-L2296),
        [`Generic/TaintFloor.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/TaintFloor.lean#L22-L36),
        [`Generic/SubstTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTop.lean#L638-L4309),
        [`Generic/SubstTopNestedCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopNestedCall.lean#L61-L278),
        [`Generic/SubstTopExpandCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandCall.lean#L143-L2935)
        (`+ SubstTopExpand*`),
        [`Generic/SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean#L4850-L5018)
        (`+ Subst*Fanout*`, `SubstTopFanoutCall`), and
        [`Generic/SubstNestedTvarTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstNestedTvarTop.lean#L1477-L1609)
        (`+ SubstNestedTvar*`): mirror W1's static-isolation guards in
        `ToAbsGen`, `MergeAbsGen` (with `(!A₀.regions.contains staticRegion &&
        !A₁.regions.contains staticRegion) || (A₀.isStatic && A₁.isStatic)` on
        `MergeAbsGen.union`), `ReorgGen`, and `StateRelGen` (including
        `introEmptyAbs`, `absTaintNoPureShr`, and `freshSharedLoan`'s
        `h.insideAbs = false ∨ h.insideSharedValue = true`, `+ SubstInstSig`,
        `SubstReorg*`, `SubstStateRel*`); define `GTy.mayContainStatic tps`
        (`Bool.false` on `.bool | .int | .unit | .rawPtr _`, and `Bool.true` on
        `ρ == staticRegion`, unbound `.tvar α`, and `.tvar α` with
        `tp.isStatic && !tp.noBorrows`) and `GTy.staticShapeOkGen tps`
        (mirroring `Ty.staticShapeOk` from §2.1: `Bool.true` on
        `.bool | .int | .unit | .rawPtr _`, requiring
        `!τ.hasBorrowsOf tps && τ.noRawPtrRegionsGen tps` under
        `.ref staticRegion τ` / `.refMut staticRegion τ`,
        `!τ.mayContainStatic tps` inside `.sum`, `.unsafeCell`, `.adt`, and
        non-`'static` `.ref`/`.refMut`, and `(tps.find? (·.id == α)).isSome` on
        `.tvar α`); in `ValidTyInstGen` (`BorrowCheck.lean#L2492-L2503`), forbid
        `regMap` from mapping non-`'static` explicit regions in `tyInst tp.id`
        to `staticRegion` (`∀ r ∈ (tyInst tp.id).allExplicitRegions, r ≠
        staticRegion → regMap r ≠ staticRegion`), require
        `τ.staticShapeOkGen tps = true`, enforce
        `(tp.isStatic = false → (tyInst tp.id).mayContainStatic tps = false)`
        and `tp.isStatic = true → (∀ r ∈ (tyInst tp.id).allExplicitRegions, r =
        staticRegion) ∧ tvarIn (tps.filter fun d => d.isStatic || d.noBorrows)
        (tyInst tp.id) = true` directly on `tyInst tp.id` before
        `mapRegionsGTy regMap` (blocking both `regMap := fun _ => staticRegion`
        escalation and `'static`-bearing instantiations of non-`isStatic` type
        parameters while accepting borrow-capable `T: 'static` `.tvar β`
        arguments with `r_β ≠ staticRegion`), and filter out `staticRegion`
        (`(τ.allRegionsGen tps).filter (· != staticRegion)`) in the `≤ 1`
        region-count bound (`#L2496`), `ρ ∉ sigRegs` (`#L2501`), and
        cross-parameter region-disjointness (`#L2502`); require
        `!sig.regions.contains staticRegion ∧ !(sig.regions.map regMap).contains
        staticRegion ∧ paramTys.all (GTy.staticShapeOkGen tps) = true ∧
        retTy.staticShapeOkGen tps = true` in `GInstSig.mk` (`#L2413-L2441`,
        discharging concrete `InstSig`'s `staticShapeOk` guards directly) and
        `!(implicitRegsGen tps).contains staticRegion` in `InitSymGen` and all
        `FunDecl*SubstWF*` predicates; keep `ρ ∈ regions` (excluding
        `staticRegion`) on `WellTypedArgGen.{shared,mutPlain,mutNested,symProj}`
        and add dedicated `WellTypedArgGen.staticShared` &
        `WellTypedArgGen.staticMut` (`allowAny = false`, `!τ.hasBorrowsOf tps`,
        `τ.noRawPtrRegionsGen tps`, requiring `h_loan` rooted in `A ∈ Ω.abs`
        with `A.regions = [staticRegion] ∧ A.isImplicit = false` resolving to
        `.loanShr ℓ v_shr` (`v_shr.isPlain tps = true`) or top-level
        `.loanMut ℓ τ ∈ A.vals`, updating `taintWellTypedArgGen` `#L2981-L2994`
        and `SubstGInstSig*`); make `mapRegionsGTy` fix `staticRegion`; skip
        `A.isStatic` in `taintAbsNoPureShr` / `taintGState*` and
        `SubstInitFinalDagFanout.taintAllNoPureShr` (`#L23-L24`), restricting
        `finalSym{,Dag}_absIds_subset_init` (`SubstTop.lean#L4142-L4158`) to
        `!A.isStatic`; allow `ρ == staticRegion` in `explicitRegsIn`, `hp_regs`
        / `hr_regs` / `hret_regs_c` (across `SubstStmtHelpers.lean#L2259`,
        `SubstTop.lean#L638`, `SubstTopNestedCall.lean#L61`,
        `SubstTopExpandCall.lean#L2560-L2585`, and `SubstTopFanoutCall.lean`),
        and `SymEvalStmtGen.callSymbolic`'s `hret_regs`
        (`BorrowCheck.lean#L2557`); update `gInstSig_subst`
        (`SubstGInstSigMain.lean#L1989`) and `gInstSig_subst_expand`
        (`SubstTopExpandCall.lean#L2582`) to assert `A.noPureShr = (if
        A.isStatic then false else !(sig.pureShrOk && !sig.emitBack))`, and
        filter `(!·.isStatic)` on `newAbs_c` /
        `newAbs.filterMap (substGRegionAbs? ...)` in
        `SubstGInstSigMain.lean#L2257` (`gInstSig_childOutTys_flat`),
        `SubstStmtHelpers.lean#L2284-L2296`
        (`symEvalStmtGen_callSymbolic_lower`),
        `SubstTopNestedCall.lean#L81-L83, #L277-L278` (`hchild_eq`,
        `symEvalStmtGen_valid_nc`), `SubstTopExpandCall.lean#L2597`
        (`instSig_newAbs_length_of_nested_nil`), and `SubstTopFanoutCall.lean`,
        as well as on `Ω₀_c.abs` passed to `finalCont{Nested,Dag}ITree` across
        `SubstTop`, `SubstTopFanout*`, and `SubstNestedTvarTop` (while passing
        `Ω₀_c.abs.map RegionAbs.absId` to `initSymWrapITree` in
        `SubstTopExpand*`); add `!gfd.regions.contains staticRegion` and
        `GTy.staticShapeOkGen gfd.tyParams` on all signature, local, and
        body-annotation types to all `FunDecl{Flat,Dag,Nested2}SubstWF*`
        predicates (discharging `fd.regionsStaticWF = true`); extend
        `InitSymGen` / `FinalSymGen` / `GInstSig` (`+ SubstGInstSig*`) with
        non-optional-ID `mkStaticOutGAbs`; and align
        `hasNonStaticMutSignatureGen` across all `FunDecl*SubstWF*`,
        `GenDeriv*ExitValid*`, and DAG/fan-out taint booleans `b`.
2.  **Flat `'static` Substitution Bridge (`Generic/SubstStatic.lean`, `< 500`
    lines)**:
    -   Handles pure value-forwarding `GFunDecl`s whose
        parameters/returns/locals are built from `.tvar α` and `.pair`
        (`idStaticGenDecl` and `pairSwapStaticGenDecl`, where every `tp` has
        `tp.isStatic = true`, `gfd.regions = []`, `gfd.outlives = []`).
    -   When `τs = toSymbolicTy (θ α)` satisfies
        `τs.staticShapeOk = true ∧ τs.nonStaticRegions = []`, `τs` is strictly a
        `.pair`-tree over borrow-free `U`, `.ref staticRegion U`, and
        `.refMut staticRegion U` (`!U.hasBorrows`). A 25-line structural
        expander `expandStaticSymVal` expands `.symB σ (.tvar α)` into the
        matching tree of `.sym`, `.borrowShr`, and `.borrowMut` leaves and
        collects the paired `.loanShr` / `.loanMut` entries into a single
        consolidated `A_static` (omitted when empty), lowering
        `idStaticGenDeriv` and `pairSwapStaticGenDeriv` directly to
        `BorrowChecksSafeNested` (composing exit `StateRelITree Ω' Ω₁` from
        `.unnamed` erasure + `moveValue`/`ToAbs.empty` clearing of partially
        moved `.pair (.bot _) (.bot _)` parameters to `.bot`, leafwise
        `StateRelITree.toSymbolic` + `StateRelITree.substLoan` α-renaming from
        `InitSym`'s `(σ_in, ℓ_in)` to `FinalSym`'s `Ω'`-fresh `(σ_out, ℓ_out)`,
        and `StateRelITree.absPerm` on `A_static`).

### 4.2 True `'static` `Box::leak` & Upgraded `leak_and_swap`

-   In
    [`Examples/Lib/BoxLeakVal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakVal.lean):
    add `boxLeakStaticSigOf τ name` (`regions := []`, `params := [("x", τ)]`,
    `retTy := .refMut staticRegion τ`, `emitBack := false`),
    `boxLeakStaticSem | [hv_x] => ITree.ret (hv_x, [])`,
    `boxLeakStaticExternOf`, and `boxLeakStaticExternOf_externFnBodySoundNested`
    for any `τ` with `!τ.hasBorrows && (toSymbolicTy τ).noRawPtrRegions`
    (equivalently `llbcTyStaticShapeOk (.refMut staticRegion τ) = Bool.true`,
    retaining `boxLeakValExternOf` if needed for legacy comparison, with `0`
    backward closures on `boxLeakStaticExternOf`).
-   In
    [`Generic/BoxLeakGenDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BoxLeakGenDeriv.lean#L23-L57),
    [`Examples/GenericSafeBoxLeakCallers.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeBoxLeakCallers.lean#L49-L120),
    [`Examples/GenericSafeAdequacyBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyBoxLeak.lean),
    and
    [`Examples/GenericSafeInstBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstBoxLeak.lean):
    upgrade `gBoxLeakValSig` and `leakAndSwapGenDecl` to `regions := []`,
    `retTy := .refMut staticRegion (.tvar 0)`,
    `tyParams := [{ id := 0, noBorrows := true, isStatic := true }]`, and
    upgrade `main_leak_and_swap_int` / `main_leak_and_swap_cell` to regionless
    `main` functions (`regions := []`) dropping `r : &'static mut τ` cleanly
    before exit.

### 4.3 Detached `std::thread::spawn` with `'static` References (`Examples/Lib/SpawnStaticSound.lean`)

Create `LeanDev/Examples/Lib/SpawnStaticSound.lean` (`< 450` lines) importing
[`Examples/Lib/SpawnSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean)
(`0` edits to `SpawnSpecs.lean` or `SpawnSound.lean`):

-   Prove unfiltered `shrTokMatch_send` (from `SpawnSound.lean`'s per-leaf
    `rawShrTok_sync` / `llbcShrLeaves_isSync_of_isSync` pattern at `#L70-L214`):
    when `(toSymbolicTy τ_Env).staticShapeOk = true`,
    `(toSymbolicTy τ_Env).nonStaticRegions = []`, and `τ_Env.isSend = true`,
    every shared-borrow leaf `.ref staticRegion U` in `τ_Env` satisfies
    `U.isSync = true` and every `.refMut staticRegion U` leaf satisfies
    `U.isSend = true`.
-   Prove `spawnDetachedStatic_sound : ExternFnBodySoundNested st MSpecs lp
    (spawnDetachedExtern cbName τ_Env name).toNested` directly on
    `lp : LinkedProgNested SpecE`: transfers `ownVal γt v_env vs_env` to
    `γt_child` via `tyMatchesLLBC_send` and transfers
    `rawShrTokBag γt i.shrArgs` to `γt_child` via `shrTokMatch_send`, invoking
    `ProgFnSpecsNested` on `idx_cb : FunSpecIdxNested lp.toSymbolicProg` with
    `0` parent backward closures (`spawnDetachedSig.regions = []`,
    `hasNonStaticMutSignature = false`).

--------------------------------------------------------------------------------

## 5. Flagship Adequacy Suite (`Examples/StaticLifetimes.lean`) & Negative Tests

Create `LeanDev/Examples/StaticLifetimes.lean`, wire it into
[`LeanDev/Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean),
and update
[`Examples/LIMITATIONS.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md)
with four closed `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems (plus
the two upgraded regionless `leak_and_swap_{int,cell}_adequate` theorems in
[`GenericSafeInstBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstBoxLeak.lean)):

1.  **`static_box_leak_mut_adequate`**: regionless `main` calls
    `box_leak_val(10) -> &'static mut Int` (`0` backward closures), mutates
    `*p += 32`, reborrows `&mut *p` into a finite `'0` helper
    `add_ten<'0>(&'0 mut Int)`, branches on `if/else` over two branch-local
    `box_leak_val` `&'static mut Int` allocations (unified via pre-join
    `substLoan` + `toSymbolic`), drops the `'static` mutable borrow via
    `dropStaticMut` + `dropStaticLoanMut` + `clearStaticAbs`, and returns `52`.
2.  **`static_mutex_freeze_adequate`**:
    `make_static_mutex(x: Int) -> &'static Mutex<Int>` (`regions = []`, `0`
    backward closures) leaks `Mutex::new(x)`, takes `&*p`, freezes via
    `freezeStatic`, and returns `&'static Mutex<Int>`; `main` locks it twice via
    `mutex_lock<'0>` / `guard_deref_mut` / `guard_drop` (`'static ↦ '0`
    coercion) and returns the accumulated value.
3.  **`static_spawn_detached_adequate`**: leaks both `AtomicI32::new(0)` and
    `Mutex::new(10)` into `&'static AtomicI32` and `&'static Mutex<Int>`, spawns
    a detached worker capturing `(&'static AtomicI32, &'static Mutex<Int>)` via
    `spawnDetachedStatic_sound`, polls the atomic release flag until completion,
    locks the `'static` mutex on the parent thread, and verifies the worker's
    mutation (`42`).
4.  **`static_poly_id_pair_swap_adequate`**: instantiates `idStaticGenDecl` and
    `pairSwapStaticGenDecl` via `Generic/SubstStatic.lean` at borrow-bearing
    `'static` types `T = &'static Int` and `U = &'static mut Int`, swaps
    `(&'static Int, &'static mut Int) -> (&'static mut Int, &'static Int)`,
    mutates and reads both components, and returns `42`.
5.  **Negative borrow-checker tests (`example : ... = false` / `= none` by
    `decide`)**:
    -   Reject `'a ↦ 'static` lifetime escalation: passing a stack `&mut x`,
        stack `&x`, or finite `&'0 mut Int` / `&'0 Int` parameter to a callee
        expecting `&'static mut Int` / `&'static Int` fails `WellTypedArg`.
    -   Reject nested `'static` shapes: `&'0 mut (&'static Int)`,
        `&'static (&'0 Int)`, `Option<&'static mut Int>`, and
        `fd.regions = [staticRegion]` fail `Ty.staticShapeOk` /
        `FunDecl.regionsStaticWF`.

--------------------------------------------------------------------------------

## 6. Modular Companion Architecture, Execution Waves, & Calibrated Effort

### 6.1 Companion-Module Discipline (Zero Monolith Bloat)

To respect the `≤ 3,500`-line / `< 2–3 min` compile ceiling and avoid bloating
`5k–7.7k`-line files (`NestedWF.lean`, `FnSoundNested*.lean`,
`StmtSoundNestedCall*.lean`), all new proofs go into small companion modules
with 1–3 line dispatch edits at existing call sites:

-   **W1 — Syntax & Declarative Core** (~`220` lines, mechanical):
    `Basic/{Syntax,Val,State,RefinementBase,RefinementITree,SemanticsBase,SemanticsDagBase,SemanticsITree}.lean`.
-   **W2 — `StateWF` Preservation** (~`550` lines, mechanical): **new**
    `StateWF/StaticWF.lean` plus 1–2 line dispatch arms in
    `StateWF/{Refinement*,Semantics*,NestedWF,DagWF}.lean`.
-   **W3 — `IrisWP` Static Soundness** (~`2,180` lines, first-time soundness):
    `IrisWP/{OwnStateNested,ReorgSound,ReorgSoundNestedLift,ReorgSoundNested,ReorgSoundNestedMain,ReorgSoundNestedEndShrLift,ReorgCompleteNestedBase,EvalAssignNestedLift2,ReborrowNestedLift,ReborrowLoanNestedLift,StateRelSoundNestedLift,StateRelSoundNestedLift2..6,StateRelSoundJoinNested,StateRelSoundMergeParentChild,StateRelSoundJoinMutBor,StateRelSoundSplitProj,StateRelCompleteNested,StmtSoundNestedDriver,Stage1bSound,FnSound,FnSoundDagTop,FnSoundDagFinal,StmtSoundDagPre,StmtSoundDagPost}.lean`
    plus **new**
    `IrisWP/{ReorgSoundStatic,StateRelSoundStatic,FnCallSoundStatic}.lean` and
    thin dispatches in `StmtSoundNestedCall*.lean` and
    `FnSound{Nested,Dag}*.lean`.
-   **W4 — Checker, Join, & `#compile_llbc_prog`** (~`620` lines, mechanical):
    `Examples/Utils/{ReorgAndStateRel,JoinCollapse,BorrowCheck*,EvalStmt*}.lean`,
    `Elab/{CompileLLBC,TranslateITree*,StateRelITree}.lean`, `LinkedProg.lean`,
    `LinkedProgNested*.lean`, `AdequacyNested.lean`,
    `UnsafeAutomation{,Proj}.lean`, and
    `Examples/Lib/{MemSwap,MemSwapBorrow,MemSwapShrBorrow}.lean`
    (`+ Examples/{Lib,Unsafe}*.lean` `extern_post` callers).
-   **W5 — Generic `T: 'static` & Upgraded `Box::leak`** (~`1,120` lines,
    mixed):
    `Generic/{Syntax,BorrowCheck,SubstInitFinal*,SubstInstSig,SubstGInstSig*,SubstReorg*,SubstStateRel*,SubstStmtHelpers,TaintFloor,SubstTop*,Subst*Fanout*,SubstNestedTvar*,BoxLeakGenDeriv}.lean`
    plus **new** `Generic/SubstStatic.lean` (`< 500` lines),
    `Examples/Lib/BoxLeakVal.lean`, and `Examples/GenericSafe*BoxLeak*.lean`.
-   **W6 — `SpawnStaticSound` & Flagship Adequacy** (~`1,050` lines, first-time
    soundness + client): **new** `Examples/Lib/SpawnStaticSound.lean` (`< 450`
    lines), **new** `Examples/StaticLifetimes.lean`, `Examples.lean`, and
    `Examples/LIMITATIONS.md`.

### 6.2 Verification Gates & Calibrated P50–P90 Effort Estimate

-   **Verification gates**: Iterative checking via `lean-lsp` MCP tools
    (`lean_diagnostic_messages`, `lean_goal`), module-level compilation via
    `timeout 300 lake build <Module>`, full workspace `timeout 300 lake build`,
    and `#print axioms` audit on all four new adequacy theorems plus upgraded
    `leak_and_swap_{int,cell}_adequate` verifying strictly
    `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`,
    `bv_decide`, or `native_decide`).
-   **Calibrated effort estimate (separating regimes)**:
    -   *Mechanical waves (W1, W2, W4, W5 generic-stack guard porting +
        `Box::leak` upgrade)*: **P50 `3h` – P90 `5.5h` active** across parallel
        `lean-lsp` subagents after W1.
    -   *First-time soundness & generic bridge (W3 `FnCallSoundStatic` /
        `freezeStatic`, W5 `SubstStatic`, W6 `SpawnStaticSound` +
        `StaticLifetimes`, budgeting `3–6` side-condition round-trips at `~15m`
        each)*: **P50 `5.5h` – P90 `9.5h` active**.
    -   *Total*: **P50 `8.5h` – P90 `15h` active** (**`10.5h–19h` wall-clock**
        including rebuilds and review/axiom gates), vs. `25h–40h+` for nested
        `'static`.
