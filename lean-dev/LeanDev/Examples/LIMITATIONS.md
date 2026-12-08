# Known Borrow-Checking Limitations & Edge-Case Examples

This document collects valid Rust / LLBC programs that **should** borrow-check semantically, classifying each by whether it is a limitation of:
- **Computable Checker / Heuristics** ([`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean), [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean), [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean)) — i.e., a valid derivation *already exists* in the declarative `LLBCSharp` rules (`SymEvalStmt`, `StateRel`, `JoinVal`, `Collapse`, `Reorg`), or
- **Declarative Theory** ([`LeanDev/LLBCSharp/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean), [`Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Refinement.lean), [`Collapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Join/Collapse.lean), and [`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean) / [`LeanDev/HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean)) — i.e., no derivation exists in the current inductive judgments without extending the rules.

---

## Summary Table

| # | Example / Pattern | Category | Status / Where the Limitation Lives |
|---|---|---|---|
| **1.1** | Loops reborrowing a shared reference (`&'a T`) | **Heuristic (Resolved)** | Supported via `synthesizeLoopInvariant?` / `postReorgForLoopBody` in [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see [`SharedBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedBorrowLoop.lean) |
| **1.2** | Loops mutating composite values containing borrows (`(&'a mut i32, &'a mut i32)`) | **Heuristic (Resolved)** | Supported via recursive `alignValAtHoleSteps`, `joinAndCollapse?`, and `widenStatePlainList` in [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean), [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean), and [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see [`CompositeBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/CompositeBorrowLoop.lean) |
| **1.3** | Multi-`continue` loops reborrowing distinct targets across branches | **Heuristic (Resolved)** | Supported via fixed-point `joinStateList?` + `checkStateRelWithJoin` in [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see [`MultiContinueLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MultiContinueLoop.lean) |
| **2.1** | Heterogeneous sum variants with borrows (`Left(&mut x)` vs. `Right(())`) across a **loop header** | **Theory (`LLBCSharp`)** | [`SymEvalStmt.loop`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean) (single invariant state `Ω₁`) + [`JoinVal`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Join/Collapse.lean) / [`StateRel.toSymbolic`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Refinement.lean) |
| **2.2** | One-sided dead nested borrow blocking eager `Join-MutBorrows` | **Heuristic & Theory (Resolved)** | `SymEvalStmt.postReorg` + `postReorgForJoin` / `postReorgForLoopBody` in [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see [`PostReorg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorg.lean) and [`PostReorgLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorgLoop.lean) |
| **3.1** | Ending a joined mutable borrow of a non-plain type (`&mut (&'a mut T)`) whose loan is inside an abstraction; nested borrows across calls | **Theory (`LLBCSharp`, Stage 1b + Stage 2a + Stage 2b Complete)** | Stage 1b + Stage 2a + Stage 2b verify 2-level & general-DAG nested mutable borrows, shared reborrowing (`&'b (&'a T)`), `Mutex::incr`, multi-outer/multi-inner/depth-3 callees (`DagBorrows`), and flat-mut split projectors (`EitherMut`, `Pair2Mut` in `SplitProj`), with `paramKeyPreserving`/`AbsProj.keyPres`/`InternalLink.pendingMut`/`Stmt.noEmitBackCalls` removed, `remSlotTys` moved out of TCB `LLBC/*`, real `mv`-dependent `adtForgetBackVal`, and all hypothesis-bundling structs (`*Hyp`, `*Facts`, `*Spec`, `*WFInfo`, `DagMainMeta`, `DagMainExitHyps`, `CallNested*`, dead `DagInitParamsBundle`/`NestedCallRs*`) removed (retaining only structural inductive decomposition-witness records `InitParam(s)Bundle*`/`RetProjBundle*`/`RetOutBundle*`, step-invariant WF predicates `*StepWF`/`SubstPlainSpec`, hook record `StmtNestedHooks`, and pure-data `NestedCallRsArgs`). All 82 adequacy entry points in `Examples.lean` are closed (`[propext, Classical.choice, Quot.sound]`, zero `sorry`). Known Stage 2b/3 structural side conditions are tracked in §3.2 |
| **4.1** | Multi-variable / multi-borrow loop accumulators and multi-region backward functions in HLLC | **Theory (`HLLC` translation)** | Single-`x_acc` `.loop` in [`HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean) & hardcoded continuations in [`LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean) |

---

## 1. Computable Checker / Heuristic Loop Patterns (Now Resolved in `LLBCSharp`)

In the declarative theory, [`SymEvalStmt.loop`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean#L1630-L1643) accepts *any* invariant state `Ω₁` satisfying `StateRel Ω₀ Ω₁` and `StateRel Ω_cont Ω₁` for all `(.cont 0, Ω_cont) ∈ S`. All three loop patterns below are now automatically borrow-checked and proved adequate:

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
- **How it is handled**: `postReorgForLoopBody` ends overwritten anonymous shared/reserved borrows (`findAnonShrResBorrow?`) and orphaned shared loans at the end of each loop iteration, and `synthesizeLoopInvariant?` widens modified plain loop variables (`c`) via `widenStatePlainList` while preserving the shared loan on `*p`. Verified in [`SharedBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedBorrowLoop.lean).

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
- **How it is handled**: `synthesizeLoopInvariant?` evaluates the loop body, clears variables that are `.bot` at loop entry via `clearVarsToTargetBot`, joins `Ω_start` with the `.cont 0` branch states via `joinStateList?` (`JoinVal.pair` + `JoinVal.mutBorrows` + `CollapseStar`), widens plain sub-values via `widenStatePlainList`, and aligns composite sub-holes recursively via `alignValAtHoleSteps` and `checkStateRelWithJoin`. Verified in [`CompositeBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/CompositeBorrowLoop.lean).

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
- **How it is handled**: `synthesizeLoopInvariant?` joins `Ω_start` (where `p` borrows `x`) across all `.cont 0` branch states (where `p` borrows `x` on one branch and `y` on the other) via `joinStateList?` and `widenStatePlainList`, producing a single loop region abstraction holding `.loanMut ℓ_x` and `.loanMut ℓ_y`, and `evalLoopContAuto?` verifies each `.cont 0` branch against `Ω_inv` via `checkStateRelWithJoin`. After the loop breaks, the loop abstraction is ended so both `x` and `y` can be read again. Verified in [`MultiContinueLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MultiContinueLoop.lean).

---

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
- **In straight-line code (Works)**: Because `SymEvalStmt` is multi-path, `joinUnitOutcomes` falls back to `S₀ ++ S₁` when `joinAndCollapse?` returns `none`, and `match opt` evaluates `Match-Left` on the first branch and `Match-Right` on the second branch.
- **At a loop header (Theory limitation in `LLBCSharp`)**:
  - [`SymEvalStmt.loop`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean#L1630-L1643) requires a **single** invariant state `Ω₁ : State` (not a disjunction/list of states) that is refined by both the loop entry state and all `.cont 0` states.
  - If `opt : Either<&mut i32, ()>` is `Left(borrow^m ℓ v)` on loop entry and `Right(())` on `continue` (and `opt` is matched inside the loop), there is **no value `v_inv : Val`** in `LLBCSharp` such that `StateRel` relates both `Left(borrow^m ℓ v)` and `Right(())` to `v_inv` while keeping `opt` matchable:
    - `StateRel.toSymbolic` (and `JoinVal.symbolic`) requires `v.isPlainVal = true` (no borrows or loans),
    - `JoinVal` only has homogeneous `Join-Inl` (`.left ⊔ .left`) and `Join-Inr` (`.right ⊔ .right`), and
    - Replacing `opt` with `.bot` makes a subsequent `match opt` stuck.
- **Comparison with OCaml Aeneas (Shelved)**:
  - Because functional translation ([`LeanDev/LLBCSharp/HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Semantics.lean)) requires collapsing branches into a **single** symbolic state at joins and loop headers, supporting 2.1 requires allowing symbolic values of borrow-containing sum types (`σ : (&'a mut T) + unit`) together with **symbolic loan/borrow projectors** (`AProjLoans` / `AProjBorrows`, as in Aeneas's [`InterpMatchCtxs.ml`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpMatchCtxs.ml) and [`InterpProjectors.ml`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpProjectors.ml)) and reducing those projectors during symbolic sum expansion.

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
- **Why eager `JoinVal` fails at the end of `if` without prior reorganization**: In the `then` branch, `r = borrow^m ℓ_x (loan^m ℓ_tmp)` and `tmp = borrow^m ℓ_tmp 1`; in the `else` branch, `r = borrow^m ℓ_x 2` and `tmp = ⊥`. `JoinVal.mutBorrows` requires `v₀.canTakeMutBor = true` (`loan^{s,m} ∉ v₀`), which fails on `r` because `loan^m ℓ_tmp` is still inside `r`.
- **Theory & Checker status (Resolved)**:
  - **In the theory (Resolved)**: [`StepEvalStmt.postReorg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Semantics.lean#L401-L405) (in `LLBC` and `LLBCSharp`) and [`SymEvalStmt.postReorg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean#L1178-L1183) allow arbitrary `Reorg .llbcSharp` transitions on each branch outcome `(r, Ω₀) ∈ S₀` *after* a statement or branch body finishes, before `SymEvalStmt.join` or `SymEvalStmt.loopFixpoint` is applied.
  - **In the checker (Resolved)**: [`postReorgForJoin`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L1465-L1475) and [`postReorgForLoopBody`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L1490-L1499) in [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) automatically end borrows in variables that are `.bot` on peer branches (or `.bot` at loop entry) as well as orphaned shared loans after branch/loop bodies complete, proven sound via [`symEvalStmt_of_postReorgOutcomes`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L1450-L1462) (`SymEvalStmt.postReorg`). See [`PostReorg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorg.lean) and [`PostReorgLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorgLoop.lean).

### 3.1 Ending a Joined Mutable Borrow of a Non-Plain Type (`&mut (&'a mut T)`) Whose Loan Lives Inside an Abstraction — **Theory Limitation (`LLBCSharp`)**
```rust
fn join_nested_mut<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) {
    let mut px: &'a mut i32 = x;
    let mut py: &'a mut i32 = y;
    let pp: &mut (&'a mut i32) = if b { &mut px } else { &mut py };
    // Suppose `pp` is joined via `Join-MutBorrows`, then dropped so `px` can be read:
    let _ = *px;
}
```
- **Why it is a theory limitation in [`ReorgCoreI.endMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L1842) / [`ReorgITreeM.endMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2002)**:
  - Joining `pp` across the two branches via `JoinVal.mutBorrows` places `.loanMut ℓ₂ (.refMut 0 .int)` inside a joined region abstraction `A`, while `pp` holds `.borrowMut ℓ₂ (.borrowMut ℓ_ext v)`.
  - Later, to read `px`, we must end `A` (`Reorg.endAbstraction`), which requires `A.hasNoLoans = true`, so we must first end `.loanMut ℓ₂` inside `A` via `Reorg.endMutBorrow`.
  - However, `Reorg.endMutBorrow` has the side-condition:
    ```lean
    hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true
    ```
  - Because `h_loan` is inside `A` (`h_loan.insideAbs = true`) and `v = .borrowMut ℓ_ext _` has type `.refMut 0 .int` (`hasPlainTy = false`), `Reorg.endMutBorrow` is blocked by `hplain_abs` (and `ℓ_ext` is an external caller loan that cannot be ended inside the callee).
- **Comparison with OCaml Aeneas**:
  - Aeneas supports *ending* a mutable borrow of a non-plain type whose loan is inside an abstraction by projecting the given-back value via [`apply_proj_borrows`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpProjectors.ml#L102-L253) into `AEndedMutLoan { child; given_back; ... }` ([`give_back_value`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpBorrows.ml#L494-L513)). However, *joining* two distinct outer mutable borrows of a nested-borrow type (`&mut (&'a mut T)` with `bid0 ≠ bid1`) at a control-flow join is not supported in Aeneas either ([`match_mut_borrows`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpMatchCtxs.ml#L1081-L1082)).
- **Stage 1b Status (Wave B-1 + Wave B-2 Complete)**:
  - **Supported & verified**: 2-level nested mutable borrows of shapes `&'b mut &'a mut Int`, `&'b mut (&'a mut Int, Int)`, `&'b mut RefMut<'a, Int>`, and `&'b mut MutexGuard<'a, Int>` across safe/unsafe calls, joins, nested returns, and loops (`swap_inner`, `rebor_pair_set`, `join_nested_mut_*`, `box_leak_mut`, `id_nested`, `rebor_pair_swap_tuple` in [`NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean) and [`BoxLeakMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakMut.lean); `RefMut` / `MutexGuard` / loop clients in [`UnsafeRefMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeRefMut.lean), [`UnsafeMutexGuard.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeMutexGuard.lean), [`UnsafeMutexGuardLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeMutexGuardLoop.lean)), plus `Option<&mut T>` on flat callees. While the top-level soundness theorems carry no `!hasShrBorrows`, `!retTy.hasBorrows`, or `innerPerOuterLe1` hypothesis, no nested example currently takes or returns a nested `&` borrow, and rule-level side conditions still reject `&'b mut &'a T` parameters/returns and mixed return pointees such as `-> &'b mut (&'a mut T, i32)` (all listed explicitly in §3.2).
  - **Wave B-2 Hygiene & TCB Cleanup (Complete)**:
    - **Option 3 Half B**: `paramKeyPreserving` and `AbsProj.keyPres` are completely removed across the entire repository; projection-loan tracking uses `containsProjsLoan`.
    - **`remSlotTys` moved out of TCB `LLBC/*`**: `LLBC.FunDecl` and `LLBC.FunSig` carry no `remSlotTys` field. Borrow-checker / ITree `remSlotTys` slot-ordering hints live strictly in non-TCB [`LLBCSharp.SafeFunDecl` / `SafeProg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean#L379-L421) and [`ExternFunNested.remSlotTys`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L37-L47); [`LinkedProgNested.toPLProg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L123-L124) erases them via `lp.safeFuns.toLLBCProg` before invoking TCB `PL.compileProg`.
  - **Stage 2a Status (Layer 0a + All 3 Mandatory Carryovers Complete)**:
    - **`rebor_pair_swap`** (`&'b mut (&'a mut Int, &'a mut Int) -> &'b mut &'a mut Int`): `Ty.noDualMutPairAt` replaced by `Ty.nestedPairCleanAt` with type-directed `flattenDataValsToTys` / `bindCallBacksFor` (`StmtSoundNestedPairInner`, `StmtSoundNestedCall*`); `main_rebor_pair_swap_adequate` (`32`) verified in [`NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean).
    - **`get`** (`&'b mut &'a mut Int -> &'b mut Int`): dropped `w.hasNoLoansOrBorrows` from `SplitPendingArgOK.borrowMut` and added `outerMergeLoansVal` (`ReorgSoundSplitPending{,Final}`); `main_get_unchanged_adequate` (`20`) and `main_get_replaced_adequate` (`12`) verified in [`NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean).
    - **`VecMutRef<'a, Int>` (pure `EmptyE`)**: generalized `adtForgetBackVal (s : AdtSpec) (idx : Nat) (mv : ModelVal)` (`modelValToBackDataVal`) and `SemAdtEntry.hForgetVal` so forgotten ADTs return their real semantic model value without `SpecE`; verified `VecMutRefLib` (`0→1→2` dynamic heap growth, `new`/`push`/`get_mut`/`free`) + `main_push_mutate_free_adequate` (`147`) and `main_push_mutate_forget_adequate` (`42`) in [`UnsafeVecMutRef.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeVecMutRef.lean).
    - **Cleanup**: dead cyclic `InternalLink.pendingMut` deleted from `SemanticsBase.lean` / `OwnStateNestedShrSpine.lean`.
  - **Stage 2b Status (Layer `0b-i` + `0b-ii` `#9a` & `#9b` Complete)**:
    - **Layer `0b-i` (Feature B shared reborrowing)**: `OwnValShrSplit`, Option A `sharedUnfold` (`&'b (&'a T)`), verified in [`OutlivesAndSharedRebor.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/OutlivesAndSharedRebor.lean) (`main_rebor_shr_adequate`, `main_rebor_shr3_adequate`, `main_rebor_shr_pair_adequate`).
    - **Layer `0b-ii` `#9a`**: 3-arg `SlotKey.childOut prodId consId idx`, per-edge `edgeOutTys`, live `remAbsShr` / `HandoffEdge.shrPred` (`#6`), deletion of `Stmt.noEmitBackCalls` in favor of `RegionAbs.noPureShr` (`#11`), verified in [`MutexIncr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexIncr.lean) (`main_incr_adequate`).
    - **Layer `0b-ii` `#9b` (General Region-DAG, Multi-Outer, Multi-Inner, Depth-≥-3 Callees)**: `wellShapedDagSig`, `buildDagAbsList`, standalone `InitSymDag` / `FinalSymDag` / `InstSigDag`, `ReorgCoreI.splitPendingMutBorrowMulti`, `ReorgCoreI.expandSymRefMutNested`, full DAG function-body & call-site Iris soundness (`FnSoundDag{Init,Main,Top,Final}`, `StmtSoundDag{Contract,WF,Out,Pre,Post,Post2,Final}`), verified end-to-end in [`DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean):
      - Sibling outlives: `main_choose_outlives_true_adequate` (`119`), `main_choose_outlives_false_adequate` (`109`), `main_id_second_outlives_adequate` (`110`).
      - Multi-outer (`(outerOf ρ).length ≥ 2`): `main_f_mut2_adequate` (`33`).
      - Multi-inner (`splitPendingMutBorrowMulti`): `main_rebor_multi_inner_adequate` (`30`).
      - Depth-3 nested mutable borrow callees: `idMut3OnlyProg_fnSpecs_sound` (`set_mut3`, `id_mut3`).
    - **Layer `0b-iii` (Split-Projector Rules `splitProjLoans` & `splitProjBorrows`)**: positional region-mask splitting (`projPosMask`, `maskCoverEq`, `isProjMaskSplit`), option-returning `mergeGB` / `splitGB` give-back combinators (turning shape/tag mismatch into `ITree.panic` discharged by the user's WP proof), `StateRelITree.{splitProjLoans,splitProjBorrows}` guarded by `(hflat : τ.flatMut = Bool.true)`, companion Iris soundness (`OwnValSplitProj`, `StateRelSoundSplitProj`) wired into the 32-constructor `stateRelITree_nested_sound` router, automated post-call elaborator synthesis (`Elab/StateRelITree.lean`, `Elab/TranslateITree.lean`, `Elab/CompileLLBC.lean`), verified end-to-end in [`SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean):
      - Pure safe `.sum` tag-matched splitting (`EitherMut`): `main_split_proj_true_adequate` (`120`), `main_split_proj_false_adequate` (`210`), `main_split_proj_adequate (c : Bool)` (`if c then 120 else 210`).
      - 2-region `.adt` ascending-index splitting (`Pair2Mut`): `main_pair2_split_adequate` (`300`).
  - **Adequacy status**: All **82** adequacy entry points in [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean) (including all 5 `#9b` DAG entry points in [`DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean) and all 4 Layer `0b-iii` split-projector entry points in [`SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean)) are closed with strictly standard axioms (`[propext, Classical.choice, Quot.sound]`) and zero `sorry`s across the repository.

### 3.2 Known Stage 2b / Stage 3 Guard Inventory

Every known program-rejecting structural side condition / restriction after Stage 2b Layer `0b-iii` is tracked below:

| Guard / Restriction | What It Rejects / Requires | Where It Lives | Status / Planned Owner |
|---|---|---|---|
| Nested callee parameter `Ty.noRefInRef` (`isEmpty \|\| params.all Ty.noRefInRef`) | Rejects `&'b (&'a T)` parameters on nested/DAG callees (flat callers & callees support `&'b (&'a T)` via Layer `0b-i`) | [`funDeclNestedSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L86-L94), [`funDeclDagSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L99-L109), [`Stage1bSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/Stage1bSound.lean) | Flat resolved (`#8b`); nested/DAG deferred |
| Layer `0b-i` shared-reborrow guards (`Ty.canUnfoldShared`, `opaqueSharedRetOk`) | `Ty.canUnfoldShared` is `false` for `.sum`/`.adt`/`.refMut`/`.rawPtr`/`.unsafeCell` pointees (blocking shared-reborrow unfolding through those pointees); calls passing an opaque `&ρ_b τ_in` argument additionally require `opaqueSharedRetOk` (callee `retTy` may not mention any region of `τ_in` other than `ρ_b`) | [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean#L273), [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1086-L1102) | Open |
| `wellShapedDagSig` (`#9b`) — **depth-≥-3, sibling outlives, multi-outer, multi-inner** | Resolved for general DAG callees & depth-2/sibling/multi-outer/multi-inner callers in `#9b` (`choose_outlives`, `id_second_outlives`, `f_mut2`, `id_pair_mut`, `set_mut3`, `id_mut3`); still requires `noDeepAdtShr`, `nestedParamInnerCleanDag`, `mayEmitDirectMutProjDag` disjointness, return alignment (`retNestedChildMatchesEraseDag`), `isDagAcyclic`, and outlives endpoint membership in `regions` | [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean#L565-L587), [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean) | Partially resolved (`#9b`); remaining checks open |
| Depth-≥-3 concrete local-root calling (`main_mut3_*`) & depth-3-in-depth-3 wrappers (`wrap_set_mut3`) | Concrete local-root ending of depth-≥-3 borrows stops at `endMut` because `OwnVal.ProjResMut` does not propagate `resBor` hop-by-hop across multiple nested levels; depth-3 wrappers calling depth-3 callees hit a redundant transitive `waitsOn` edge in `mergeAbsWaits` (`A2.waitsOn = [4, 1]` vs `[4]`). Depth-3 callees themselves (`set_mut3`, `id_mut3`) compile and certify via `idMut3OnlyProg_fnSpecs_sound` | [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean#L617-L628), [`StmtSoundDagPost.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagPost.lean) | Open post-`#9b` limitation |
| Split-projector rules (`splitProjLoans` / `splitProjBorrows`) & `wellShapedDagSig.noNestedMutInSumDag` | Flat-mut split projectors (`EitherMut`, `Pair2Mut`) resolved in Layer `0b-iii` (`Examples/SplitProj.lean`); split rules require `hflat : τ.flatMut = true` (excluding nested `.refMut r1 (.refMut r2 T)`), `hnr : τ.noRawPtrRegions = true`, `hnotValSym` (`splitProjLoans` fires only once `.symB σ` has left all values), and `hfreshGlobal`/`hlocalFresh`; `mergeGB`/`splitGB` return `Option` (`none` → `ITree.panic` discharged by user WP); `noNestedMutInSumDag` still guards nested `&mut` under a `.sum` on DAG callees | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L1787-L1815), [`StateRelSoundSplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelSoundSplitProj.lean), [`Examples/SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean) | Resolved (`0b-iii`) for `τ.flatMut = true`; guards explicit |
| `hasSelfNestedMut == false` & `!isEmpty \|\| (remSlotTys.isEmpty && remEdgeSlotTys.isEmpty)` | Rejects `&'a mut &'a T`; forbids residual slot hints on flat Stage 1a functions | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean), [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean) | By design |
| `InstSig.mkNested.hord` / `InstSigDag.hord` | Requires nested mutable borrows in call arguments to appear before symbolic projectors in fixed slot order | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean), [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean) | Stage 2b |
| `FinalSym.mkNested` / `FinalSymDag.mk` link-ordering & `remSlotTys` / `remEdgeSlotTys` | `mutBeforeSymProj` / `houtlInLinksOrder` / `hnoMutRemEmpty` require non-empty data types on residual links matching declared `remSlotTysFor` / `remEdgeSlotTysFor` | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean) | Stage 2b |
| Extern & entry-point signature restrictions (`ExternFunNested.WellFormed`, `outlives = []`) | `ExternFunNested.WellFormed` accepts only `funDeclNestedSigWF` / `wellShapedNested2Sig` shapes (not general DAG extern signatures); flat Stage 1a externs require `outlives.isEmpty`; top-level entry points require `sig.outlives = []` | [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L86-L113), [`LinkedProg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProg.lean#L73) | Open |
| `splitPendingMutBorrow` / `splitPendingMutBorrowMulti` | Multi-inner-region outer loans (`&'b mut (&'c mut Int, &'d mut Int)`) **resolved in `#9b`** (`main_rebor_multi_inner_adequate`); `hnoShrPipe` + `Val.canSplitPendingMut` still guard `&'b mut &'a T` params at exit | [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean), [`ReorgSoundSplitPendingMultiFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingMultiFinal.lean) | Multi-inner **Resolved (`#9b`)**; `&mut &` exit deferred |
| `toAbs.hnonNested`, `endAbstraction`/`endAbstractionNested` (`hwaits`/`hnoWaiter`), and flat-only `mergeAbs` | `toAbs` rejects nested borrows into abstractions; ending an abstraction requires no active waiter (`hnoWaiter`) and flat `endAbstraction` requires `waitsOn = []` | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean), [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean) | Open |
| `absChildOutShrInputs` (`#6`) — **RESOLVED in `#9a`** | Upgraded from `emp` to live per-edge `remAbsShr` + `HandoffEdge.shrPred` + `outerChildEdgeShr` across `OwnStateNested`, `ConcreteAbsInterp{Outer,Pipe,Main}NestedG`, `ConcreteAbsInterpDag{Pipe,Main}G`, and `funSpecPostNested` | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean), [`StmtSoundNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean) | **Resolved (`#9a`)** |
| `Stmt.noEmitBackCalls` (`#11`) → `RegionAbs.noPureShr` | `Stmt.noEmitBackCalls` deleted globally and replaced by per-abstraction `RegionAbs.noPureShr` + `StateRelITree.absTaintNoPureShr`; safe `&Mutex<T>` helpers whose `emitBack = true` callee abstraction ends before exit verify with `pureShrOk = true` (`Examples/MutexIncr.lean`). Remaining guard: `pureShrOk` is hardcoded `true` on `SafeFunDecl` (`Translation/Syntax.lean:420`), `InitSym`/`FinalSym`(+Dag) pin `noPureShr := !fd.isPureShrCallee`, `MergeAbs` ORs it, and taint only goes `false → true`, so a safe function cannot exit with a signature abstraction that absorbed an `emitBack = true` callee's abstraction (e.g., a safe wrapper returning `guard_deref_mut(g)` directly) | [`State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean), [`Translation/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean#L420), [`Examples/MutexIncr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexIncr.lean) | Partially resolved (`#9a`); safe-wrapper signature-taint guard open |
| `mergeAbsWaits` (`hnoBoth`, `hdisjWaits`, `hnoReach`) & `mergeParentChildWaits` (`hnoPending₀/₁`, `hnoOtherWaiter₁`, `hdisjWaits`, `hnoReach₁₀`) | `hmergeWaiters ≤ 1` and `duplicable ∨ waiterCount ≤ 1` **dropped in `#9a`** via per-edge `SlotKey.childOut prodId consId idx` + `RegionAbs.edgeOutTys`; remaining pending-free / disjoint-waits merge preconditions stay | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean) | Partially resolved (`#9a`) |
| `UniversalNestedCtxWF.{hresLoan_indep, hresBor_dup, hresLoan_dup}` & `splitLoanCtx` `⌜shr = []⌝` | `ctx.resLoan` ignores return `DataVal` (`hresLoan_indep`), `ctx.resBor`/`ctx.resLoan` are duplicable, and forwarded nested loan residuals require empty shared list (`shr = []`) | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean) | Open |

---

## 4. `HLLC` Target Semantics & Translation Theory Limitations

In [`LeanDev/HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean) and [`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean):

1. **Single-variable loop accumulator in `HLLC.Expr.loop`** ([`LeanDev/HLLC/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean)):
   - `HLLC.Expr.loop (e_init : Expr) (x_acc : Var) (e_body : Expr)` binds a single variable `x_acc : Var`, and [`makeLoopBodyContinuations`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean) in `SymEvalStmtHLLC` currently packs only a single loop-carried variable / single-slot loop abstraction `A_loop` rather than a general tuple of all modified plain locals and active loop abstractions.
2. **Hardcoded backward-function continuation shapes in `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC`** ([`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean)):
   - While `LLBCSharp` (`InitSym`, `FinalSym`, `InstSig`, `BorrowChecks`) is fully general over arbitrary region lists `fd.regions` and parameter/return types, `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC` in `LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean` still pattern-match on a fixed set of region/parameter shapes (0/1/2 mutable borrows, 1/2 regions) when constructing HLLC backward lambda expressions.
