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
| **3.1** | Ending a joined mutable borrow of a non-plain type (`&mut (&'a mut T)`) whose loan is inside an abstraction; nested borrows across calls | **Theory (`LLBCSharp`, Stage 1b + Stage 2a Complete)** | Stage 1b + Stage 2a verify 2-level nested mutable borrows (`&'b mut &'a mut Int`, `&'b mut (&'a mut Int, Int)`, `&'b mut (&'a mut Int, &'a mut Int)`, `&'b mut RefMut<'a, Int>`, `&'b mut MutexGuard<'a, Int>`, `&'b mut VecMutRef<'a, Int>`) across calls, joins, nested returns (`id_nested`, `rebor_pair_swap`, `rebor_pair_swap_tuple`, `get`, `box_leak_mut`), and `mergeParentChildWaits` loops (`UnsafeMutexGuardLoop`), with `paramKeyPreserving`/`AbsProj.keyPres`/`InternalLink.pendingMut` removed, `remSlotTys` moved out of TCB `LLBC/*`, and real `mv`-dependent `adtForgetBackVal` (`VecMutRef<'a, Int>` in pure `EmptyE`). All 69 adequacy entry points in `Examples.lean` are closed (`[propext, Classical.choice, Quot.sound]`, zero `sorry`). Remaining Stage 2b/3 structural side conditions are tracked in §3.2 |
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
  - **Adequacy status**: All 10 `.NotStuck` adequacy theorems in [`NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean), both `.NotStuck` adequacy theorems in [`UnsafeVecMutRef.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeVecMutRef.lean), and all **69** adequacy entry points in [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean) are closed with strictly standard axioms (`[propext, Classical.choice, Quot.sound]`) and zero `sorry`s across the repository.

### 3.2 Remaining Stage 2b / Stage 3 Guard Inventory

Every remaining program-rejecting structural side condition / restriction after Stage 2a (signature-level, rule-level, and Iris-contract-level) is tracked explicitly below with its planned Stage 2b / Stage 3 owner:

| Guard / Restriction | What It Rejects / Requires | Where It Lives | Planned Owner |
|---|---|---|---|
| Nested callee parameter `Ty.noRefInRef` (`isEmpty \|\| params.all Ty.noRefInRef`) | Rejects `&'b (&'a T)` parameters (e.g. `rebor_shr<'b, 'a>`) on nested callees | [`funDeclNestedSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L93-L94), [`Stage1bSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/Stage1bSound.lean#L328-L329) | Stage 2b (Feature B) |
| `wellShapedNested2Sig`: strict 2-level nesting (`!nestedInner.contains ρ'`, `.refMut` depth cap) | Rejects depth ≥ 3 nested mutable borrows (`&'c mut &'b mut &'a mut T`) | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L972), [`L1146`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1146) | Stage 2b (Feature C) |
| `wellShapedNested2Sig`: `nestedParamInnerClean` / `Ty.nestedPairCleanAt` | Allows homogeneous dual inner mutable borrows (`rebor_pair_swap`), still rejects mixed inner/non-inner or sum-nested pairs under one outer `&'b mut` | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L984-L998) | Stage 2b (Feature C/A) |
| `wellShapedNested2Sig`: `nestedChildEraseOk` / `retNestedChildMatchesErase` | Requires returned `&'b mut τ_in` to satisfy `giveBackDataTy? [r] τ_in == some (eraseTyData τ_in)` — rejects `-> &'b mut &'a T`, `-> &'b mut (&'a mut T, i32)`, `-> &'b mut (&'a1 mut T, &'a2 mut U)` | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1031-L1037), [`L1068`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1068), [`L1155`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1155) | Stage 2b (Feature C) |
| `wellShapedNested2Sig`: child-out arity (`outerChildDataTysSig == retTy.nestedMutInnerDataTysAt ρ`) | Rejects an outer region wrapping two inner regions when `retTy` returns a nested slot for only one of them (e.g. `(x : &'b mut &'a1 mut T, y : &'b mut &'a2 mut U) -> &'b mut &'a1 mut T`) | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1147-L1149) | Stage 2b (Feature C) |
| `wellShapedNested2Sig`: `(outerOf ρ).length ≤ 1` | Rejects two distinct outer regions wrapping the same inner region (e.g. Stage 3 `f_mut2<'a, 'b, T>(&'a mut T, &'b mut T)`) | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1154) | Stage 2b (Feature C) |
| `wellShapedNested2Sig`: nested+direct mut exclusion (`mayEmitDirectMutProj`) | Rejects combining a nested inner slot on `ρ` with a direct sum/ADT mut projector on the same `ρ` (e.g. `replace<'a, T>` at sum/ADT `T`) | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1151-L1153) | Stage 2b (Feature C/A) |
| `wellShapedNested2Sig`: `noNestedMutInSum` | Rejects any `&mut` under a `.sum` in any param/ret of a nested signature | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L967-L973), [`L1142-L1145`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1142-L1145) | Stage 2b (Feature A) |
| `hasSelfNestedMut == false` & `!isEmpty \|\| (remSlotTys.isEmpty && remEdgeSlotTys.isEmpty)` | Rejects `&'a mut &'a T` on both flat and nested paths; forbids residual slot hints on flat functions | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1142), [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L93-L94) | Stage 2b |
| `InstSig.mkNested.hord` (`nestedArgMutOrderOk`) | Requires nested mutable borrows in call arguments to appear before symbolic projectors in fixed slot order, and rejects mixed concrete+`.symB` pairs inside a single outer `&'b mut` (prevents slot transposition across `vals ++ projs`) | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1107-L1126) | Stage 2b (Feature C) |
| `FinalSym.mkNested.{hlinksValid, hlinkTys, hlinksOrder}` | `mutBeforeSymProj` (`hlinksOrder`) requires `!τ.hasBorrows` on `.mutLoan` links and `!τ.hasShrBorrows` on `.symProj` links; `hlinksValid` requires `dataTy.isSome` (blocking shared-kind `pipe → main` links such as `MutexGuard<'c, Int>` in generic `swap`); `hlinkTys` requires link types on every return path to equal declared `remSlotTysFor ρ` | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1866-L1872), [`L1958-L1962`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1958-L1962) | Stage 2b (Feature C/D) |
| `splitPendingMutBorrow` guards: `hnoShrPipe` (`noShrPipeSymB`), `hvalid` (`Val.canSplitPendingMut`), `hwaitsPipe`, and `hnoOtherPend` | `hnoShrPipe` + `hvalid` block giving back `&'b mut &'a T` params at exit; `hnoOtherPend` forbids another pending borrow projector on the same loan `ℓ` or newly emitted `ℓ'` (blocking multi-inner-region outer loans `&'b mut (&'c mut Int, &'d mut Int)`) *(Stage 2a lifted `SplitPendingArgOK.borrowMut`'s `w.hasNoLoansOrBorrows` for `get`)* | [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L1433-L1477), [`L1971-L1978`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L1971-L1978), [`Val.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean#L91-L95) | Stage 2b (Feature B/C) |
| `toAbs.hnonNested`, `endAbstraction`/`endAbstractionNested` (`hwaits`/`hnoWaiter`), and flat-only `mergeAbs` | `toAbs` rejects nested borrows into abstractions; ending an abstraction requires no active waiter (`hnoWaiter`) and flat `endAbstraction` requires `waitsOn = []`; flat `mergeAbs` requires `waitsOn = []` and no waiter | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L960), [`L982-L987`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L982-L987), [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L1934-L1948) | Stage 2b (Feature C) |
| `absChildOutShrInputs := iprop(emp)` (`#6`) | `pipe_r` has no shared child-out residual channel (`childOutTys = []` at `FinalSym`); blocks shared resources crossing `waitsOn` edges | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean#L420), [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3011) | Stage 2b (Feature D) |
| `FunSig.emitBack` & `Stmt.noEmitBackCalls` (`#11`) | Flat `BorrowChecksSem` requires `params.any hasShrBorrows → noEmitBackCalls`, widened in nested `BorrowChecksSemNested` to `(params.any hasShrBorrows \|\| retTy.hasShrBorrows) → noEmitBackCalls` — blocking safe `&Mutex<T>` helpers that call `emitBack = true` externs (`guard_deref_mut`); to be deleted in favor of internal `RegionAbs.noPureShr` | [`LLBC/Extern.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Extern.lean#L17), [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2874-L2875), [`L3083-L3084`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3083-L3084) | Stage 2b (Feature D) |
| `mergeAbsWaits` (`hmergeWaiters ≤ 1`, `hnoBoth`, `hdisjWaits`, `hnoReach`) & `mergeParentChildWaits` (`hnoPending₀/₁`, `hnoOtherWaiter₁`, `hdisjWaits`, `hnoReach₁₀`) | At most 1 sibling abstraction waiting on merged `A₀, A₁` in `mergeAbsWaits`; pending-free / single-waiter / disjoint-waits merge preconditions | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L1001-L1039) | Stage 2b (Feature C) |
| `UniversalNestedCtxWF.{hresLoan_indep, hresBor_dup}` & `splitLoanCtx` `⌜shr = []⌝` | `ctx.resLoan` ignores return `DataVal` (`hresLoan_indep`), `ctx.resBor` is duplicable (`hresBor_dup`), and forwarded nested loan residuals require empty shared list (`shr = []`) | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean#L45-L48), [`ReorgSoundSplitPendingFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingFinal.lean#L1247-L1250) | Stage 2b (Feature B/C) |

---

## 4. `HLLC` Target Semantics & Translation Theory Limitations

In [`LeanDev/HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean) and [`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean):

1. **Single-variable loop accumulator in `HLLC.Expr.loop`** ([`LeanDev/HLLC/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean)):
   - `HLLC.Expr.loop (e_init : Expr) (x_acc : Var) (e_body : Expr)` binds a single variable `x_acc : Var`, and [`makeLoopBodyContinuations`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean) in `SymEvalStmtHLLC` currently packs only a single loop-carried variable / single-slot loop abstraction `A_loop` rather than a general tuple of all modified plain locals and active loop abstractions.
2. **Hardcoded backward-function continuation shapes in `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC`** ([`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean)):
   - While `LLBCSharp` (`InitSym`, `FinalSym`, `InstSig`, `BorrowChecks`) is fully general over arbitrary region lists `fd.regions` and parameter/return types, `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC` in `LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean` still pattern-match on a fixed set of region/parameter shapes (0/1/2 mutable borrows, 1/2 regions) when constructing HLLC backward lambda expressions.
