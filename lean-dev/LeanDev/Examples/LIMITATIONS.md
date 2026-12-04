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
| **3.1** | Ending a joined mutable borrow of a non-plain type (`&mut (&'a mut T)`) whose loan is inside an abstraction; nested borrows across calls | **Theory (`LLBCSharp`, Stage 1b Complete)** | Stage 1b supports `&'b mut &'a mut T` args/returns (`noRefInRef` params, multi-inner, returning `&'a mut`, shared borrows via WP-D, `mergeParentChildWaits` loops, `paramKeyPreserving`-free Wave B-2, and non-TCB `SafeFunDecl`/`ExternFunNested` `remSlotTys`) & flat `Option<&mut T>`; all 64 adequacy entry points in `Examples.lean` closed unconditionally (`[propext, Classical.choice, Quot.sound]`, zero `sorry`); remaining Stage 1b guards (`get`, `rebor_pair_swap`, `splitPendingMutBorrow.hnoOtherPend`, `wellShapedNested2Sig` structural guards, `absChildOutShrInputs`, `noEmitBackCalls`, `hmergeWaiters ≤ 1`, `hresLoan_indep`, `splitLoanCtx` `shr = []`, `hForgetVal`) listed in §3.2 for Stage 2/3 |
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
- **Why it is a theory limitation in [`Reorg.endMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean#L510-L523)**:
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
  - **Supported**: nested `&'b mut &'a mut T` arguments/returns (including multiple inner borrows per outer region, returning inner borrows, and shared borrows) via symbolic projectors (`swap_inner`, `rebor_pair_set`, `join_nested_mut_*`, `box_leak_mut`, `id_nested`, `rebor_pair_swap_tuple` in [`NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean) and [`BoxLeakMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakMut.lean)), and `Option<&mut T>` on flat callees.
  - **Wave B-2 Hygiene & TCB Cleanup (Complete)**:
    - **Option 3 Half B**: `paramKeyPreserving` and `AbsProj.keyPres` are completely removed across the entire repository; projection-loan tracking uses `containsProjsLoan`.
    - **`remSlotTys` moved out of TCB `LLBC/*`**: `LLBC.FunDecl` and `LLBC.FunSig` carry no `remSlotTys` field. Borrow-checker / ITree `remSlotTys` slot-ordering hints live strictly in non-TCB [`LLBCSharp.SafeFunDecl` / `SafeProg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean#L379-L421) and [`ExternFunNested.remSlotTys`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L37-L47); [`LinkedProgNested.toPLProg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L118-L119) erases them via `lp.safeFuns.toLLBCProg` before invoking TCB `PL.compileProg`.
  - **Adequacy status**: Wave B-1, WP-D, and Wave B-2 are complete — all temporary `stage1bExitSigOK` restrictions (`hbatch1_guards`, `innerPerOuterLe1`, `!retTy.hasBorrows`, `!hasShrBorrows`), `paramKeyPreserving`, and TCB `remSlotTys` are gone, and [`UnsafeMutexGuardLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeMutexGuardLoop.lean) (`loop_guard_main_adequate`) compiles via `#compile_llbc` using `mergeParentChildWaits` + `MergeAbs.union` `.eraseDups` with **zero `sorry`s across the entire repository**. All 7 Stage 1b `.NotStuck` adequacy theorems in [`NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean) (`main_swap_inner_adequate`, `main_rebor_pair_set_adequate`, `main_join_nested_mut_adequate`, `main_leak_adequate`, `main_leak_direct_adequate`, `main_id_nested_adequate`, `main_rebor_pair_swap_tuple_adequate`) and all 64 adequacy entry points in [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean) are closed unconditionally with standard axioms (`[propext, Classical.choice, Quot.sound]`).

### 3.2 Remaining Stage 1b / Stage 2 Guard Inventory

Every remaining structural side condition / restriction in Stage 1b is tracked explicitly below with its planned Stage 2 / Stage 3 owner:

| Guard / Restriction | Where It Lives | Planned Owner |
|---|---|---|
| Nested callee parameter `Ty.noRefInRef` (`!isEmpty \|\| params.all Ty.noRefInRef`) | [`funDeclNestedSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L88-L96), [`Stage1bSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/Stage1bSound.lean#L328-L329) | Stage 2 |
| `get` (read-only nested borrow projection / returning inner shared/mut borrow without full split) | [`NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean) | Stage 2 |
| `rebor_pair_swap(s : &'b mut (&'a mut Int, &'a mut Int))` (multi-borrow composite reborrow swap) | [`NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean) | Stage 2 (mandatory deliverable) |
| `splitPendingMutBorrow` `hnoOtherPend` (no other pending borrows/loans in `Ω₂` when splitting a pipe projector; does not yet handle multi-inner-region outer loans) | [`ReorgITreeM.splitPendingMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L1972) / [`L2130`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2130) | Stage 2 |
| `wellShapedNested2Sig` guards: `(outerOf ρ).length ≤ 1`, nested+direct mut exclusion (`mayEmitDirectMutProj`), `noNestedMutInSum`, `retNestedChildMatchesErase`, `hasSelfNestedMut == false`, `nestedInnerRegionsOf.isEmpty \|\| remSlotTys.isEmpty` | [`wellShapedNested2Sig`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean#L1136-L1155), [`funDeclNestedSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L95-L96) | Stage 2 |
| `absChildOutShrInputs := iprop(emp)` (`#6`: `pipe_r` built with `childOutTys = []`; no shared child-out tokens) | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean#L420), [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3011) | Stage 2 / Stage 3 |
| `emitBack` / `Stmt.noEmitBackCalls` guard (`#11`: `pureShrM = true → fd.body.noEmitBackCalls prog = true`) | [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2875), [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean#L632-L637) | Stage 2 / Stage 3 |
| `hmergeWaiters ≤ 1` (at most 1 sibling abstraction waiting on merged `A₀, A₁` in `mergeAbsWaits`) | [`StateRelCoreI.mergeAbsWaits`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean#L1014-L1016) | Stage 2 / Stage 3 |
| `UniversalNestedCtxWF.hresLoan_indep` (`ctx.resLoan` invariant in return `DataVal`) | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean#L45) | Stage 2 |
| `splitLoanCtx` `⌜shr = []⌝` (split nested loan residuals require empty shared list) | [`ReorgSoundSplitPendingFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingFinal.lean#L1247-L1250) | Stage 2 |
| `SemAdtEntry.hForgetVal` (`forgetBackVal idx mv = adtForgetBackVal s idx`, blocking non-`Plain` ADTs like `VecMutRef`) | [`GhostState.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Iris/GhostState.lean#L869-L871) | Stage 3 (`VecMutRef`) |

---

## 4. `HLLC` Target Semantics & Translation Theory Limitations

In [`LeanDev/HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean) and [`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean):

1. **Single-variable loop accumulator in `HLLC.Expr.loop`** ([`LeanDev/HLLC/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean)):
   - `HLLC.Expr.loop (e_init : Expr) (x_acc : Var) (e_body : Expr)` binds a single variable `x_acc : Var`, and [`makeLoopBodyContinuations`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean) in `SymEvalStmtHLLC` currently packs only a single loop-carried variable / single-slot loop abstraction `A_loop` rather than a general tuple of all modified plain locals and active loop abstractions.
2. **Hardcoded backward-function continuation shapes in `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC`** ([`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean)):
   - While `LLBCSharp` (`InitSym`, `FinalSym`, `InstSig`, `BorrowChecks`) is fully general over arbitrary region lists `fd.regions` and parameter/return types, `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC` in `LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean` still pattern-match on a fixed set of region/parameter shapes (0/1/2 mutable borrows, 1/2 regions) when constructing HLLC backward lambda expressions.
