# Conceptual Design: Thread-Local State Authority, Non-Atomic Memory, `UnsafeCell`, and RustBelt/VerusBelt Concurrency for `LLBC` / `LLBC#`

## 1. Motivation & Diagnosis of the Current Global `LLBCInv`

In our current mechanized architecture (`LeanDev/LLBC/Iris/` and `LeanDev/LLBCSharp/IrisWP/`), all exclusive physical memory owned by `LLBC` variables and mutable borrows sits inside a single, machine-wide Iris invariant:

```lean
def LLBCInvBody : IProp GF :=
  ∃ (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) (addrof : LLBC.Loan → PL.Addr),
    ⌜LLBCInvWF Ω m_addr addrof⌝ ∗
    ((LLBCGS.locName GF) ↪●MAP Ω) ∗
    ownAddrMap m_addr ∗
    ownStateCells addrof Ω

def LLBCInv : IProp GF := inv llbcN LLBCInvBody
```

Wrapping `LLBCInvBody` in an Iris invariant `inv llbcN` made `LLBCInv` persistent (`Persistent LLBCInv`), which simplified early rule signatures, but introduced **four deep architectural limitations**:

1. **Forced Physical Atomicity on Safe `LLBC` Memory Accesses**:
   Every safe `LLBC` dereference, copy, move, match-tag read, and assignment in `LeanDev/LLBC/Iris/WeakestPre.lean` opens `inv llbcN` around the underlying `PL.Iris.Expr` via `twp_open_llbcInv`, requiring `[Language.Atomic ↑s e]` (and `Copy-SharedLoan` in `EvalAssignSound.lean:6138–6650` even bypasses `twp_load` to invoke 1-step `HeadStep.loadS` directly via pure `PLStateInterp` peeks!). That works today *only* because `PL.Iris` models arbitrary-width slice reads (`load p sz`) and writes (`store p v`) as single atomic `HeadStep`s.
   - In a realistic concurrent memory model (C11 / `λ_Rust` / CompCert), ordinary reads and writes are **non-atomic (`↦na`)**: concurrent unsynchronized read-write or write-write accesses are undefined behavior (modeled operationally as stuckness via 2-step race-detecting transitions), and their **defining proof-theoretic property in Iris is that invariants (`inv N P`) cannot be opened around them**.
   - Likewise, if `PL` lowers multi-word copies (`sz > 1`) to non-atomic word-by-word `memcpy`, `load` and `store` cease to be `Language.Atomic` even on a single thread. Under `inv llbcN`, every safe `LLBC` read and write breaks immediately.

2. **Awkward Extraction of `PL` Points-Tos for `LLBC` Values**:
   Unsafe `PL` externs (`from_mut`, `as_mut`, `vec_push`, `list_pop_front`) need genuine, linear `PL` points-to resources (`a ↦slice vs`, `externHeap 1 ...`) held across multi-step loops and multiple function calls. Under `LLBCInv`:
   - Exclusive values inside `ownStateCells addrof Ω` are parameterized by the existential `addrof : Loan → PL.Addr`, forcing boilerplate `addrof`-erasure lemmas (`OwnPlainVal` / `plainCells`, or 90-line `valCells_to_shrValCells` conversions).
   - Detaching cells from `u ↦anon (.borrowMut ℓ v)` requires opening `LLBCInv` and overwriting `Ω(.anon u)` with a fake `.rawPtr` tombstone whose `valCellsNoAddr` happens to be `True`. For a stack variable `b ↦var v`, `locCells` *always* retains cells at `⟨b, 0⟩` unless one manually manufactures a loan node.
   - At `ExternFnBodySound` (`LeanDev/LinkedProg.lean`), shared references `&'0 T` arrive cleanly detached in `rawShrTokBag` (`ℓ ↦shr{q} v`), whereas mutable references `&'0 mut T` and `!Copy` external heaps arrive trapped inside `LLBCInv` behind `u_anon ↦anon v`.

3. **Address-Parameterized `own` & Global `addrof` Duplication**:
   In RustBelt (`[[τ]]_own(tid, vs)` vs. `[[τ]]_shr(κ, tid, a)`), owned type interpretations take the **flat cell list `vs : PLVal`** rather than a physical address `a : PL.Addr` (since owned values are movable by `memcpy`), whereas shared interpretations take `a : PL.Addr` (since `&T` pins the referent in memory). Parameterizing `valCells` and `ExternStack` separately by `addrof` and `a` forces extra stack-split/join machinery and couples opaque external types to stack-layout predicates.

4. **Incompatibility with `UnsafeCell<T>`, `!Sync` Interior Mutability, and RustBelt `Send`/`Sync`**:
   A single global `locName` baked into `[LLBCGS hlc GF]` couples the entire machine to one `RtStateLLBC`, while `inv llbcN` makes it impossible to model **`UnsafeCell<T>`** as the core interior-mutability primitive upon which both `!Sync` abstractions (`Cell<T>`, `RefCell<T>`, `Rc<T>`, `OnceCell<T>`) and `Sync` abstractions (`AtomicI32`, `Mutex<T>`, `RwLock<T>`) are built as libraries by different verification means, with `Send` and `Sync` characterized semantically as thread-ID independence of `own` and `shr`.

---

## 2. Why Naively Deleting the Invariant Fails ("The Model 0 Trap")

When confronted with the limitations of `inv llbcN`, it is tempting to swing to the opposite extreme (**Model 0**): *delete `LLBCInv` and `γloc` altogether, and define `b ↦var v` and `u ↦anon v` directly as recursive `PL` cell predicates*.

**Model 0 fails conceptually and practically for five interlocking reasons**:

1. **Physical Cell Ownership Is Not Value-Injective (Loss of Agreement & Recombination)**:
   Physical memory erases types, uninitialized state, padding, and loan structure:
   - Uninitialized `bot .int` (`∃ vs, |vs| = 1 ∗ a ↦slice{1/2} vs`) and initialized `lit (.int 5)` (`a ↦cell{1/2} (.lit 5)`) **can hold simultaneously** with `v₁ ≠ v₂`.
   - Sum padding (`∃ pad, ...`) does not determine trailing uninitialized cells.
   - Loan markers `.loanMut ℓ₁ τ` and `.loanShr ℓ₂ v` own *zero* physical cells (only persistent `ℓ ↦addr a`), which is duplicable and agrees with *any* physical state at `a`.
   Consequently, if `loc ↦llbc{dq} v` is defined directly as physical cells, **fractional agreement (`loc ↦llbc{dq₁} v₁ ∗ loc ↦llbc{dq₂} v₂ ⊢ ⌜v₁ = v₂⌝`) is false**, and fractional recombination fails unless `v₁ = v₂` is proved externally.

2. **Loss of Location Identity & Disjointness (`pointsToLoc_ne`)**:
   For any plain value `v` (`.lit 42`, `(1, 2)`, `.borrowShr ℓ`), addressless payload ownership owns **zero physical cells (`emp`)**. Without an authoritative ghost map `Ω`, `u₁ ↦anon (.lit 1) ∗ u₂ ↦anon (.lit 2)` is `emp ∗ emp`, which does **not** entail `u₁ ≠ u₂`! Yet both `LLBC.Iris/Reorg.lean` (two-location reorganizations) and `LLBCSharp/IrisWP/` (`uMap` injectivity, `llbcInv_anon_pair`, call-argument staging) rely pervasively on `pointsToLoc_ne`.

3. **Loss of the Authoritative Value Spine for 0-Cell Nested Shared-Loan Rewrites (`Ghost-Update-Inside-LoanShr`)**:
   In `LLBC#`, unrestricted shared reborrows (`SR-Reborrow-SharedLoan-General`, `StateRelReborrowLoan.lean`) rewrite `.loanShr ℓ v ⇝ .loanShr ℓ v'` *even inside outer shared loans* while maintaining exact structural alignment (`OwnValLoanFrac`) between symbolic `v# : LLBCSharp.Val` and concrete `v_root : LLBC.Val` at `loc ↦llbc v_root`. Because `loc ↦llbc v_root` is an authoritative `GhostMap` fragment, `Ghost-Update-Inside-LoanShr` updates `v_root` cleanly in `Ω` while touching zero physical cells. Without `Ω`, there is no authoritative value spine anchoring `loc`.

4. **Collapse of the Part I / Part II Abstraction Barrier**:
   `LLBC.Iris` (Part I) encapsulates all `PL` pointer arithmetic, block-size tokens `bi ↦sz`, sum-tag padding slices, and slice splitting behind ~15 algebraic rules over `loc ↦llbc v` and `ℓ ↦shr{q} v`. `LLBCSharp.IrisWP` (Part II) reasons purely over symbolic borrow trees, path-indexed `NFrac` conservation, and `InterpAbs` view shifts without touching raw `PL` slices. Deleting the location ghost map dumps raw `PL` layout plumbing into every symbolic `LLBC#` proof.

5. **No Thread-Local Token for `!Sync` Non-Atomic Invariants (`Cell<T>`, `RefCell<T>`, `Rc<T>`)**:
   If execution carries *no* thread-local pool authority, then as soon as a `!Sync` wrapper over `UnsafeCell<T>` is shared (`&'a Cell<T>`, `&'a RefCell<T>`), its underlying non-atomic `PL` cells cannot live in read-only fractional `↦na{.own q}` and cannot be mutated inside an Iris `inv`. One would be forced straight back into RustBelt's heavy `na_own tid (F : CoPset)` mask-set discipline on every safe function specification.

---

## 3. Core Conceptual Synthesis: RustBelt + VerusBelt Architecture

The right architecture neither wraps state in a global Iris `inv` (Model 1) nor discards the authoritative `LLBC` state spine (Model 0), nor hardcodes concrete container/concurrency types (`Cell`, `RefCell`, `Mutex`) into the core language. Instead, combining **RustBelt** (address-free `own(γt, vs)` vs. address-indexed `shr(γt, q, a)`, open semantic wrapper types, and `Send`/`Sync` as thread-ID independence) with **VerusBelt** (`UnsafeCell<T>` identified in pure specs by `CellId` with tokenized `UnsafeCellPerm` and a 2-state physical swap invariant) yields four clean, orthogonal layers:

```mermaid
flowchart TB
  subgraph L4["Layer 4 (Phase-2 Libraries): Safe Abstractions on UnsafeCell & Concurrency"]
    Libs["External Library Modules Built on UnsafeCell & Raw Pointers:<br/>• Freeze Heap: List, Vec, JoinHandle (fractional ↦na)<br/>• !Sync: Cell, RefCell, Rc (UnsafeCell + generic NaCInv γt.naPool)<br/>• Sync: AtomicI32, Mutex (UnsafeCell + cross-thread cinv + ofAtomic)"]
    ForkScope["Fork/Join & Scoped Threads (Stmt.fork, Expr.threadRoot)<br/>Monomorphized non-escaping RefCell/Mutex/Scope combinators"]
  end

  subgraph L3["Layer 3 (Phase-1 Core): Thread-Local Authority, NaCInv, & Unified SpecE"]
    Thread["6-Line Library-Agnostic LLBCThread γt<br/>γt.locName ↪●MAP Ω ∗ ownStateCells γt Ω ∗ NonAtomicInvariant.own γt.naPool ⊤"]
    LWP["LTWP γt / LWP γt / LUpd γt + Generic NaCInv + Single SpecE Effect<br/>Zero na_own masks on safe specs; zero custom per-library Effect types!"]
  end

  subgraph L2["Layer 2 (Phase-1 Core): VerusBelt UnsafeCell, Address-Free Open ADTs, & Send/Sync"]
    UC["Core UnsafeCell<T> (CellId + UnsafeCellPerm γt cid v + 2-state swap P_pcell)<br/>Open SemAdtEnv: address-free adtOwn γt mv aux vs & address-indexed adtShr γt q a"]
    SendSync["RustBelt Semantic Send & Sync (Zero ThreadIds in Val, Zero ValPinnedTo!)<br/>Send := own γt ⊢ own γt' | Sync := shr γt ⊢ shr γt' | plain |={E}=> share/unshare"]
  end

  subgraph L1["Layer 1 (Phase-1 Core): Race-Detecting Non-Atomic Target Machine (PL.Iris)"]
    PLNA["2-step load_na / store_na + per-cell AccessState in PL/Iris/Syntax.lean<br/>Discrete NaHeapView (Csum + DFrac + NatAdd) + 1-step atomics"]
  end

  L4 --> L3 --> L2 --> L1
```

### Summary of the Four Conceptual Pillars

1. **Layer 1 (`PL.Iris` Non-Atomic Memory `a ↦na{dq} c` via Discrete `NaHeapView`)**:
   Ordinary `PL.Iris` loads and stores become **2-step race-detecting operations** (`beginLoadS` → `endLoadS`, `beginStoreS` → `endStoreS`). Concurrent read-write or write-write races get physically stuck (`adequate .NotStuck` proves true data-race freedom), and **no Iris invariant `inv N P` can ever be opened across a non-atomic access**. Backed by a discrete `View` (`IsViewRelDiscrete`) over `Csum (Excl (DiscreteO Unit)) (DFrac × NatAdd × Agree (DiscreteO Cell))`, `a ↦na{dq} c` is `Timeless`, preserves **100% of the existing `PL.Iris` `DFrac` API** (`Fractional`, `Agree`, `.discard` persistence), and supports 1-step atomics (`atomicLoad`, `atomicStore`, `cas`) on the exact same `a ↦na{.own 1} c` resource.

2. **Layer 2 (`UnsafeCell<T>`, Syntactically Address-Free Open `SemAdtEnv`, and RustBelt `Send`/`Sync`)**:
   - **Why `Freeze` types forbid interior mutation automatically**: When `LLBC#` creates `&'a T` (`OwnValLoanFrac`), `.loanShr ℓ x` retains `q_keep > 0` and hands strictly `q_out < 1` (`q_keep + q_out = 1`) to `&'a T`. On `Freeze` types, `shrValCells` holds `a ↦na_slice{.own q_out} vs` with `q_out < 1`, whereas `beginStoreS` and 1-step atomics require `.own 1` — so mutating through `&T` on a `Freeze` type is impossible even in unsafe `PL` code.
   - **VerusBelt-style `UnsafeCell<T>` (`Ty.unsafeCell τ`) as the sole core-language `!Freeze` primitive**: `#[repr(transparent)]` (`sizeof = τ.sizeof`, `!Copy`, `!Freeze`, `!Sync`, `isSend = τ.isSend`). Following VerusBelt (`pcell_ty` / `CellId` / `cell_points_to_ty`), its pure `DataVal` is a move-stable logical identifier **`cid : CellId`**, paired in Iris with address-free **`UnsafeCellPerm γt cid v`** and a 2-state cancellable physical swap invariant **`P_pcell`** at `&'a UnsafeCell<T>` supporting 0-step multi-step non-atomic checkout/checkin, 1-step atomic access, and 0-step cancellation.
   - **Open Nominal Wrapper Types (`Ty.adt`) with Syntactically Address-Free `adtOwn`**: Core `LLBC` hardcodes **zero** library types (`List`, `Vec`, `Cell`, `RefCell`, `Rc`, `Atomic`, `Mutex`, `JoinHandle` all move to external library modules!). An opaque wrapper specifies `(name, typeArgs, szMinusOne, model : ModelTy, flags)` (needing **no** `LLBC.Ty` representation!), and its semantic interpretation supplies **`adtOwn (γt : ThreadId) mv aux (vs : PL.PLVal) : IProp GF`** (**syntactically taking `vs : PL.PLVal` with no `a : PL.Addr` argument**, making stack `move` a 1-line `rfl`!) and **`adtShr (γt : ThreadId) (q : Qp) (a : PL.Addr) mv aux : IProp GF`**, bridged by **plain `|={E}=>` `shareValCells` / `unshareValCells`**.
   - **RustBelt Semantic `Send` and `Sync` (Zero `ValPinnedTo`!)**: `LLBC.Val` contains **zero `ThreadId`s**; `γt : ThreadId` is an argument of `ownVal γt v vs` (`ownValCells γt a v`) and `shrValCells γt q a u`. Intra-thread rules match at `γt` by `rfl`, while **`Send` IS thread-ID independence of `ownVal` (`ownVal γt v vs ⊢ ownVal γt' v vs`)** and **`Sync` IS thread-ID independence of `shrValCells` (`shrValCells γt q a u ⊢ shrValCells γt' q a u`)**.

3. **Layer 3 (6-Line `LLBCThread γt`, Generic `NaCInv`, `LTWP`/`LWP`, and Unified `SpecE`)**:
   - Each thread `γt` linearly owns `LLBCThread γt := ∃ Ω, ⌜...⌝ ∗ (γt.locName ↪●MAP Ω) ∗ ownStateCells γt Ω ∗ NonAtomicInvariant.own γt.naPool ⊤` (using `iris-lean`'s existing `NaInvariants.lean`), living **exclusively inside `LTWP γt`, `LWP γt`, and `LUpd γt`**.
   - A single generic **Thread-Pinned Cancellable Non-Atomic Invariant `NaCInv` (`na_cinv γt.naPool N γ P`)** swaps `P` out in 0 steps around multi-step non-atomic `PL` code (restoring `NonAtomicInvariant.own γt.naPool ⊤` before returning or calling safe callbacks, so **safe `LLBC` specs carry zero `na_own` masks**!) and cancels at `q = 1` as a **plain `|={E}=>` without touching `LLBCThread γt`**.
   - A single domain-routed first-order **`SpecE : Effect.{0}`** (`MagicSpecs.ofDomains`) replaces all ad-hoc per-library `Effect` types (`CellE`, `RefCellE`, `MutexE`, etc.) so all safe and unsafe modules compose in one `ITree` monad.

4. **Layer 4 (Safe Abstractions Built on `UnsafeCell<T>` by Different Means + Concurrency)**:
   Library modules build safe abstractions on top of `UnsafeCell<T>` and raw pointers without touching core `LLBC` or `LLBC#`: `IntList`/`IntVec`/`JoinHandle` via fractional `↦na`; `Cell`/`RefCell`/`Rc` via `UnsafeCell` + `NaCInv` (`!Sync`); `AtomicI32`/`Mutex` via `UnsafeCell` + cross-thread `cinv` + `MagicSpecs.ofAtomic` (`unsafe impl Sync`); plus `spawn` and `thread::scope` via `Stmt.fork` / `Expr.threadRoot`.

---

## 4. Layer 1 in Detail: Race-Detecting Non-Atomic Memory in `PL.Iris`

### 4.1 Module Placement & 2-Step Non-Atomic Operational Semantics

First, to allow `LLBC.Val` in Layer 2 to carry `vs : PL.PLVal` directly without cyclic imports (`PL/Syntax.lean` currently imports `LLBC/Syntax.lean` solely for `ScopedVar`), we extract the 25-line leaf definitions `BlockId`, `Offset`, `Addr`, `PL.Lit`, `Cell`, and `PLVal := List Cell` into **`LeanDev/PL/Cell.lean`** (imported by both `LLBC/Syntax.lean` and `PL/Syntax.lean`, re-exported as `abbrev`s in `LeanDev.PL` so zero existing `PL` callers change).

Second, to keep `PL.Mem` (`LeanDev/PL/Syntax.lean:240`) untouched, `PosNat := { n : Nat // 0 < n }`, `AccessState`, `MemCell`, and `RtMem := MemF (List MemCell)` (with `eraseAccessState : RtMem → PL.Mem`) live directly in **`LeanDev/PL/Iris/Syntax.lean`** (`RtState.heap : RtMem`), with empty-heap initializers across `PL/Iris/{GhostState,WeakestPre}.lean`, `LLBC/Iris/WeakestPre.lean`, `LLBCSharp/IrisWP/FnSound.lean`, `Adequacy.lean`, and `LinkedProg.lean` using `(∅ : PL.Iris.RtMem)`:

```lean
abbrev PosNat := { n : Nat // 0 < n }

inductive AccessState where
  | idle                   -- 0 active readers, 0 active writers
  | reading (n : PosNat)   -- n ≥ 1 concurrent non-atomic readers active on this cell
  | writing                -- 1 exclusive non-atomic writer active on this cell

structure MemCell where
  val   : Cell
  state : AccessState := .idle
```

*(Freshly allocated blocks in `initCallFrame` and `allocDynS` initialize all cells with `state := .idle`; `freeS` and `popCallFrame` require all cells in the deallocated block to have `state = .idle`, so freeing memory while another thread is mid-read or mid-write is stuck = UB.)*

In `LeanDev/PL/Iris/Semantics.lean`, ordinary `Expr.load` and `Expr.store` split into **two physical `HeadStep`s** via intermediate runtime expressions `Expr.endLoad (a : Addr) (sz : Nat)` and `Expr.endStore (a : Addr) (v : PLVal)` (with **no** `EctxItem` descending into `endLoad` or `endStore`):

1. **Non-Atomic Slice Read (`Expr.load (.val (.val [.ptr a])) sz`)**:
   - **`HeadStep.beginLoadS`**: Requires `Mem.get? σ.heap a.blockId = some blk`, `0 ≤ a.offset`, `a.offset + sz ≤ blk.length`, and **for each `i ∈ [0, sz)` independently, `blk[a.offset + i].state ≠ .writing`**, incrementing that cell's reader count (`idle ↦ reading ⟨1, _⟩`, `reading n_i ↦ reading ⟨n_i.val + 1, _⟩`). Steps to `Expr.endLoad a sz`. *(At `sz = 0`, checks block existence and `0 ≤ a.offset ≤ blk.length` while modifying zero cells, supporting `twp_load_with_size`; likewise `outputS` in `PL/Iris/Semantics.lean:129` checks block existence and `0 ≤ a.offset ≤ blk.length` without touching `AccessState`.)*
   - **`HeadStep.endLoadS`**: From `Expr.endLoad a sz`, requires `Mem.get? σ.heap a.blockId = some blk`, `0 ≤ a.offset`, `a.offset + sz ≤ blk.length`, and **for each cell `i ∈ [0, sz)` independently, `∃ n_i : PosNat, blk[a.offset + i].state = .reading n_i`**, decrementing each cell's `n_i` independently (`reading ⟨1, _⟩ ↦ idle`, `reading ⟨k + 2, _⟩ ↦ reading ⟨k + 1, _⟩`), reading `vs`, and stepping to `.val (.val vs)`. *(Quantifying `n_i` per cell ensures overlapping fractional reads of unequal slice widths never deadlock!)*

2. **Non-Atomic Slice Write (`Expr.store (.val (.val [.ptr a])) (.val (.val v))`)**:
   - **`HeadStep.beginStoreS`**: Requires `v ≠ []`, `Mem.get? σ.heap a.blockId = some blk`, `0 ≤ a.offset`, `a.offset + v.length ≤ blk.length`, and **every cell `i ∈ [0, v.length)` to have `state = .idle`**. Sets every cell's `state := .writing` and steps to `Expr.endStore a v`.
   - **`HeadStep.endStoreS`**: From `Expr.endStore a v`, requires every cell `i ∈ [0, v.length)` to have `state = .writing`, writes `v[i]` with `state := .idle`, and steps to `.val .unit`.

3. **Explicit 1-Step Atomic Primitives (Phase-2 Extension in `PL.Stmt` / `PL.Iris.Expr`)**:
   Single-cell `atomicLoad`, `atomicStore`, and `cas` require `mc.state = .idle` and complete in **1 single `HeadStep`** (`state = .idle → state = .idle`), retaining `Language.Atomic` and operating directly on `a ↦na{.own 1} c` inside `cinv`.

### 4.2 Proof That No Iris Invariant Can Hide Unsynchronized Non-Atomic Accesses

Suppose two threads attempt to share a non-atomic cell `a` via an Iris invariant `inv N R` without synchronization:
- `Expr.load (.val (.val [.ptr a])) 1` steps to `Expr.endLoad a 1` (`toVal = none`), so `Language.Atomic` fails; `inv_acc` cannot span both steps.
- Even a disjunctive invariant `R := (a ↦na{.own 1} c) ∨ writeActive a` fails: a second thread opening `inv N R` at `beginStoreS` cannot prove `Reducible` in the `writeActive a` branch (`σ(a).state = .writing`), and the first thread opening `inv N R` at `endStoreS` cannot prove `Reducible` in the `a ↦na{.own 1} c` branch (`σ(a).state = .idle`).

### 4.3 Exact Discrete `NaHeapView` CMRA Construction (`Timeless` + Full `DFrac` API)

We define a discrete UCMRA `NatAdd` (`structure NatAdd where val : Nat`, `op x y := ⟨x.val + y.val⟩`, `pcore _ := some ⟨0⟩`, `Valid _ := True`, `unit := ⟨0⟩`, `CoreId ⟨0⟩`) and construct `CellFrag` via `Iris.Algebra.Csum` inside `Iris.Algebra.View`:

```lean
abbrev CellFrag : Type :=
  Csum (Excl (DiscreteO Unit)) (DFrac × NatAdd × Agree (DiscreteO Cell))

def NaHeapR (_n : Nat) (m : AddrMapF MemCell) (f : AddrMapF CellFrag) : Prop :=
  ∀ (a : Addr) (fv : CellFrag), get? f a = some fv →
    ∃ (mc : MemCell) (c_rem : Option CellFrag),
      get? m a = some mc ∧
      let f_full := fv •? c_rem
      ✓ f_full ∧
      match mc.state with
      | .writing   => f_full = .inl (Excl.excl ⟨()⟩)
      | .idle      => ∃ dq_t, f_full = .inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩)
      | .reading k => ∃ dq_t, f_full = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc.val⟩)
```

- **`IsViewRelDiscrete NaHeapR`**: Yields `Timeless` `a ↦na{dq} c` (`View.Frag (singleton a (.inr (dq, ⟨0⟩, toAgree ⟨c⟩)))`), `readActive a dq c` (`⟨1⟩`), and `writeActive a` (`.inl (Excl.excl ⟨()⟩)`), with `pcore (.own q) = none` and `Persistent (a ↦na{.discard} c)`.
- **2-step updates, `twp_load_het`, & `twp_output_of_cell`**: Sequenced via `twp.lift_base_step` (`TotalEctxLifting.lean:30`) + `twp.lift_atomic_base_step_no_fork` (`TotalEctxLifting.lean:89`) and lifted to `wp_load`/`wp_store` via `twp.wp_step` (`TotalWeakestPre.lean:491`), `PL/Iris/WeakestPre.lean` preserves its existing API verbatim and adds heterogeneous `pointsToSliceHet a (dcs : List (DFrac × Cell))` (`twp_load_het`) plus `twp_output_of_cell` (proving 1-step `outputS` bounds from any `a ↦na{dq} c` without `bi ↦sz`).

---

## 5. Layer 2 in Detail: VerusBelt `UnsafeCell<T>`, Address-Free Open `SemAdtEnv`, & RustBelt `Send`/`Sync`

### 5.1 Mask-Free Persistent Loan Addresses (`ℓ ↦addr a`)

In `iris-lean`, `GName` is definitionally `Nat` (`Iris/Algebra/IProp.lean:47`: `abbrev GName := Nat`), matching `LLBC.Loan := Nat`. **We delete `ownAddrMap m_addr` completely**, include `LoanAddrF := constOF (Agree (DiscreteO PL.Addr))` (`[ElemG GF LoanAddrF]`) in `LLBCGpreS`, and define `ℓ ↦addr a := iOwn (E := LLBCGpreS.loanAddrElem) ℓ (toAgree ⟨a⟩)`. By `iOwn_alloc`, `⊢ |==> ∃ ℓ : Loan, (ℓ ↦addr a)` mints fresh persistent loan addresses at `E = ∅`.
- Moving `HasValConcretizes : LLBC.Val → PL.PLVal → IProp GF` down into `LLBC/Iris/GhostState.lean` makes stack-move decomposition completely `addrof`-free across `GhostState.lean` and `LinkedProg.lean`, while borrow-free return values at closed adequacy (`PLCallPostPlain` in `Adequacy.lean:51`) use pure `PlainValConcretizes : LLBC.Val → PL.PLVal → Prop`, bridged by `OwnPlainValTy τ v hv → (HasValConcretizes v vs ⊣⊢ ⌜PlainValConcretizes v vs⌝)` (where pure closed return types exclude `UnsafeCell` / impure handles or match their concrete cell slice).

### 5.2 Pure Syntax (`UnsafeCell<T>` + Open `AdtSpec`), Non-Mutual `Val` & `LLBCSharp.Ty`, & `DataVal` Codecs

1. **`LLBC/Syntax.lean` (Zero Hardcoded Library Types, Zero `ThreadId`s in `Val`, Non-Mutual `Val`)**:
   - `abbrev CellId := Nat`, `abbrev AdtName := String`, compositional logical host model shapes `ModelTy` (`nat | int | bool | unit | prod (a b : ModelTy) | sum (a b : ModelTy) | list (a : ModelTy)`), non-nested `ModelVal` (`nat | int | bool | unit | prod | inl | inr | listNil | listCons` — deriving `DecidableEq, Repr, Inhabited` natively!), and `AdtFlags` (`isFreeze isSend isSync : Bool`).
   - `LLBC.Ty`, `LLBC.AdtSpec`, and `LLBC.TyList` form a pure `mutual inductive` (with leaf `@[induction_eliminator]` registered on `LLBC.Ty`):
     ```lean
     mutual
     inductive TyList where
       | nil | cons (hd : Ty) (tl : TyList)
       deriving DecidableEq, Repr, Inhabited

     inductive AdtSpec where
       | mk (name : AdtName) (typeArgs : TyList) (szMinusOne : Nat) (model : ModelTy) (flags : AdtFlags)
       deriving DecidableEq, Repr, Inhabited

     inductive Ty where
       | bool | int | unit
       | pair (τ₀ τ₁ : Ty) | sum (τ₀ τ₁ : Ty)
       | ref (ρ : RegionVar) (τ : Ty) | refMut (ρ : RegionVar) (τ : Ty)
       | rawPtr (τ : Ty)
       | unsafeCell (τ : Ty)
       | adt (spec : AdtSpec)
       deriving DecidableEq, Repr, Inhabited
     end
     ```
     - **`Ty.sizeof`**: `unsafeCell τ => τ.sizeof`; `adt (.mk _ _ szMinusOne _ _) => szMinusOne + 1` (guaranteeing `1 ≤ τ.sizeof` unconditionally with zero embedded `Prop` proofs, so `DecidableEq, Repr, Inhabited, Lean.ToExpr` derive effortlessly!).
     - **Traits on `Ty`**:
       - `isCopy`: `false` on `refMut`, `unsafeCell`, and `adt`.
       - `isFreeze`: `false` on `unsafeCell`; `flags.isFreeze` on `adt`; `true` on `bool | int | unit | ref | refMut | rawPtr`; conjunction on `pair | sum`.
       - `isSend`: `bool | int | unit => true`; `rawPtr _ => false`; `pair | sum => conjunction`; `refMut _ τ => τ.isSend`; **`ref _ τ => τ.isSync`**; **`unsafeCell τ => τ.isSend`**; `adt s => s.flags.isSend`.
       - `isSync`: `bool | int | unit => true`; `rawPtr _ => false`; `pair | sum => conjunction`; `refMut _ τ => τ.isSync`; **`ref _ τ => τ.isSync`**; **`unsafeCell _ => Bool.false` (`!Sync`)**; `adt s => s.flags.isSync`.
   - **`LLBCSharp.Ty` (`LLBCSharp/Basic/Syntax.lean`) stays a plain non-mutual `inductive`**:
     Because every type argument in `AdtSpec` is `'static` (`hasBorrows = Bool.false`), `LLBCSharp.Ty` reuses `LLBC.AdtSpec` directly as a leaf (`| adt (s : LLBC.AdtSpec)`, replacing `| extern (e : LLBC.ExternTy)`) alongside `| unsafeCell (τ : Ty)` (`tyNoNestedRef (.unsafeCell τ) := !τ.hasBorrows`, `hasBorrows := τ.hasBorrows`, `containsRegion ρ := τ.containsRegion ρ`, `isCopy := false`). Every existing `induction τ` across `LLBCSharp/` continues to use standard non-mutual Lean induction!
   - **`LLBC.Val` (`LLBC/Syntax.lean`) stays a plain non-mutual `inductive` (carrying `vs : PL.PLVal` on owned `.unsafeCell` and `.adt`, and zero `ThreadId`s!)**:
     - Owned variants: `| unsafeCell (τ : Ty) (cid : CellId) (vs : PL.PLVal)` and `| adt (s : AdtSpec) (mv aux : ModelVal) (vs : PL.PLVal)`.
     - Shared-only variants: `| unsafeCellShr (τ : Ty) (cid : CellId) (γ_sh : Nat)` and `| adtShr (s : AdtSpec) (mv aux : ModelVal)`.
     - `Val.sizeof`: `unsafeCell τ _ _ | unsafeCellShr τ _ _ => τ.sizeof`; `adt s _ _ _ | adtShr s _ _ => s.sizeof`.

2. **Pure `DataTy` / `DataVal` Codecs, `#compile_llbc`, & Split `OwnPlainValTy` / `ShrPlainValTy` (`LLBC/DataVal.lean`, `LLBCSharp/Basic/DataVal.lean`, `Elab/CompileLLBC.lean`)**:
   - `DataTy` replaces `.extern` with `| cellId` and `| adt (name : AdtName) (model : ModelTy)` (`eraseTyData (.unsafeCell _) := .cellId`, `eraseTyData (.adt s) := .adt s.name s.model`).
   - `DataVal` replaces `.extern` with `| cellId (cid : CellId)` and `| adt (name : AdtName) (mv : ModelVal)` (`DataValHasTy (.adt n' mv) (.adt n m) ↔ n' = n ∧ ModelValHasTy mv m`).
   - **`@[reducible] def eraseDataTy`**: `.cellId => CellId` (`Nat`), `.adt _ m => m.LeanTy` (reducing definitionally to `List Int` for `.list .int`, `Nat` for `.nat`, `Nat × Nat` for `.prod .nat .nat`, etc.!). Checking `name == name'` in `ofDataValD` preserves exact codec bijections (`ofDataVal_toDataVal`, `ofDataVal_eq_some_iff`, `exists_of_dataValHasTy`) once and for all across **all** current and future library ADTs, and `#compile_llbc` (`CompileLLBC.lean`) needs only one generic `toDataVal_adt_eq` / `toDataVal_unsafeCell_eq` rule (`matchDataValCases` updated to `.cellId` / `.adt`).
   - **Pure non-mutual `OwnPlainValTy` & `ShrPlainValTy`** (defined in `LLBC/DataVal.lean` as `OwnPlainValTyLLBC` / `ShrPlainValTyLLBC` and lifted via `toLLBCTy` in `OwnVal.lean`):
     - `OwnPlainValTy (.unsafeCell τ) (.unsafeCell τ' cid vs) (.cellId cid)` iff `τ' = toLLBCTy τ ∧ vs.length = τ.sizeof` (`False` on `.unsafeCellShr`).
     - `ShrPlainValTy (.unsafeCell τ) (.unsafeCellShr τ' cid γ_sh) (.cellId cid)` iff `τ' = toLLBCTy τ` (`False` on `.unsafeCell`).
     - `OwnPlainValTy (.adt s) (.adt s' mv ownAux vs) (.adt n mv')` iff `s' = s ∧ n = s.name ∧ mv' = mv ∧ ModelValHasTy mv s.model ∧ vs.length = s.sizeof` (`False` on `.adtShr`).
     - `ShrPlainValTy (.adt s) (.adtShr s' mv shrAux) (.adt n mv')` iff `s' = s ∧ n = s.name ∧ mv' = mv ∧ ModelValHasTy mv s.model` (`False` on `.adt`).
     - **`ShareRel v_own u_shr`**: Structural on `pair`/`sum`/`borrowMut`, identity on `lit`/`bot`/`rawPtr`/`borrowShr`/`borrowRes`/`loanMut`/`loanShr`, pairs `.unsafeCell τ cid vs` (`vs.length = τ.sizeof`) ↔ `.unsafeCellShr τ cid γ_sh` and `.adt s mv ownAux vs` (`vs.length = s.sizeof`) ↔ `.adtShr s mv shrAux` (**same `(s, mv)`!**), giving `ShareRel v_own u_shr → (OwnPlainValTy τ v_own hv ↔ ShrPlainValTy τ u_shr hv)` immediately!

### 5.3 VerusBelt `UnsafeCell<T>` (`PCellF`), Syntactically Address-Free `SemAdtEnv`, & RustBelt `Send`/`Sync`

1. **Syntactically Address-Free `ownVal` vs. Stack-Tree `ownValCells` (`LLBC/Iris/GhostState.lean`)**:
   - `HasValConcretizes : Val → PL.PLVal → IProp GF` (`[Persistent, Timeless]`) is completely `SemAdtEnv`-independent: on `.unsafeCell τ cid vs, vs'` it is `⌜vs' = vs ∧ vs.length = τ.sizeof⌝`, and on `.adt s mv aux vs, vs'` it is `⌜vs' = vs ∧ vs.length = s.sizeof⌝` (`False` on `*Shr` / loans).
   - Every opaque wrapper type in `SemAdtEnv GF` defines **`adtOwn : ThreadId → ModelVal → ModelVal → PL.PLVal → IProp GF` (`[Timeless]`, taking `vs : PL.PLVal` with ZERO `a : PL.Addr` argument!)** and **`adtShr : ThreadId → Qp → PL.Addr → ModelVal → ModelVal → IProp GF` (`[Fractional]`)**.
   - In `ownValCellsNoAddr γt v` and `ownValCells γt a v`:
     - `.adt s mv aux vs`: `ownValCellsNoAddr` is `⌜vs.length = s.sizeof⌝ ∗ adtOwn γt mv aux vs`, and `ownValCells γt a` is `⌜vs.length = s.sizeof⌝ ∗ (a ↦na_slice vs) ∗ adtOwn γt mv aux vs` (matching `.unsafeCell`, so `ownValCells` unconditionally entails `⌜vs.length = s.sizeof⌝`!).
     - Defining RustBelt's address-free value predicate **`ownVal γt v vs := HasValConcretizes v vs ∗ ownValCellsNoAddr γt v`** (`[Timeless]`), any outer-loan-free value (`v.hasOuterLoan = false`) satisfies **`ownValCells γt a v ⊣⊢ ∃ vs, (a ↦na_slice vs) ∗ ownVal γt v vs`** (and **`ℓ ↦mut[γt] v := ∃ a, (ℓ ↦addr a) ∗ ownValCells γt a v ⊣⊢ ∃ a vs, (ℓ ↦addr a) ∗ (a ↦na_slice vs) ∗ ownVal γt v vs`**), while `valCells_split_concretizes` and `valCells_join_concretizes` on `.unsafeCell` and `.adt` hold **with zero per-library move proofs**!

2. **VerusBelt `UnsafeCell<T>` (`PCellF`, `UnsafeCellPerm`, & 2-State Physical Swap `P_pcell`)**:
   - Bundled in `LLBCBaseGpreS` / `LLBCBaseGS` as a single product UCMRA functor `PCellF := ProdOF (ExclAuth.ExclAuthURF (constOF (Option (DiscreteO PL.PLVal)))) (constOF (Option (Prod Qp (Agree (DiscreteO Qp)))))` (`[ElemG GF PCellF]`, using `iris-lean`'s `ExclAuth.ExclAuthURF` and **`Qp` (`Frac`), which has `[Exclusive (1 : Qp)]` in `Iris/Algebra/Frac.lean:166`**, *not* `DFrac`, so full `1 : Qp` updates `(1, toAgree q_old) ~~> (1.half + 1.half, toAgree q_new)` exclusively!).
   - Tokens at `cid : GName`: `pcellAuth cid (st : Option PL.PLVal)`, `pcellFrag cid st`, and `pcellPark cid (q_f q_p : Qp)`.
   - **Address-free cell permission (`cell_points_to_ty` in VerusBelt)**:
     Parameterized over any `I_T : SemTyInterp GF` as `UnsafeCellPermSem I_T γt cid v := ∃ vs, pcellFrag cid (some vs) ∗ I_T.own γt v vs` (and post-bridge `UnsafeCellPerm γt cid v := ∃ vs, pcellFrag cid (some vs) ∗ ownVal γt v vs`, `[Timeless]`, address-free, satisfying `UnsafeCellPerm_send : τ.isSend = true → OwnPlainValTyLLBC τ v hv → (UnsafeCellPerm γt cid v ⊢ UnsafeCellPerm γt' cid v)`!).
   - **Owned `UnsafeCell<T>`**: `ownValCellsNoAddr _γt (.unsafeCell τ cid vs) := ⌜vs.length = τ.sizeof⌝ ∗ pcellAuth cid (some vs) ∗ (∃ q_idle, pcellPark cid 1 q_idle)` (`ownValCells _γt a` adds `(a ↦na_slice vs)`; `False` on `.unsafeCellShr`).
   - **Shared `&'a UnsafeCell<T>`**: `shrValCells _γt q a (.unsafeCellShr τ cid γ_sh) := CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) ∗ CancelableInvariant.own γ_sh q` (`False` on `.unsafeCell`), where `pcellN := syncN .@ "pcell"` and `Timeless` $P_{\mathsf{pcell}}$ is:
     $$P_{\mathsf{pcell}}(a, \tau, \mathit{cid}, \gamma_{\mathsf{sh}}) \;\triangleq\; \bigl(\exists \mathit{vs}\;q_{\mathsf{idle}},\; \ulcorner |\mathit{vs}| = \tau.\mathsf{sizeof} \urcorner \ast (a \mapsto_{\mathsf{na}}^1 \mathit{vs}) \ast \mathsf{pcellAuth}\;\mathit{cid}\;(\mathsf{some}\;\mathit{vs}) \ast \mathsf{pcellPark}\;\mathit{cid}\;1\;q_{\mathsf{idle}}\bigr) \;\lor\; \bigl(\exists q_p,\; \mathsf{pcellAuth}\;\mathit{cid}\;\mathsf{none} \ast \mathsf{cinv.own}\;\gamma_{\mathsf{sh}}\;q_p \ast \mathsf{pcellPark}\;\mathit{cid}\;1.\mathsf{half}\;q_p\bigr)$$
     - **0-step multi-step checkout/checkin (`pcell_checkout` / `pcell_checkin`, `↑(pcellN .@ cid) ⊆ E`)**: Given `&'a UnsafeCell<T>` (`cinv ∗ cinv.own γ_sh q`) + `UnsafeCellPerm γt cid v`, opens `cinv`, refutes Right (`some vs ≠ none`), unifies `vs`, updates `some vs ↦ none` and `pcellPark cid 1 q_idle ~~> pcellPark cid 1.half q.half ∗ pcellPark cid 1.half q.half`, **closes `cinv` in Right immediately (`→ E`)**, and hands out **`(a ↦na_slice{.own 1} vs) ∗ ownVal γt v vs`** outside all invariants for arbitrary 2-step `load_na`/`store_na` or `&'0 mut T` callbacks; `pcell_checkin` reverses `none ↦ some vs'` and restores `pcellPark cid 1 q.half` + `UnsafeCellPerm γt cid v'` + `cinv.own γ_sh q`.
     - **1-step atomic accessor (`pcell_atomic_acc`)**: Given `&'a UnsafeCell<T>` (`cinv ∗ cinv.own γ_sh q`) + `UnsafeCellPerm _ cid v`, opens `cinv` (`E → E \ ↑(pcellN .@ cid)`) around 1-step `atomicLoad`/`atomicStore`/`cas` on `a ↦na_cell c` in Left disjunct and closes in Left.
     - **Unsharing (`q = 1`, `↑syncN ⊆ E`)**: `CancelableInvariant.acc_strong` at `p = 1` refutes Right (`1 + q_p > 1`), strips `▷` via `[Timeless]`, and returns `∃ vs', ⌜vs'.length = τ.sizeof⌝ ∗ (a ↦na_slice vs') ∗ pcellAuth cid (some vs') ∗ (∃ q_idle, pcellPark cid 1 q_idle)` (**matching `ownValCells _γt a (.unsafeCell τ cid vs')` unconditionally even on `.ignored (.unsafeCell τ)`!**).

3. **Stratified `LLBCBaseGS` / `LLBCGS`, Open `SemAdtEnv GF`, & Cycle-Free `evalTySem`**:
   - To avoid any circularity between `[LLBCGS]` and `SemAdtEnv`, ghost state splits into **`LLBCBaseGS hlc GF`** (`PLGS` + `LoanAddrF` + `PCellF` + `NaInvG` + `NaCInvG` + `CInvG`, without `adtEnv`) and **`LLBCGS hlc GF extends LLBCBaseGS hlc GF`** (adding `adtEnv : SemAdtEnv GF` + `adtEnv_wf : WellFormedSemAdtEnv adtEnv`, defaulting to `SemAdtEnv.empty` for pure safe `LLBC` programs and instantiated with `lp.adtEnv` in `LinkedProg`).
   - Under `[LLBCBaseGS hlc GF]`, `SemTyInterp GF` packages `(own, shr, share, unshare)`. `SemAdtEnv GF` maps `(s : AdtSpec) → List (LLBC.Ty × SemTyInterp GF) → SemAdtEntry GF s` (mapping any malformed arity/flag mismatch to `adtOwn := False, adtShr := False`), evaluated by mutual structural recursion `evalTyListSem` / `evalTySem` on `TyList / AdtSpec / Ty` *before* `ownValCells` and `shrValCells` are defined, so library `SemAdtEntry`s use `I_T : SemTyInterp GF` (`UnsafeCellPermSem I_T`, `I_T.shr`, `I_T.share`, `I_T.unshare`) directly! Once `ownValCells` and `shrValCells` are defined over `[LLBCGS hlc GF]`, structural induction on `OwnPlainValTyLLBC` / `ShrPlainValTyLLBC` proves `(evalTySem adtEnv τ).own γt v vs ⊣⊢ ownVal γt v vs` and `(evalTySem adtEnv τ).shr γt q a u ⊣⊢ shrValCells γt q a u`.
   - Each `SemAdtEntry GF s` provides **`[Timeless (adtOwn ...)]` (unconditionally for ALL ADTs, including `Rc<T>` and `JoinHandle<T>`!)**, `[Fractional (fun q => adtShr γt q a mv aux)]`, **plain-`fupd` sharing/unsharing** (requiring only `vs.length = s.sizeof` from `ownValCellsNoAddr` on `share`, so `.ignored (.adt s)` in `OwnValLoanFrac` works directly):
     - `share : vs.length = s.sizeof → (a ↦na_slice vs) ∗ adtOwn γt mv ownAux vs ={E}=∗ ∃ shrAux, adtShr γt 1 a mv shrAux` (for **any `E`**, allocating self-referential invariants via `CancelableInvariant.alloc_strong` / `NaCInv.alloc_strong`!),
     - `unshare : ↑syncN ⊆ E → adtShr γt 1 a mv shrAux ={E}=∗ ∃ ownAux' vs', ⌜vs'.length = s.sizeof⌝ ∗ (a ↦na_slice vs') ∗ adtOwn γt mv ownAux' vs'` (preserving `mv`!),
     and **RustBelt `Send` / `Sync` soundness obligations** (given IH `IsSemSend` / `IsSemSync` on `s.typeArgs`):
     - `hSend : s.flags.isSend = true → ∀ mv aux vs γt γt', ModelValHasTy mv s.model → (adtOwn γt mv aux vs ⊢ adtOwn γt' mv aux vs)`,
     - `hSync : s.flags.isSync = true → ∀ mv aux q a γt γt', ModelValHasTy mv s.model → (adtShr γt q a mv aux ⊢ adtShr γt' q a mv aux)`.
   - **Global RustBelt `Send` & `Sync` Theorems**:
     - `ownVal_send : τ.isSend = true → OwnPlainValTyLLBC τ v hv → (ownVal γt v vs ⊢ ownVal γt' v vs)` (inducing `ownValCells_send` and `ℓ ↦mut[γt] v ⊢ ℓ ↦mut[γt'] v`).
     - `shrValCells_sync : τ.isSync = true → ShrPlainValTyLLBC τ u hv → (shrValCells γt q a u ⊢ shrValCells γt' q a u)` (inducing `(ℓ ↦shr[γt]{q} u) ⊢ (ℓ ↦shr[γt']{q} u)`).
     - `tyMatchesLLBC_send` & `shrTokMatch_send`: for any call/worker parameter `(τ_p, v_llbc, hv)` with `τ_p.isSend = true`, `TyMatchesLLBC` shifts all owned and `&mut` leaves via `ownVal_send` and all `&'r τ_in` leaves (`(.ref r τ_in).isSend = τ_in.isSync`!) via `shrValCells_sync`!

---

## 6. Layer 3 in Detail: 6-Line `LLBCThread γt`, Generic `NaCInv`, `LTWP`/`LWP`, & Unified `SpecE`

### 6.1 Generic Single-Functor `NaCInv` & Library-Agnostic `LLBCThread γt`

1. **Single-Functor Thread-Pinned Cancellable Non-Atomic Invariant (`NaCInv` in `LLBC/Iris/NaCInv.lean`)**:
   Built over `iris-lean`'s existing `[NaInvG GF]` (`Iris/Instances/Lib/NaInvariants.lean`) plus one single product functor `NaCInvF := ProdOF (constOF (Option (Excl Unit))) (ProdOF (constOF (Option DFrac)) (constOF (Option (Prod Qp (Agree (DiscreteO Qp))))))` (`[ElemG GF NaCInvF]`, again using **`Qp` (`Exclusive 1`)** for `park`!):
   ```lean
   @[reducible]
   def openState (p : NaInvPoolName) (i : Pos) (γ : GName) : IProp GF :=
     iprop(∃ q_p : Qp, NonAtomicInvariant.own p {i} ∗ excl γ ∗ own γ q_p ∗ park γ (1 : Qp).half q_p)

   def na_cinv (p : NaInvPoolName) (N : Namespace) (γ : GName) (P : IProp GF) : IProp GF :=
     iprop(∃ i : Pos, ⌜i ∈ (↑N : CoPset)⌝ ∗
       inv N iprop(
         (P ∗ excl γ ∗ (∃ q_idle, park γ 1 q_idle) ∗ naTok p i) ∨
         openState p i γ ∨
         own γ 1))
   ```
   - **`NaCInv.alloc_strong` & `NaCInv.alloc` (any mask `E`, zero `LLBCThread` needed)**: `⊢ |={E}=> ∃ γ, NaCInv.own γ 1 ∗ (∀ Q, ▷ Q ={E}=∗ na_cinv p N γ Q)` (supporting self-referential bodies `Q := P γ` that park `NaCInv.own γ q_p`, mirroring `CancelableInvariant.alloc_strong` in `CInvariants.lean:159` for `P_pcell` and `Mutex`!), from which `NaCInv.alloc` (`▷ P ={E}=∗ ∃ γ, na_cinv p N γ P ∗ NaCInv.own γ 1`) follows immediately.
   - **`NaCInv.acc` (0-step checkout & 0-step checkin on thread `p`, `↑N ⊆ E ∧ ↑N ⊆ F`)**: Consumes `na_cinv p N γ P ∗ NaCInv.own γ q ∗ NonAtomicInvariant.own p F`, splits `F = {i} ∪ ((↑N \ {i}) ∪ (F \ ↑N))` as in `NaInvariants.lean:178–185`, refutes `openState` via `NonAtomicInvariant.own p {i}` and `own γ 1` via `own_one_l`, parks `q.half` in `openState`, **closes `inv N` immediately (`→ E`)**, and yields `▷ P ∗ NonAtomicInvariant.own p (F \ ↑N)` plus a 0-step closing wand `▷ P ∗ NonAtomicInvariant.own p (F \ ↑N) ={E}=∗ NaCInv.own γ q ∗ NonAtomicInvariant.own p F` (unifying `q_p = q.half` via `park`).
   - **`NaCInv.cancel` (`↑N ⊆ E`, zero `NonAtomicInvariant.own` or `LLBCThread` needed — kernel-verified!)**: `na_cinv p N γ P -∗ NaCInv.own γ 1 ={E}=∗ ▷ P` (refuting both `>openState` and `>own γ 1` directly via `own_one_l`!).

2. **6-Line Library-Agnostic `LLBCThread γt` (`LLBC/Syntax.lean` & `LLBC/Iris/GhostState.lean`)**:
   ```lean
   structure ThreadId where
     locName : Nat   -- GName of per-thread `RtLoc ⇀_fin LLBC.Val` GhostMap
     naPool  : Nat   -- NaInvPoolName of per-thread `NonAtomicInvariant.own` pool
     deriving DecidableEq, Repr, Inhabited

   def LLBCThread (γt : ThreadId) : IProp GF :=
     ∃ (Ω : RtStateLLBC),
       ⌜∀ loc v, Ω loc = some v → v.isLLBC = Bool.true⌝ ∗
       (γt.locName ↪●MAP Ω) ∗
       ownStateCells γt Ω ∗
       NonAtomicInvariant.own γt.naPool ⊤
   ```
   - Because `LLBCThread γt` holds full `NonAtomicInvariant.own γt.naPool ⊤` at every safe `LLBC` boundary (and unsafe methods restore `⊤` before returning or invoking safe callbacks), **safe `LLBC` specs carry zero `na_own` mask sets**, while no thread `γt' ≠ γt` owns `NonAtomicInvariant.own γt.naPool ⊤` — giving `!Sync` invariants (`na_cinv γt.naPool ...`) genuine semantic dependence on `γt`!
   - And because `shareValCells` and `unshareValCells` only invoke `CancelableInvariant.alloc_strong`/`acc_strong` and `NaCInv.alloc_strong`/`cancel`, **both `shareValCells` (`|={E}=>`, any `E`) and `unshareValCells` (`|={E}=>`, `↑syncN ⊆ E`) are plain `fupd`s (`|={E}=>`) that never touch `LLBCThread γt`**!

### 6.2 `LTWP γt`, `LWP γt`, Thread-Indexed `MSpecs γt`, & Unified `SpecE`

1. **`LTWP γt`, `LWP γt`, & `LUpd γt`** (`LLBCThread γt` lives **exclusively** here, never inside `OwnStateFrameAt γt`):
   ```lean
   def LUpd (γt : ThreadId) (E : CoPset) (P : IProp GF) : IProp GF :=
     LLBCThread γt -∗ |={E}=> (LLBCThread γt ∗ P)
   def LTWP (γt : ThreadId) (e : PL.Iris.Expr) (s : Stuckness) (E : CoPset) (Φ : PL.Iris.RtVal → IProp GF) : IProp GF :=
     LLBCThread γt -∗ TWP e @ s; E [{ w, LLBCThread γt ∗ Φ w }]
   def LWP (γt : ThreadId) (e : PL.Iris.Expr) (s : Stuckness) (E : CoPset) (Φ : PL.Iris.RtVal → IProp GF) : IProp GF :=
     LLBCThread γt -∗ WP e @ s; E {{ w, LLBCThread γt ∗ Φ w }}
   ```
   - **Sub-namespaces of `syncN`**: `pcellN := syncN .@ "pcell"`, `unsyncN := syncN .@ "unsync"`, `libSyncN := syncN .@ "lib"`, and `chanN := syncN .@ "chan"` are pairwise disjoint inside `syncN`, while client invariants `inv userN I` satisfy `userN ⊥ syncN` (`↑syncN ⊆ M \ ↑userN`).
   - **Thread-Indexed `MSpecs : ThreadId → MagicSpecs GF Eff` in `LinkedProg.lean` (Zero Changes to `ITree` or `StmtSound`/`FnSound`!)**:
     Inside a single thread `γt`, all safe `LLBC` calls stay on thread `γt`, so `ITree/Iris/WeakestPre.lean` (`MagicSpecs GF Eff`) and `LLBCSharp/IrisWP/{StmtSound,FnSound}.lean` (`[HasMagicSpecs GF Eff]`) remain unchanged! Only `LinkedProg.lean` parameterizes `MSpecs : ThreadId → MagicSpecs GF Eff`, instantiating `letI : HasMagicSpecs GF Eff := { mspecs := MSpecs γt }` at each `γt` so `iloeb` proves **`□ (∀ (γt : ThreadId) (E : CoPset), ⌜↑syncN ⊆ E⌝ -∗ @ProgFnSpecs ... { mspecs := MSpecs γt } γt st E ...)`** (`linkedProg_fnSpecs_sound` quantifies `∀ γt E, ↑syncN ⊆ E → ExternFnBodySound γt .NotStuck E MSpecs lp ef`, passing the full quantified `□ (∀ γt' E', ...)` into `hbody` so `spawn`/`scope` instantiate children at `(γt_child, ⊤)`). This lets `"pcell"`, `"ptr"`, and `"ptr_shr"` specs in `MSpecs γt` exchange thread-local `UnsafeCellPerm γt cid v`, `ownValCells γt a v`, and `shrValCells γt q a u` **directly at the executing thread `γt` for ALL borrow-free types `T` (including `!Send` / `!Sync` types like `UnsafeCell<*mut U>`, `UnsafeCell<Rc<U>>`, and `*mut Cell<U>`)**!
   - **Detached Boundaries (Zero `u ↦anon[γt]` in `LLBCSharp` Boundary Predicates!) & Module-by-Module Alignment**:
     - Check-out/check-in (`llbcThread_checkout_place` / `checkin_place`, `unpack_anon` / `pack_anon` / `unpack_var` / `pack_var`) detach `ℓ ↦mut[γt] u` and `ownVal γt v vs` at `E = ∅` with zero `.rawPtr` tombstones.
     - **Eliminating `u ↦anon[γt]` at all 3 `LLBCSharp` boundaries**:
       1. `absMutLoanInputs γt` & `absMutBorrowOutputs γt` (`OwnState.lean:1717–1737`) replace `∃ u_pl, u_pl ↦anon (.borrowMut (L ℓ) v)` with detached **`(L ℓ) ↦mut[γt] v`** (`∃ a, ((L ℓ) ↦addr a) ∗ ownValCells γt a v`), keeping `InterpAbs γt M` and `ConcreteAbsInterpG γt E` 100% `LLBCThread`-free plain `|={M}=>`/`|={E}=>` updates!
       2. `funSpecPre γt` & `funSpecPost γt` (`StmtSound.lean:3750, 3767`) replace `HasValConcretizes v vs ∗ (u ↦anon v)` with detached **`ownVal γt v vs`** (`LLBC.Iris.wp_call_invoke` unpacks/packs caller `u ↦anon[γt]` via `LLBCThread γt`, while `ExternFnBodySound` and `spawn`/`scope` operate directly on detached `ownVal γt v vs`, shiftable via `ownVal_send`!).
       3. `stateRel_toAbs_sound` (`StateRelSound.lean:9513–10060`, running in `LUpd γt E` *with* `LLBCThread γt`) unpacks `optAnonPt` into detached `ownValCellsNoAddr γt` up front so `ToAbs` builds `InterpAbs` purely over detached `ownValCells` + plain-`fupd` `unshareValCells`!
     - `OwnShrPayload.share_from_own` and `unshare_to_own` in `OwnVal.lean` remain **plain `|={M}=>` `fupd`s** (`↑syncN ⊆ M`); `OwnShrPayload`, `ValMatchesLLBCOwn`/`Shr`, `ReorgSound`, `SharedReborrowBase`, `Reborrow*`, `StateRel*`, `EvalAssignSound`, `StmtSound`, and `FnSound` split shared-loan symbolic typing cleanly onto `ShrPlainValTy` (`InitSymLeaf` & `RetSymLeaf` drop unused `v_llbc`), while `Copy-SharedLoan` (`EvalAssignSound.lean:6138–6650`) replaces 1-step `PLStateInterp` peeks with a closing-wand accessor feeding **`twp_load_het` and `twp_output_of_cell` (§4.3)**.

2. **Unified `SpecE : Effect.{0}` & Modular `MagicSpecs.ofDomains` (Zero Per-Library Custom `Effect` Types!)**:
   To eliminate custom per-library `Effect` types (`CellE`, `RefCellE`, `MutexE`, `RawPtrMutE`, etc.) while keeping `LLBCSharp` polymorphic over `{Eff : Effect}` (defaulting `Eff := SpecE` in `LinkedProg`), `LeanDev/ITree/Effect.lean` defines one universal first-order specification effect **`SpecE : Effect.{0}`**:
   - `SpecRetShape`: `data (τ : DataTy) | optData (τ : DataTy) | scopeJoin | shrPtrWitness (τ : DataTy)` (where `shrPtrWitness` decodes to `PL.Addr × Qp × LLBC.Val`, preserving ghost-free `from_ref`/`as_ref`!).
   - `SpecCall`: `{ domain : String, op : String, args : List DataVal, extra : Option (Qp × LLBC.Val) := none, ret : SpecRetShape }` (`O c := c.ret.TypeOf : Type 0`, 100% kernel-positive and `BackClosure`-free!).
   - **`MagicSpecs.ofDomains (specs : String → MagicSpecs GF SpecE) : MagicSpecs GF SpecE`** (`run c M Ψ := (specs c.domain).run c M Ψ`, routing unused domains to `MagicSpecs.empty`/`False`): satisfies `ne`, `wand_fupd`, `fupd_absorb`, and `mask_mono` pointwise so arbitrary unsafe/concurrency libraries compose into a single `LinkedProg SpecE` without `Subeffect` sum-lifting!

---

## 7. Layer 4 in Detail: Safe Abstractions Built on `UnsafeCell<T>` by Different Means + Concurrency

### 7.1 Core `UnsafeCell<T>` Primitives (`LeanDev/Examples/Lib/UnsafeCell.lean`)

- **`unsafe_cell_new<T>(x : T) -> UnsafeCell<T>`** (`PL`: `ret := copy x τ.sizeof; return`): Allocates fresh `cid : CellId` in `PCellF`, returns `Val.unsafeCell τ cid vs` (`DataVal.cellId cid`), and produces `UnsafeCellPerm γt cid v_x` in `SpecE` (`domain := "pcell"`).
- **`unsafe_cell_into_inner<T>(u : UnsafeCell<T>) -> T`** (`PL`: `ret := copy u τ.sizeof; return`): Consumes `UnsafeCellPerm γt cid v`, unifies `vs_u = vs` via `pcellAuth` + `pcellFrag`, and returns `v : T`.
- **`unsafe_cell_get_mut<'0, T>(u : &'0 mut UnsafeCell<T>) -> &'0 mut T`** & **`unsafe_cell_from_mut<'0, T>(&'0 mut T) -> &'0 mut UnsafeCell<T>`** (`PL`: 1-word pointer copy): Pure pointer reborrows exchanging `UnsafeCellPerm γt cid v` with `&'0 mut T` across `'0`'s backward closure.
- **`unsafe_cell_get<'0, T>(u : &'0 UnsafeCell<T>) -> *mut T`** (`emitBack := Bool.true`, `PL`: `ret := copy u 1; return`): Mirroring `from_ref` (`UnsafeRawPtrAsRefFromRef.lean:66–72`), hands `(a : PL.Addr, q : Qp, .unsafeCellShr τ cid γ_sh)` carrying linear `shrValCells _γt q a (.unsafeCellShr τ cid γ_sh)` (`cinv ∗ cinv.own γ_sh q`) to `SpecE` (`shrPtrWitness`) while `'0` is live, and reclaims `cinv.own γ_sh q` in `'0`'s `() -> ()` backward closure (preventing premature unsharing of `u` while `*mut T` is used for `pcell_checkout`/`pcell_checkin`/`pcell_atomic_acc`!).
- *(Because `MSpecs γt` is indexed by the executing thread `γt` (§6.2.1), all five `UnsafeCell<T>` primitives above — as well as parametric `from_mut<T>`/`as_mut<T>` and `from_ref<T>`/`as_ref<T>` — work for **every** borrow-free `T`, including `!Send`/`!Sync` types like `UnsafeCell<*mut U>` and `*mut Rc<U>`, while `from_ref`/`as_ref` use `ShrPlainValTy` and refute `premature_fromRefBack_not_provable` directly against empty `NaHeapView` auth!)*

### 7.2 Library Abstractions Built on `UnsafeCell<T>` & Raw Pointers (`SemAdtEnv` Modules)

| Library Module | `AdtSpec` (`sizeof`, `model`, `flags`) | How `adtOwn` (`Timeless`!) & `adtShr` Build on `UnsafeCell` / Raw Pointers |
| :--- | :--- | :--- |
| **`IntList` / `IntVec`** | `2` / `3`, `.list .int`, `Freeze, Send, Sync` | Heap pointer + `externListNodes` / `externVecCells` (`adtOwn` & `adtShr` ignore `γt` → `Send + Sync` by `rfl`; 0-step `share`/`unshare`). |
| **`Cell<T>`** | `T.sizeof`, `.nat` (`cid`), `!Freeze, isSend=T.isSend, !Sync` | Wraps `UnsafeCell<T>` (`cid`): `adtOwn` pairs `pcellAuth cid (some vs) ∗ (∃ q_i, pcellPark cid 1 q_i)` with `UnsafeCellPermSem I_T γt cid v ∗ cellModel cid hv` (`[Timeless]` for **all** `T`, including `Cell<Rc<U>>`!); `share` delegates `a ↦na_slice vs` to `P_pcell` (`pcellN .@ cid`) and wraps `UnsafeCellPermSem I_T γt cid v` into **`NaCInv` (`unsyncN .@ cid` on `γt.naPool`)**! `get` (`T : Copy`) / `set` / `replace` run 2-step `load_na`/`store_na` via `NaCInv.acc` + `pcell_checkout`. |
| **`RefCell<T>`** | `1 + T.sizeof`, `.nat` (`rcid`), `!Freeze, isSend=T.isSend, !Sync` | Wraps `(UnsafeCell<Int>, UnsafeCell<T>)` (`cid_f, cid_v`): `share` delegates `a` and `a.shift 1` to `P_pcell` and couples `UnsafeCellPermSem I_Int γt cid_f flag` + `cid_v` inside **`NaCInv` (`γt.naPool`, allocated via `NaCInv.alloc_strong`)**: `flag = 0` holds `UnsafeCellPermSem I_T γt cid_v v_in` (`[Timeless]` for **all** `T`!); `flag = -1` swaps `(a.shift 1 ↦na_slice vs)` out of `P_pcell` as `&'0 mut T` and parks `NaCInv.own γ_na q_p` + `cinv.own γ_sh_v q_p`; `flag > 0` shares `(a.shift 1)` via `I_T.share` (`M_guards` storing `u_shr : LLBC.Val` so `u_shr₁ = u_shr₀` agrees even on 0-cell `RefCell<Mutex<U>>`; on nested `refcell_with_borrow`, `beginLoadS` on `a_flag` in `LWP` strips `▷` from non-`Timeless` `I_T.shr`!). |
| **`Rc<T>`** | `1`, `.prod .nat .nat` (`rcid, cid`), `!Freeze, !Send, !Sync` | **100% `Timeless` `adtOwn` & `adtShr`**: `adtOwn γt (rcid, cid) bi vs` holds `⌜vs = [.ptr ⟨bi, 0⟩]⌝ ∗ (rcid ↦rcreg (γt, bi)) ∗ rcCloneTok rcid cid 1` (`!Send` via `Agree` on `γt`; `adtShr` splits `a ↦na_slice{.own q}` & `rcCloneTok ... q`, so `share`/`unshare` are 0-step equivalences and `Cell<Rc<T>>`/`RefCell<Rc<T>>` work with zero restrictions!). Persistent `RcCtx rcid` inside `SpecE`'s `RcLive rcid M_clones` splits **(1) `NonAtomicInvariant.inv γt.naPool (unsyncN .@ rcid)`** (`NaInvariants.lean:152, 173`, needing only `LLBCThread γt`'s `NonAtomicInvariant.own γt.naPool ⊤` and **zero** fractional `own` token so `rc_clone(&Rc)` needs no token split!) over `(⟨bi, 0⟩ ↦na_cell count) ∗ (rcid ↦cloneMap M_clones)` (or `.freed`) and **(2) `inv (libSyncN .@ rcid)`** over `(bi ↦sz ...) ∗ (rcid ↦derefMap M_derefs) ∗ I_T.shr γt q_rem ⟨bi, 1⟩ u_shr` (or `Freed` with `cloneMap ∅ ∗ derefMap ∅`): `rc_deref<'0>(&'0 Rc<T>) -> &'0 T` (`emitBack = false`) splits `▷ I_T.shr` via `later_sep` (`LWP` `assign` step strips `▷`), `'0`'s `ConcreteAbsInterpG` opens `inv (libSyncN .@ rcid)` in **0 steps without `LLBCThread`**, extracts `>rcCloneTok` (`Timeless`), and merges `▷ I_T.shr ∗ I_T.shr` under `▷`; final `rc_drop` (`count = 1 → 0`) transitions `inv` to `Freed` right before `endLoadS` (stripping `▷` from `▷ I_T.shr γt 1`), runs `I_T.unshare` + `twp_free`! |
| **`AtomicI32`** | `1`, `.nat` (`aid`), `!Freeze, Send, Sync` (`unsafe impl Sync`) | Wraps `UnsafeCell<Int>` (`cid`): `share` puts `UnsafeCellPermSem I_Int _ cid (.lit n) ∗ atomicModel aid n` into **cross-thread `cinv (libSyncN .@ aid)`** (`adtShr` ignores `γt` → `Sync` by `rfl`!); 1-step `load`/`store`/`cas` open `libSyncN .@ aid` + `pcellN .@ cid` (`pcell_atomic_acc`) and commit `MagicSpecs.ofAtomic` at `(E \ ↑syncN, ∅)`. |
| **`Mutex<T>`** | `1 + T.sizeof`, `.nat` (`mid`), `!Freeze, isSend=T.isSend, isSync=T.isSend` | Wraps `(UnsafeCell<Int>, UnsafeCell<T>)` (`cid_lk, cid_v`, embedding `⌜T.isSend = true⌝` inside `adtOwn` & `adtShr`!): `share` delegates `a` and `a.shift 1` to `P_pcell` and allocates via `CancelableInvariant.alloc_strong` `(lk = 0 ∗ ∃ v hv γt_src, ⌜OwnPlainValTyLLBC T v hv⌝ ∗ UnsafeCellPermSem I_T γt_src cid_v v ∗ mutexGhost mid (1.half) (some hv)) ∨ (lk = 1 ∗ parked)` inside **cross-thread `cinv (libSyncN .@ mid)`** (`adtShr` ignores `γt` → `unsafe impl Sync` is `rfl`, while `unshare` and lock acquisition apply `UnsafeCellPerm_send` via `⌜T.isSend = true⌝` to shift `γt_src ↦ γt`!). |
| **`JoinHandle<T>`** | `1`, `.nat` (`jid`), `Freeze, isSend=T.isSend, isSync=T.isSend` | `Timeless` `adtOwn` (`MSpecs`-independent!): persistent `jid ↦jreg (bi_chan, γ_chan)` + `bi_chan ↦sz{.own q} (1 + T.sizeof)` + `cinv.own γ_chan q.half` (`Send + Sync` by `rfl`), while `cinv (chanN .@ jid) γ_chan P_chan` + `⌜T.isSend = true⌝` live inside `SpecE`'s `JoinToken jid`. |

### 7.3 Scoped Callback Combinators, Logically-Atomic `ofAtomic`, & `spawn` / `thread::scope`

1. **Monomorphized Non-Escaping Guard Combinators (`RefCell` / `Mutex`) & `q_park`**:
   `refcell_with_borrow[_mut]_<cb>` and `mutex_with_lock_<cb>` set `comb.emitBack := Bool.false` (`comb.regions := 0 :: [r₁..rₖ]`), requiring `cb.emitBack = Bool.false`, `0 ∉ [r₁..rₖ]`, `0 ∉ Env.allRegions`, and `0 ∉ R.allRegions` (plus `Stmt.noEmitBackCalls` whenever `cb.params.any hasShrBorrows = true`). Eagerly eliminating `'0`'s `ConcreteAbsInterpG γt E` (`shrIn = loansIn = []`) recovers `&'0 T` / `&'0 mut T` (`pcell_checkin`!) before resetting `flag`/`lk := 0`, adapts `outer_backs` according to `comb.hasMutSignature`, and parks `q_arg.half` during `cb` (leaving it parked on `.eff .panic` so `q = 1` at `unshare` refutes active borrows in 2 lines!).
2. **Logically-Atomic `MagicSpecs.ofAtomic` (`(M \ ↑(N i), ∅)`) & Post-`cas` Spin-Locking**:
   ```lean
   run i M Ψ :=
     iprop(|={M}=> |={M \ ↑(N i), ∅}=> ∃ idx : s.Idx,
       s.Pre idx ∗ (∀ o, s.Post idx o ={∅, M \ ↑(N i)}=∗ |={M}=> Ψ o))
   ```
   With `N _ := syncN` (kernel-verified for `ne`, `wand_fupd`, `fupd_absorb`, `mask_mono`!), clients open any `inv userN I` (`userN ⊥ syncN` ⇒ `↑userN ⊆ M \ ↑syncN`) inside `|={M \ ↑syncN, ∅}=>`. Lock-free 1-step `AtomicI32` eliminates the outer `|={E}=>`, opens `libSyncN .@ aid` + `pcellN .@ cid` (`E → E₁ ⊇ E \ ↑syncN`), and commits `|={E \ ↑syncN, ∅}=>` during the single atomic step; spin-loop `Mutex::with_lock` (`Idx := Option DataVal`, contender refutation `Pre none := mutexLocked mid`, `Post none _ := False`) opens *only* `cinv (libSyncN .@ mid)` + `cinv (pcellN .@ cid_lk)` (`pcellN ⊥ libSyncN`) around `cas`, spinning on `lk = 1` without touching the AU and committing `Mutex.acquire` at mask `E` (`E \ ↑syncN ⊆ E`) *after* `lk : 0 → 1` closes both `cinv`s!
3. **`Stmt.fork`, `Expr.threadRoot`, `spawn[_joinable]_<cb>`, `scope_<cbs><'r_env>`, & Banach Fixpoint**:
   - `PL.Stmt.fork fn args chan` compiles:
     - **Detached `spawn_<cb>`** (`chan = none`, `cb.emitBack = false ∧ cb.regions = [] ∧ Env.hasBorrows = false ∧ Env.isSend = true ∧ R = .unit`) to `Expr.forkDetached`;
     - **Joinable `spawn_joinable_<cb>`** (`chan = some op_chan` on heap `bi_chan`, **`cb.emitBack = false ∧ cb.regions = [] ∧ Env.hasBorrows = false ∧ Env.isSend = true ∧ R.hasBorrows = false ∧ R.isSend = true`**) and **scoped `scope_<cbs><'r_env>`** (`comb.regions := [r_env]`, `comb.emitBack := false`, each `cb_k` having **`cb_k.emitBack = false ∧ cb_k.regions = [r_env] ∧ Env_k.isSend = true ∧ R_k.hasBorrows = false ∧ R_k.isSend = true`**, so `Env_k` freely captures `&'r_env T` / `&'r_env mut T` stack borrows!) to `Expr.forkChan` spawning `Expr.threadRoot a_chan (Expr.call fn valArgs)` (`isBubbleCtx = false`), allocating fresh `γt_child` (`locName` + `NonAtomicInvariant.own γt_child.naPool ⊤`!).
   - **Mask-polymorphic `scope_<cbs><'r_env>` return (`∀ E, ↑syncN ⊆ E`)**: Each forked child `k` runs at mask `⊤`, eagerly eliminates `cb_k`'s `ConcreteAbsInterpG γt_child_k ⊤` (`loansIn = shrIn = []` since `R_k.hasBorrows = false`, matching `"scope"`'s `SpecE` event chaining `cb_k >>= fun (r_k, back_k) => back_k []`), shifts `absMutBorrowOutputs` (`(L ℓ) ↦mut`) and `rawShrTokBag` (`(L ℓ) ↦shr{q}`) back from `γt_child_k` to `γt_parent` via `ownVal_send` / `shrValCells_sync`, and writes `(r_k, retHVs_k)` to `chan_k` *before* `atomicStore a_chan_k 1`. The parent joins **all** `K` channels via 1-step `CancelableInvariant.acc_strong` (`CInvariants.lean:222`) before returning or propagating panic (`Oneshot` `panicTok γ_pan`, `iprop(|={M}=> ⌜↑syncN ⊆ M⌝ ∗ ...)`), and proves `ConcreteAbsInterpG γt_parent E` at **any** caller mask `E` with pure `v_back := fun _ => .ret allRetHVs`!
   - Instantiating pointwise `[OFE (ThreadId → MagicSpecs GF SpecE)]` + `[COFE (ThreadId → MagicSpecs GF SpecE)]` (`IsCOFE` with Leibniz `eq_dist'` in `FixpointBanach.lean`, yielding `fixpoint_unfold : fixpoint f = f (fixpoint f)`) and `NonExpansive` `wpWith` lets `mkThreadMSpecs lp.fnEnv baseDomains : ThreadId → MagicSpecs GF SpecE` take the contractive Banach `fixpoint` for `"spawn"`/`"scope"` (`∀ γt_child, ... ▷ wpWith (self γt_child) ⊤ ...`) while routing all other domains at `γt` to `baseDomains γt`!

---

## 8. Phased Implementation Roadmap

1. **Phase 1 — Core Refactor (Existing Safe `LLBC` + `Freeze` / Raw-Pointer Examples on Non-Atomic `PL`)**:
   - Extract `LeanDev/PL/Cell.lean`; add `AccessState`/`MemCell`/`RtMem`, 2-step `beginLoadS`/`endLoadS` & `beginStoreS`/`endStoreS`, discrete `NaHeapView`, `twp_load_het`, and `twp_output_of_cell` in `LeanDev/PL/Iris/`.
   - Refactor `LeanDev/LLBC/` & `LeanDev/LLBC/Iris/` to `Ty.unsafeCell` + open `Ty.adt` (`ModelTy`/`ModelVal`, non-mutual `LLBC.Val`), `bupd`-minted `ℓ ↦addr a`, VerusBelt `PCellF` (`P_pcell`, `UnsafeCellPerm`), address-free `SemAdtEnv` (`evalTySem`, RustBelt `ownVal_send` & `shrValCells_sync`, plain-`fupd` `shareValCells`/`unshareValCells`), single-functor `NaCInv`, 6-line `LLBCThread γt`, and `LTWP γt`/`LWP γt`.
   - Port `LLBCSharp`, `CompileLLBC.lean`, `Adequacy.lean`, `LinkedProg.lean`, and the 5 existing unsafe examples (`IntList` and `IntVec` become external `SemAdtEnv` modules; Unified `SpecE` + `MagicSpecs.ofDomains`).
2. **Phase 2 — `UnsafeCell` Library Suite & Concurrency Extensions**:
   - Add 1-step `PL` atomics, `Stmt.fork`/`Expr.threadRoot`, `MagicSpecs.ofAtomic`, and `IsCOFE (MagicSpecs GF SpecE)` Banach fixpoint helpers.
   - Build `UnsafeCell<T>` primitives (`Examples/Lib/UnsafeCell.lean`), `!Sync` libraries (`Cell<T>`, `RefCell<T>`, `Rc<T>`), `Sync` libraries (`AtomicI32`, `Mutex<T>`), and `spawn` / `JoinHandle<T>` / `thread::scope` completely outside core `LLBC`/`LLBC#`.
