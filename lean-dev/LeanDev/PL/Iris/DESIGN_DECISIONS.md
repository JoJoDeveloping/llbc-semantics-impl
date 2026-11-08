# Design Decisions: Small-Step Semantics & Iris Instantiation for PL

This document records the architectural and design decisions made while developing the small-step operational semantics and Iris instantiation for the Pointer Language (`PL`) in `LeanDev/PL/Iris/`.

---

## 0. Deliverables Checklist

- [x] **1. Runtime Expression Language & `toRuntimeExpr` (`LeanDev/PL/Iris/Syntax.lean`)**:
  - Single syntactic category `Expr` with no variables (`Var`) and no substitution.
  - Effectful values (`Effect`, `RtVal := .val (v : PLVal) | .eff (eff : Effect)`).
  - Runtime state `RtState` pairing immutable `fns : FnEnv` (`FunName ⇀_fin FunDecl` retaining `PL` syntax) and CompCert-style `heap : Mem` (`BlockId ⇀_fin PLVal`).
  - `toRuntimePlace`, `toRuntimeOperand`, `toRuntimeRval`, `toRuntimeStmt`, and unified `ToRuntimeExpr` typeclass (`toRuntimeExpr`).
- [x] **2. Small-Step Semantics & `EctxItemLanguage` (`LeanDev/PL/Iris/Semantics.lean`, `LeanDev/PL/Iris/Language.lean`)**:
  - `HeadStep` (`BaseStep`) with call-time local/argument block allocation + `toRuntimeStmt`, `callWrap` catching `ret` and deallocating local/return blocks, `loop` catching `brk`/`cont`, and upward effect bubbling.
  - `Iris.ProgramLogic.EctxItemLanguage` instance (`instPLEctxItemLanguage`), plus `Step`, `Steps`, and `SmallStepDiverges`.
- [x] **3. Determinacy & Semantic Facts (`LeanDev/PL/Iris/SemanticFacts.lean`)**:
  - Determinacy of head reduction (`HeadStep.deterministic`), full context-closed primitive steps (`primStep_deterministic`, `Step.deterministic`), and multi-step reduction (`Steps.deterministic`, `Steps.deterministic_val`, `Steps.no_steps_gt_of_val`).
  - `Atomic` and `PureExec` instances for all head reductions and pure/effect-bubbling steps.
  - Context-lifting and inversion lemmas for `Step`, `Steps`, and `SmallStepDiverges` (`Step.fillItem_inv`, `Steps.fillItem`, `Steps.fillItem_val_inv`, `Steps.fillItem_step_inv`, `SmallStepDiverges.of_fillItem`, `Steps.to_tp_steps`), plus call-frame totality/length helpers (`allocParams_*`, `allocLocals_*`, `initCallFrame_isSome_of_nodup`, `get?_varMap_insert`).
- [x] **4. Equivalence Proof with Existing `PL` Semantics (`LeanDev/PL/Iris/Equivalence.lean`)**:
  - Equivalence between `PL.ResolveAddr` and small-step reduction of `toRuntimePlace` (`resolveAddr_iff_steps`).
  - Equivalence between `PL.EvalOp` / `PL.EvalRval` and small-step reduction of `toRuntimeOperand` / `toRuntimeRval` (`evalOp_val_iff_steps`, `evalOp_panic_iff_steps`, `evalRval_val_iff_steps`, `evalRval_panic_iff_steps`).
  - Equivalence between `PL.PassArgs` / `PL.InitVars` / `PL.DropVars` / `PL.PopReturn` and `initCallFrame` / `popCallFrame` (`passArgs_initVars_iff_steps`, `dropVars_popReturn_iff_popCallFrame`).
  - **Terminating Equivalence**: `stepEvalStmt_done_iff_steps` and `stepEvalStmt_done_iff_steps_of_ne_panic`:
    `∃ n, StepEvalStmt prog n Ω s (.done r Ω')` $\iff$ `∃ k, Steps k (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω) (.val (RtVal.ofOutcome r)) (RtState.ofProgState prog Ω')`.
  - **Divergence Equivalence**: `diverges_iff_smallStepDiverges`:
    `Diverges prog Ω s` (i.e. `∀ n, StepEvalStmt prog n Ω s .div`) $\iff$ `SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)` (non-terminating trace: `∀ k, ∃ e' σ', Steps k ... e' σ'`).
- [x] **5. Iris Ghost State & Resource Algebras (`LeanDev/PL/Iris/GhostState.lean`)**:
  - Persistent function points-to `f ↦fn fd` (`DFrac.discard`).
  - Fractional block-size tokens `bi ↦sz{dq} sz` (`DFrac`, non-persistent to allow block deallocation/reuse).
  - Fractional cell points-to `addr ↦cell{dq} c` and slice points-to `addr ↦slice{dq} vs` (`DFrac`).
  - `PLStateInterp`, `HeapConsistent`, `ownBlocks`, ghost map update lemmas for allocation, deallocation, slice reads, slice writes, call-frame initialization/cleanup (`plStateInterp_initCallFrame`, `plStateInterp_popCallFrame`), and initial ghost state allocation (`plGhost_init_empty_names`, `plGhost_init_empty`).
- [x] **6. Iris Program Logic, `TWP` & `WP` Rules (`LeanDev/PL/Iris/WeakestPre.lean`)**:
  - `StateInterp` (`instStateInterpPL`) and `IrisGS_gen` (`instIrisGS_PL`) instantiation for `PL.Iris`.
  - Following `HeapLang` (`Iris.HeapLang.PrimitiveLaws`), imports `Iris.ProgramLogic.TotalWeakestPre` and `Iris.ProgramLogic.TotalEctxLifting` to prove Total Weakest Precondition (`twp_*`) rules via `twp.lift_atomic_base_step_no_fork` and derives partial Weakest Precondition (`wp_*`) rules directly via `twp.wp_step` (with no re-proved lifting or helper lemmas).
  - Both `TWP` and `WP` specifications for pure steps (`twp_proj`/`wp_proj`, `twp_splat`/`wp_splat`, `twp_unop`/`wp_unop`, `twp_binop`/`wp_binop`, `twp_seq_val`/`wp_seq_val`, `twp_ite_true`/`wp_ite_true`, `twp_ite_false`/`wp_ite_false`), effect bubbling and loop catching, heap operations (`twp_load`/`wp_load`, `twp_load_cell`/`wp_load_cell`, `twp_load_with_size`/`wp_load_with_size`, `twp_store`/`wp_store`, `twp_store_cell`/`wp_store_cell`, `twp_output`/`wp_output`), function calls (`twp_call`/`wp_call`, `twp_callWrap_ret`/`wp_callWrap_ret`, `wp_callWrap_panic`), partial adequacy (`pl_adequacy_empty`, `pl_adequacy`, `pl_adequacy_steps`, `pl_adequacy_bigStep`), and total adequacy (`pl_twp_adequacy_empty`, `pl_twp_adequacy`, `pl_twp_adequacy_steps`, `pl_twp_adequacy_bigStep`, `pl_twp_adequacy_bigStep_panic`).

---

## 1. Directory & Module Structure

The small-step runtime language and Iris program logic instantiation live in `LeanDev/PL/Iris/`, exported via `LeanDev/PL/Iris.lean`:

- **`LeanDev/PL/Iris/Syntax.lean`**:
  - Runtime values (`Effect`, `RtVal`), the unified runtime expression language (`Expr`), evaluation context items (`EctxItem`), and `toRuntimeExpr` translation functions from `PL` syntax (`Place`, `Operand`, `Rval`, `Stmt`).
  - Runtime state `RtState` pairing an immutable function environment (`FnEnv`) with the CompCert-style block memory (`Mem`).
- **`LeanDev/PL/Iris/Semantics.lean`**:
  - Small-step head reduction (`HeadStep`) for `Expr`, along with `evalUnOp`, `evalBinOp`, `EctxItem.isBubbleCtx`, `initCallFrame`, and `popCallFrame`.
- **`LeanDev/PL/Iris/Language.lean`**:
  - Instantiation of `Iris.ProgramLogic.EctxItemLanguage` for `Expr`, `EctxItem`, `RtState`, `Unit` (observations), and `RtVal`, plus definitions of single-step (`Step`), multi-step (`Steps`), and diverging (`SmallStepDiverges`) reductions.
- **`LeanDev/PL/Iris/SemanticFacts.lean`**:
  - Determinacy of `HeadStep`, `PrimStep`, `Step`, and `Steps`; `Atomic` and `PureExec` instances; context-lifting and inversion lemmas for `Step`, `Steps`, and `SmallStepDiverges`; and call-frame totality/length facts (`allocParams_*`, `allocLocals_*`, `initCallFrame_isSome_of_nodup`).
- **`LeanDev/PL/Iris/Equivalence.lean`**:
  - Proof of equivalence (forward and backward simulation, both terminating and diverging) between the fuel-indexed big-step semantics (`PL.ResolveAddr`, `PL.EvalOp`, `PL.EvalRval`, `PL.StepEvalStmt`, `PL.Diverges`) and the small-step semantics.
- **`LeanDev/PL/Iris/GhostState.lean`**:
  - CompCert-style ghost state and Iris resource algebras using three `GhostMapG` instances:
    1. Persistent function points-to (`f ↦fn fd`)
    2. Fractional block-size tokens (`bi ↦sz{dq} sz`)
    3. Fractional cell points-to (`addr ↦cell{dq} c`) and slice points-to (`addr ↦slice{dq} vs`)
- **`LeanDev/PL/Iris/WeakestPre.lean`**:
  - Instantiation of `IrisGS_gen`, Total Weakest Precondition (`TWP`) and partial Weakest Precondition (`WP`) rules for all runtime expressions and effect outcomes, and adequacy.

---

## 2. Single Syntactic Category (`Expr`) & Variable Elimination

### Decision: Unified `Expr` with No Variables and No Substitution
In standard `PL`, syntax is stratified into `Place`, `Operand`, `Rval`, and `Stmt`, and local variables (`Var`) are mapped to `BlockId`s via an execution environment `Env := Var ⇀_fin BlockId`.

In the runtime language (`PL.Iris`):
1. There is a **single syntactic category** `Expr`.
2. **No runtime variables**: `Expr` contains no `Var` constructor and requires no variable substitution.
3. **Call-time translation (`toRuntimeExpr`)**: The function environment `σ.fns` stores standard `PL.FunDecl` declarations (whose bodies are `PL.Stmt`). When a function is called:
   - Fresh heap blocks are allocated for all parameters, the return variable `fd.retVar`, and all local variables `fd.locals`.
   - This produces a mapping `env : Var → Option BlockId` (represented via `Env` / `VarEnv`).
   - `toRuntimeStmt env fd.body` traverses the `PL` AST and replaces every `Place.var x` directly with the constant pointer value `.val (.val [.ptr ⟨bi, 0⟩])` where `env x = some bi` (or `.stuck` if `x` is unbound).
4. **Total `toRuntime*` functions via `.stuck`**:
   - To keep `toRuntimePlace`, `toRuntimeOperand`, `toRuntimeRval`, and `toRuntimeStmt` pure, total functions (avoiding `Option` monads throughout reduction rules and WP specs), an unbound variable `Place.var x` (where `env x = none`) translates to `Expr.stuck`.
   - `Expr.stuck` is a non-value (`toVal .stuck = none`) with no reduction steps, matching the stuck behavior of `PL.ResolveAddr` when `Ω.getEnv? x = none`.

### Decision: Condensing `Expr` by Unifying `deref`/`load` and `left`/`right`/`pair` into `splat`
To keep `Expr`, `EctxItem`, and `HeadStep` compact and orthogonal:
1. **Unifying `deref` and `load`**:
   - Instead of a separate `Expr.deref` constructor and `HeadStep.derefS` rule, `Place.deref p` translates to `Expr.load (toRuntimePlace env p) 1`.
   - Every place consumer (`EctxItem.proj`, `EctxItem.load`, `EctxItem.storeL`, `EctxItem.output`) already requires its place subexpression to evaluate to a single-cell pointer `.val (.val [.ptr addr])`.
   - For `&raw p` (`Rval.rawPtr p`), `toRuntimeRval env (.rawPtr p)` is defined as `.proj (toRuntimePlace env p) 0`, which shifts the resolved pointer address by `0` (`addr.shift 0 = addr`) while enforcing that `toRuntimePlace env p` evaluates to a pointer `[.ptr addr]` even when `p = .deref p₀`.
2. **Unifying `left`, `right`, and `pair` into `splat`**:
   - Instead of separate `left`, `right`, and `pair` runtime constructors, `Expr.splat e₀ e₁` (with `EctxItem.splatL`, `EctxItem.splatR`, and `HeadStep.splatS`) concatenates two evaluated cell arrays (`v₀ ++ v₁`).
   - Because every `Operand` in `PL` has a statically known cell size `Operand.sizeof : Operand → Nat` (`EvalOp.length_eq : EvalOp Ω op v Ω' → v.length = op.sizeof`), sum padding `op.sumPad otherSz := List.replicate (max op.sizeof otherSz - op.sizeof) .bot` is known at translation time:
     - `toRuntimeOperand env (.pair op₀ op₁) = .splat (toRuntimeOperand env op₀) (toRuntimeOperand env op₁)`
     - `toRuntimeOperand env (.left op sz₁) = .splat (.val (.val [.false])) (.splat (toRuntimeOperand env op) (.val (.val (op.sumPad sz₁))))`
     - `toRuntimeOperand env (.right op sz₀) = .splat (.val (.val [.true])) (.splat (toRuntimeOperand env op) (.val (.val (op.sumPad sz₀))))`

### Decision: Evaluation Order of `store` (Right-to-Left: Value First, Place Second)
Both `Stmt.assign p rv` and `Stmt.call dest fnName args` write a result value into a destination `Place`:
- `toRuntimeStmt env (.assign p rv) = .store (toRuntimePlace env p) (toRuntimeRval env rv)`
- `toRuntimeStmt env (.call dest fnName args) = .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env)))`

In `PL.StepEvalStmt`:
- For `Stmt.assign p rv`: `EvalRval Ω rv v` is evaluated *before* `ResolveAddr Ω p addr` (though `EvalRval` does not mutate the heap, if `rv` panics, `assignPanic` triggers even if `p` fails to resolve!).
- For `Stmt.call dest fnName args`: the arguments are evaluated, the callee runs (and may mutate heap cells through pointers!), locals are dropped, and `PopReturn` resolves `dest` *in the post-call state* (or if the callee panics/diverges, `dest` is never resolved).

By having `Expr.store e_place e_val` evaluate `e_val` **first** (`EctxItem.storeR e_place`) and `e_place` **second** (`EctxItem.storeL v_val`), `.store` uniformly and faithfully models both `Stmt.assign` and `Stmt.call` without needing a separate destination-place parameter on `call` or `callWrap`!

### Decision: `PassArgs` Evaluates Arguments in the Caller's Initial State (`PassArgsAux Ω Ω`)
In `PL.Iris`, a call `.call fnName args` evaluates all argument expressions left-to-right in the caller's heap before `HeadStep.callS` runs `initCallFrame` to allocate parameter and local blocks.
In `PL/Semantics.lean`, `PassArgs Ω` is defined as `PassArgsAux Ω Ω`, which evaluates every argument operand in the caller's initial state `Ω` (`EvalOp Ω op v Ω`) while sequentially allocating callee parameter blocks via `allocCalleeVar`. This makes `PassArgs` + `InitVars` in `PL` match `Expr.call` + `initCallFrame` in `PL.Iris` unconditionally on all states, without requiring a well-formedness side condition that caller operands do not dereference freshly allocated callee blocks.

---

## 3. Effectful Values (`RtVal`) & Compatibility with `EctxItemLanguage`

### Decision: `RtVal` Includes Normal Values and Control-Flow Effects
In `PL`, statements produce an `Outcome` (`cont`, `brk i`, `contLoop i`, `ret`, `panic`), while operands and rvalues produce `PLVal` (`List Cell`) or `panic`.
In `PL.Iris`, the Iris value type `RtVal` is:
```lean
inductive Effect where
  | panic
  | ret
  | brk (i : Nat)
  | cont (i : Nat)

inductive RtVal where
  | val (v : PLVal)
  | eff (eff : Effect)
```
And `Expr.val (v : RtVal)` is the sole value constructor of `Expr` (`toVal (.val v) = some v`, and `none` otherwise).
- Normal `PL` values are `.val v` (for statements, the unit value is `.val []`, written `RtVal.unit`).
- Control-flow outcomes and `panic` are `.eff eff`.

### Decision: How Effect Bubbling Satisfies the `EctxItemLanguage` Axioms
Iris's `EctxItemLanguage` requires two strict structural axioms on evaluation context items (`fillItem : EctxItem → Expr → Expr`):
1. `fillItem_no_val_inj`: If `toVal e₁ = none` and `toVal e₂ = none` and `fillItem Ki₁ e₁ = fillItem Ki₂ e₂`, then `Ki₁ = Ki₂`.
2. `base_ctx_step_val`: If `(fillItem Ki e, σ₁) -<κ>->ᵇ (e₂, σ₂, efs)`, then `(toVal e).isSome`.

Consider a binary expression such as `splat e₁ e₂` (or `binop`, `store`, `call`). Suppose `e₁` reduces to an effect `.val (.eff .panic)` while `e₂` is still a non-value (`toVal e₂ = none`).
We want `splat (.val (.eff .panic)) e₂` to immediately bubble the panic via a `BaseStep`:
`splat (.val (.eff .panic)) e₂  --->ᵇ  .val (.eff .panic)`
without evaluating `e₂`.

**Potential Pitfall**: If the right evaluation context item were `splatR (v₁ : RtVal)` with `fillItem (splatR v₁) e₂ = splat (.val v₁) e₂`, then `splat (.val (.eff .panic)) e₂` would equal `fillItem (splatR (.eff .panic)) e₂`. Taking a `BaseStep` when `toVal e₂ = none` would **violate `base_ctx_step_val`**!

**Solution**: In all multi-subexpression evaluation context items (`splatR`, `binopR`, `storeL`, `callArg`), the already-evaluated subexpressions stored in the `EctxItem` are typed as **`PLVal` (normal values), NOT `RtVal`**:
- `fillItem (.splatR (v₁ : PLVal)) e₂ = .splat (.val (.val v₁)) e₂`
- `fillItem (.binopR bop (v₁ : PLVal)) e₂ = .binop bop (.val (.val v₁)) e₂`
- `fillItem (.storeL (v_val : PLVal)) e_place = .store e_place (.val (.val v_val))`
- `fillItem (.callArg fnName (before : List PLVal) after) e = .call fnName ((before.map (Expr.val ∘ RtVal.val)) ++ e :: after)`

Because `.val (.val v)` is disjoint from `.val (.eff eff)`:
- When an earlier subexpression produces a normal value `.val (.val v)`, evaluation proceeds to the next subexpression via `fillItem`.
- When an earlier subexpression produces an effect `.val (.eff eff)`, the expression is **not** of the form `fillItem Ki e'` for any `e'` with `toVal e' = none`! Instead, its only decomposition is with `e = .val (.eff eff)` (which is a value!) in the earlier hole, so `splat (.val (.eff eff)) e₂ --->ᵇ .val (.eff eff)` satisfies `base_ctx_step_val` and `fillItem_no_val_inj` unconditionally!

### Decision: Effect Catching and Bubbling Rules
- **Single-hole contexts** (`proj`, `load`, `unop`, `output`, `seq`, `ite`, and the first hole of `splat`, `binop`, `store`, `call`, plus subsequent holes when earlier arguments are `.val (.val _)`):
  - Any `.val (.eff eff)` in the active hole bubbles upwards in a single `BaseStep` to `.val (.eff eff)`.
- **Loops** (`Expr.loop cur body`):
  - `toRuntimeStmt env (.loop s)` produces `.loop b b` where `b = toRuntimeStmt env s`.
  - `EctxItem.loop body` evaluates `cur` while preserving the original `body` for future iterations.
  - When `cur` reduces to `.val v`:
    - `.eff (.brk 0)` → `.val .unit` (loop terminates normally)
    - `.eff (.brk (i + 1))` → `.val (.eff (.brk i))` (break targets an outer loop)
    - `.eff (.cont 0)` → `.loop body body` (continue restarts loop body)
    - `.eff (.cont (i + 1))` → `.val (.eff (.cont i))` (continue targets an outer loop)
    - `.eff .panic` → `.val (.eff .panic)` (bubbles panic)
    - `.eff .ret` → `.val (.eff .ret)` (bubbles function return)
    - `.val _` → stuck (in `PL.StepEvalStmt`, a loop body finishing with `Outcome.cont` has no rule in `StepEvalStmt`, i.e., `PL` loops always end via `continue`/`break`/`return`/`panic`; to match `PL` semantics we leave `.val _` stuck or note that in `PL` syntax loop bodies end in explicit control flow). *Note*: Wait — let's double-check how `PL.StepEvalStmt` handles `Stmt.loop`!
      In `PL/Semantics.lean`:
      - `loopCont`: `StepEvalStmt prog n Ω (.loop s) (.done .cont Ω')` has premise `StepEvalStmt prog n Ω s (.done (.contLoop 0) Ω₁)` and `StepEvalStmt prog n Ω₁ (.loop s) (.done .cont Ω')`.
      - There is NO rule in `StepEvalStmt` when `s` finishes with `Outcome.cont`! In `PL` (compiled from LLBC), every loop body has an explicit `continue 0` at the end of normal control flow (see `Compilation.lean`). Keeping `.loop (.val (.val v)) body` stuck makes the runtime language 100% bisimilar to `PL.StepEvalStmt`!
- **Function Call Wrapper** (`Expr.callWrap localBlocks retBlock retSz e`):
  - `EctxItem.callWrap localBlocks retBlock retSz` reduces `e`.
  - When `e` reduces to `.val (.eff .ret)`:
    - Deallocates all blocks in `localBlocks` (matching `DropVars` for `fd.params ++ fd.locals`),
    - Reads `retSz` cells from `⟨retBlock, 0⟩` and deallocates `retBlock` (matching `PopReturn` for `fd.retVar`),
    - Steps to `.val (.val v_ret)`.
  - When `e` reduces to `.val (.eff .panic)`:
    - Bubbles `.val (.eff .panic)` without requiring deallocation (matching `StepEvalStmt.callPanic`).
  - When `e` reduces to any other value (`.val _`, `.eff (.brk _)`, `.eff (.cont _)`):
    - Stuck, matching `StepEvalStmt` where a function body only returns via `Outcome.ret` or `Outcome.panic`.

---

## 4. State Representation (`RtState`)

### Decision: `RtState` as `(FnEnv, Mem)`
- `FnEnv` is a finite map `FunName ⇀_fin FunDecl` (`Std.ExtTreeMap FunName FunDecl compare`).
- `Prog.toFnEnv (prog : Prog) : FnEnv` converts a `PL.Prog` into a `FnEnv` such that `PartialMap.get? (Prog.toFnEnv prog) f = prog.findFun? f` (preserving first-match semantics of `Prog.findFun?`).
- `Mem` is the existing CompCert-style memory `BlockId ⇀_fin PLVal` (`Std.ExtTreeMap BlockId PLVal compare`) from `PL/Semantics.lean`.
- `RtState` is a structure `{ fns : FnEnv, heap : Mem }`. All `BaseStep` transitions leave `σ.fns` unchanged.

---

## 5. Iris Ghost State & Resource Algebras

### Decision: Three `GhostMapG` Instances Over `RtState`
To give a clean, ergonomic Iris instantiation with `dfrac`tional ownership and CompCert-style block/cell separation, we use `Iris.Instances.Lib.GhostMap` (`GhostMapG`):

1. **Function Points-To (`f ↦fn fd`)**:
   - Backed by `GhostMapG GF FunName FunDecl FnEnvF` at ghost name `γfn`.
   - The state interpretation holds the authoritative map with discarded fraction (`γfn ↪●MAP{.discard} σ.fns`), or standard `γfn ↪●MAP σ.fns` while each `f ↦fn fd` is `γfn ↪◯MAP[f]{.discard} fd`.
   - Persistent (`Persistent (f ↦fn fd)`) and timeless.
2. **Block Size Token (`bi ↦sz{dq} sz`)**:
   - Backed by `GhostMapG GF BlockId Nat MemF` at ghost name `γsz`.
   - The state interpretation holds `γsz ↪●MAP (heapBlockSizes σ.heap)`, where `heapBlockSizes` maps each allocated block `bi ↦ vs` in `σ.heap` to `vs.length`.
   - Fractional (`Fractional (fun q => bi ↦sz{.own q} sz)`), timeless, and **not** persistent (Unless explicitly discarded via `DFrac.discard`), allowing blocks to be deallocated (`bi` removed from `heapBlockSizes`) and block IDs to be reused if desired.
3. **Cell Points-To (`addr ↦cell{dq} c`) & Slice Points-To (`addr ↦slice{dq} vs`)**:
   - Backed by `GhostMapG GF Addr Cell AddrMapF` at ghost name `γcell`.
   - `Addr` is equipped with a lexicographic `Ord`, `TransOrd`, and `LawfulEqOrd` so `AddrMapF := fun V => Std.ExtTreeMap Addr V compare` is a `LawfulFiniteMap AddrMapF Addr`.
   - The state interpretation holds `γcell ↪●MAP (heapCells σ.heap)`, where `heapCells` maps every valid address `⟨bi, off⟩` (with `0 ≤ off < vs.length` for `σ.heap.get? bi = some vs`) to `vs[off.toNat]`.
   - `addr ↦cell{dq} c` is `γcell ↪◯MAP[addr]{dq} c`.
   - `addr ↦slice{dq} vs` is the separating conjunction `[∗ list] i ↦ c ∈ vs, (addr.shift i) ↦cell{dq} c` (together with `0 ≤ addr.offset`), which naturally splits and combines along `List.append` and matches `readSlice` / `writeSlice`!
   - Wait: Notice an important detail about `readSlice` and `writeSlice` in `PL`!
     In `PL/Semantics.lean`:
     ```lean
     def State.readSlice (Ω : State) (addr : Addr) (sz : Nat) : Option PLVal := do
       let block ← Ω.getMem? addr.blockId
       let off ← addr.offset.toNat'
       if off + sz ≤ block.length then
         some ((block.drop off).take sz)
       else none
     ```
     When `sz > 0`, owning `addr ↦slice{dq} vs` with `vs.length = sz` (and `0 ≤ addr.offset`) already guarantees that every cell `⟨addr.blockId, addr.offset + i⟩` for `0 ≤ i < sz` exists in `heapCells σ.heap`, which implies `addr.blockId` is allocated and `off + sz ≤ block.length`!
     What when `sz = 0` (`readSlice addr 0` or `writeSlice addr []`)?
     When `sz = 0`, `addr ↦slice{dq} []` is `emp`, which contains no cells! In `PL`, `readSlice addr 0` still checks `let block ← Ω.getMem? addr.blockId; let off ← addr.offset.toNat'; if off + 0 ≤ block.length`.
     And that is **precisely why the block size token `bi ↦sz{dq} bsz` is needed** (in addition to deallocation)! When `sz = 0` (or for `Stmt.output`), `bi ↦sz{dq} bsz` with `0 ≤ addr.offset ≤ bsz` proves that block `bi` is allocated and `addr.offset` is within bounds `[0, bsz]`! And when `sz > 0`, `addr ↦slice{dq} vs` alone suffices (or can be combined with `bi ↦sz{dq} bsz`).
     This confirms why the three ghost resources (`↦fn`, `↦sz`, `↦cell`) fit together so harmoniously!

---

## 6. Equivalence & Determinacy Proof Architecture (`Equivalence.lean`)

### Decision: Inversion Lemmas on Multi-Step Traces (`Steps`) via Context Lifting
To prove backward simulation (from `Steps k (toRuntimeStmt ...) σ (.val v) σ'` to `∃ n, StepEvalStmt prog n Ω s (.done r Ω')`) and forward divergence (`Diverges prog Ω s → SmallStepDiverges ...`), we establish clean, compositional multi-step inversion lemmas in `LeanDev/PL/Iris/Equivalence.lean`:
- **`Steps.fillItem_val_inv`**: Any reduction trace from `Ki.fillItem e` to a value `.val w` splits into `Steps k₁ e σ (.val v) σ₁` followed by `Steps k₂ (Ki.fillItem (.val v)) σ₁ (.val w) σ'` with `k = k₁ + k₂`.
- **`Steps.fillItem_step_inv`**: Any `k`-step trace from `Ki.fillItem e` either stays inside `Ki.fillItem e'` for all `k` steps, or reaches `.val v` in `k₁ ≤ k` steps and continues from `Ki.fillItem (.val v)` for the remaining `k - k₁` steps.
- **`SmallStepDiverges.of_fillItem` / `SmallStepDiverges.of_steps`**: Divergence lifts through evaluation context items and prefixes of reduction steps.

### Decision: Relating Fuel-Indexed `Diverges` and Infinite Small-Step Traces (`SmallStepDiverges`)
- **Backward Divergence (`smallStepDiverges_to_diverges`)**:
  - Suppose `SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)`.
  - For any fuel `n`, we prove `StepEvalStmt prog n Ω s .div` by strong induction on `n` and structural induction on `s` (`stepEvalStmt_div_of_steps`), using `Steps.no_steps_gt_of_val` (from small-step determinacy!) to rule out any sub-computation terminating when a longer trace requires it to keep stepping.
- **Forward Divergence (`diverges_to_smallStepDiverges`)**:
  - Suppose `Diverges prog Ω s` (`∀ n, StepEvalStmt prog n Ω s .div`).
  - We prove that for every target step count `k`, executing with fuel `n = k + 1` produces at least `k` small-step reductions (`steps_of_stepEvalStmt_div`), because every recursive `StepEvalStmt` call or loop iteration that consumes 1 unit of fuel performs at least 1 `HeadStep` (`callS` or `loopContZeroS`).

---

## 7. Iris Program Logic, `TWP` & `WP` Rules, and Adequacy (`WeakestPre.lean`)

### Decision: Compositional `TWP` and `WP` Specifications for Effects and Calls
In `LeanDev/PL/Iris/WeakestPre.lean`:
- **Pure and Structural Rules**:
  - `twp_val`/`wp_val`, `twp_bind_fillItem`/`wp_bind_fillItem`, `twp_pure_step`/`wp_pure_step`, `twp_proj`/`wp_proj`, `twp_splat`/`wp_splat`, `twp_unop`/`wp_unop`, `twp_binop`/`wp_binop`, `twp_seq_val`/`wp_seq_val`, `twp_ite_true`/`wp_ite_true`, `twp_ite_false`/`wp_ite_false`.
- **Effect Bubbling and Loop Catching Rules**:
  - `twp_bubble_eff`/`wp_bubble_eff`: Any `.eff eff` inside a bubbling context item `Ki` (`Ki.isBubbleCtx = true`) steps in one `PureExec` step to `.val (.eff eff)`.
  - `twp_seq`/`wp_seq`: Compositional rule for `Expr.seq e₀ e₁` that branches on the `RtVal` outcome `w` of `e₀`: if `w = .val _`, it transitions to `e₁`; if `w = .eff eff`, it bubbles directly to `Φ (.eff eff)`.
  - `twp_loop_brk_zero`/`wp_loop_brk_zero`, `twp_loop_brk_succ`/`wp_loop_brk_succ`, `twp_loop_cont_zero`/`wp_loop_cont_zero`, `twp_loop_cont_succ`/`wp_loop_cont_succ`, `twp_loop_panic`/`wp_loop_panic`, `twp_loop_ret`/`wp_loop_ret`, and `twp_callWrap_panic`/`wp_callWrap_panic`.
- **Heap Rules**:
  - `twp_load`/`wp_load`, `twp_load_cell`/`wp_load_cell`, `twp_load_with_size`/`wp_load_with_size`: Loading a slice of size `sz > 0` using `(addr ↦slice{dq} vs)` (or a single cell / dereference with `twp_load_cell`/`wp_load_cell`, or any size `sz ≥ 0` including `sz = 0` with `twp_load_with_size`/`wp_load_with_size` using `(addr.blockId ↦sz{dq'} bsz)`).
  - `twp_store`/`wp_store`, `twp_store_cell`/`wp_store_cell`: Storing a non-empty value `v` to `addr` using exclusive `(addr ↦slice vs₀)`, updating to `(addr ↦slice v)`.
  - `twp_output`/`wp_output`: Proving `Stmt.output` safety using `(addr.blockId ↦sz{dq} bsz)` with `0 ≤ addr.offset ≤ bsz`.
- **Function Call and Frame Cleanup Rules**:
  - `twp_call`/`wp_call`: Given persistent `(fnName ↦fn fd)`, steps `.call fnName (valExprs argVals)` to `.callWrap (paramBlocks ++ localBlocks') retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body)`, handing the user:
    - `(retBlock ↦sz fd.retSz)` and `(⟨retBlock, 0⟩ ↦slice List.replicate fd.retSz .bot)` for the return variable, and
    - `ownBlocks (paramBlocks.zip argVals ++ localBlocks'.zip ...)` for all parameter and local blocks.
  - `twp_callWrap_ret`/`wp_callWrap_ret`: Given `(retBlock ↦sz retSz)`, `(⟨retBlock, 0⟩ ↦slice vRet)`, and `ownBlocks bvs` for `localBlocks`, deallocates the call frame on `.val (.eff .ret)` and returns `.val vRet`.
- **Partial and Total Adequacy (`pl_adequacy_*`, `pl_twp_adequacy_*`)**:
  - Connects Iris `WP` and `TWP` proofs over `PLSubG GF` directly to `Steps` in the small-step semantics and, via `stepEvalStmt_done_iff_steps`, to `StepEvalStmt` in the big-step `PL` semantics (including `pl_twp_adequacy_bigStep` for arbitrary `Outcome`s and `pl_twp_adequacy_bigStep_panic` for proving guaranteed panics).

