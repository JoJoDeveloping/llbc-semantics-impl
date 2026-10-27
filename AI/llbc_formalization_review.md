# LLBC, PL, and LLBC# Formalization Review (`lean-dev/LeanDev/` vs. `src/` and `pdf/`)

This document summarizes the correspondence between:
1. The Lean 4 formalizations in `lean-dev/LeanDev/LLBC/`, `lean-dev/LeanDev/Simulations/`, `lean-dev/LeanDev/PL/`, and `lean-dev/LeanDev/LLBCSharp/`,
2. The Rust reference interpreter in `src/llbc/`, and
3. The paper formalizations in `pdf/rules.pdf` (`pdf/rules.tex`) and the LLBC paper `pdf/2404.02680.pdf` (*Sound Borrow-Checking for Rust via Symbolic Semantics*, arXiv:2404.02680v2).

> **Build & Proof Status**: All 118 build jobs in `lean-dev` compile cleanly (`lake build` exits with code 0) with **zero `sorry`s** across the entire `lean-dev/LeanDev/` codebase.

---

## 1. LLBC Function Call & Type Annotation Correspondence (`lean-dev/LeanDev/LLBC` vs. `pdf/2404.02680.pdf`)

Function calls are specified in `pdf/2404.02680.pdf` across:
- **Figure 7 (p. 15)**: Core step-indexed call rule `E-Step-Call` and `E-Output`,
- **Figure 12 (p. 32)**: Syntax of statements (`p := f(op⃗)`), function declarations (`FunDecl`), and programs (`Prog`),
- **Figure 13 (p. 33)**: Runtime environments `Ω = (stack, env)` where `stack : [[x]]` is a list of call frames,
- **Figure 16 (p. 35)**: Full rules `E-Call`, `E-PushStack`, `E-PopStack`, and `E-Return`.

### 1.1 Verified Correspondence & Resolved Issues

1. **[Resolved] Ambient `Prog` lookup for `Stmt.call` (`prog.findFun? fnName = some fd`, Fig. 12 & Fig. 16)**
   - Across `LeanDev.LLBC` ([`LLBC/Syntax.lean`](../lean-dev/LeanDev/LLBC/Syntax.lean#L236)), `LeanDev.PL` ([`PL/Syntax.lean`](../lean-dev/LeanDev/PL/Syntax.lean#L244)), and `LeanDev.LLBCSharp` ([`LLBCSharp/Syntax.lean`](../lean-dev/LeanDev/LLBCSharp/Syntax.lean#L233)), `Stmt.call` is now `| call (dest : Place) (fnName : FunName) (args : List Operand)`, matching Figure 12 (`p := f(op⃗)`).
   - [`StepEvalStmt`](../lean-dev/LeanDev/LLBC/Semantics.lean#L430) and [`Diverges`](../lean-dev/LeanDev/LLBC/Semantics.lean#L583) in `LLBC`, `PL`, and `LLBCSharp` are parameterized by `(prog : Prog)`, and `callRet` / `callPanic` / `callDiv` look up `hfd : prog.findFun? fnName = some fd` in the ambient program context (supporting recursive and mutually recursive functions, with termination/divergence tracked by step fuel `n + 1 → n`).
   - All compilation passes ([`compileToHLPLProg_findFun?`](../lean-dev/LeanDev/LLBC/Compilation.lean#L129-L138), [`PL.compileProg_findFun?`](../lean-dev/LeanDev/PL/Compilation.lean#L146-L156), [`LLBCSharp.compileProg_findFun?`](../lean-dev/LeanDev/LLBCSharp/Translation.lean#L460-L470)) commute with `findFun?` and thread `prog` through every forward/backward simulation and bisimulation theorem.

2. **[Resolved] Static type annotations and word-size invariants (`Place.ty`, `Val.sizeof`, `Ty.sizeof`)**
   - Base places `.var x τ`, sum injections `.left v τ₁` / `.right v τ₀`, bottom values `.bot τ`, mutable loans `.loanMut ℓ τ`, and function declarations (`params : List (Var × Ty)`, `locals : List (Var × Ty)`, `retTy : Ty`) carry explicit `Ty` annotations across `LLBC`, `PL`, and `LLBCSharp`, enabling `Place.ty` and `Val.sizeof` to enforce exact word-size preservation across moves, borrows, assignments, reorganizations, and `PL` memory block reads/writes.

3. **[Resolved] Frame variable deallocation on call return (`DropVars` & `PopReturn` vs. `E-PopStack`)**
   - [`DropVars`](../lean-dev/LeanDev/LLBC/Semantics.lean#L397-L408) overwrites each `(x, τ) ∈ fd.params ++ fd.locals` with `.bot τ`, saves the old value `v_p` into a fresh `.unnamed u`, and **erases `.var x` from `Ω`** (`(Ω₁.set (.unnamed u) v_p).erase (.var x)`).
   - [`PopReturn`](../lean-dev/LeanDev/LLBC/Semantics.lean#L411-L421) moves `v_ret` out of `fd.retVar` (enforcing `v_ret.canMove m`), **erases `.var fd.retVar` from `Ω₁`** (`Ω₁.erase (.var fd.retVar)`), and assigns `dest := v_ret`.
   - Because all callee variables `(fd.retVar, fd.retTy) :: (fd.params ++ fd.locals)` are erased (`= none`) upon return, sequential calls and calls inside `Stmt.loop` no longer get stuck on the freshness checks in `PassArgs` / `InitVars` (provided caller and callee variable names are disjoint).
   - Validity preservation across frame erasure is proven in [`State.WF.erase_of_bot`](../lean-dev/LeanDev/LLBC/Validity.lean#L2585-L2609), [`DropVars.preserves_wf`](../lean-dev/LeanDev/LLBC/Validity.lean#L2732-L2746), and [`PopReturn.preserves_wf`](../lean-dev/LeanDev/LLBC/Validity.lean#L2748-L2760).

4. **[Resolved] Evaluation of `PassArgs` before `InitVars` (`E-Step-Call` & `E-PushStack`)**
   - In [`StepEvalStmt.callRet`](../lean-dev/LeanDev/LLBC/Semantics.lean#L552-L561), [`StepEvalStmt.callPanic`](../lean-dev/LeanDev/LLBC/Semantics.lean#L564-L571), and [`StepEvalStmt.callDiv`](../lean-dev/LeanDev/LLBC/Semantics.lean#L574-L580), [`PassArgs`](../lean-dev/LeanDev/LLBC/Semantics.lean#L386-L394) runs *before* [`InitVars`](../lean-dev/LeanDev/LLBC/Semantics.lean#L377-L383). Each parameter `.var x` is bound directly to its evaluated argument value `v` (`Ω₁.set (.var x) v` with `Ω₁ (.var x) = none`), and `InitVars` only initializes `(fd.retVar, fd.retTy) :: fd.locals` to `.bot τ`, avoiding extra `.unnamed u ↦ .bot` bindings.

5. **Step-indexed fuel & control-flow outcomes (`E-Step-Call` in Fig. 7 & `E-Call` in Fig. 16)**
   - Fuel is decremented from `n + 1` to `n` when entering the callee `fd.body`, and only `.done .ret`, `.done .panic`, and `.div` outcomes propagate across the call boundary.

### 1.2 Remaining Design Differences in `LLBC` Function Calls

1. **Flat `Var` namespace across call frames (`hfresh : Ω₁ (.var x) = none`)**
   - Rather than maintaining an explicit stack of shadowed variable maps `(stack, env)`, caller and callee variables share a flat `Var` map (`hfresh : Ω₁ (.var x) = none` in `PassArgs` and `InitVars`), assuming α-renamed/disjoint variable names between active frames on the call stack.
2. **Interleaved binding in `PassArgs.cons`**
   - [`PassArgs.cons`](../lean-dev/LeanDev/LLBC/Semantics.lean#L389-L394) binds parameter `x_j` in `Ω₁` before evaluating `op_{j+1}`; for well-scoped calls where caller argument operands do not mention callee parameter names, this coincides with evaluating all `args` before `push_stack`.

---

## 2. Pointer Language Review (`lean-dev/LeanDev/PL` vs. `pdf/2404.02680.pdf`)

`PL` is specified in `pdf/2404.02680.pdf` across Sections 3.3–3.4 (pp. 14–15) and Appendix B, Figures 25–34 (pp. 49–59).

### 2.1 Verified Correspondence & Resolved Issues

1. **[Resolved] Callee block deallocation in `DropVars` and `PopReturn` (`PL-E-PopStack`, Fig. 30)**
   - [`State.deallocVar`](../lean-dev/LeanDev/PL/Syntax.lean#L451-L452) (`(Ω.eraseEnv x).eraseMem bi`) removes variable `x` from `Ω.env` **and** deallocates block `bi` from `Ω.mem`.
   - [`PL.DropVars`](../lean-dev/LeanDev/PL/Semantics.lean#L521-L528) deallocates each `x ∈ params ++ locals` and its block `bi` via `Ω₀.deallocVar x bi`.
   - [`PL.PopReturn`](../lean-dev/LeanDev/PL/Semantics.lean#L544-L550) reads `v_ret` from `retVar`, deallocates `retVar` and `bi_ret` via `Ω₁.deallocVar retVar bi_ret`, and writes `v_ret` to `dest` in the deallocated state.
   - [`PL.PassArgs`](../lean-dev/LeanDev/PL/Semantics.lean#L499-L506) runs before [`PL.InitVars`](../lean-dev/LeanDev/PL/Semantics.lean#L481-L487) and allocates each parameter block directly to `v` (`Ω₁.allocVar x v`).
   - In [`PL/Simulation.lean`](../lean-dev/LeanDev/PL/Simulation.lean), [`deallocVar_preserves_compat_and_conc`](../lean-dev/LeanDev/PL/Simulation.lean#L1437-L1540), [`dropVars_preserves_pl_hlpl_rel`](../lean-dev/LeanDev/PL/Simulation.lean#L1542-L1582), and [`popReturn_preserves_pl_hlpl_rel`](../lean-dev/LeanDev/PL/Simulation.lean#L1585-L1603) restrict `blockof` via [`eraseBlockof`](../lean-dev/LeanDev/PL/Simulation.lean#L63-L65), matching the paper's proof of Theorem B.2 (p. 59).

2. **[Resolved] Documentation of the 4th `compatible` premise (`Figure 33`, p. 54)**
   - [`CompatibleStrict`](../lean-dev/LeanDev/PL/Simulation.lean#L113-L122) extends [`Compatible`](../lean-dev/LeanDev/PL/Simulation.lean#L98-L108) with `ptr_has_loc` (the 4th premise of Figure 33 stating that every `ptr ℓ` in `Ω_hlpl` has `addrof ℓ = some ⟨bi, fs⟩` pointing to an active `loc ℓ v`), while `PLHLPLRel` uses `Compatible` (which is sufficient for the forward simulation proofs).

3. **Complete Determinism and End-to-End Simulation (`LLBC` → `HLPL+` → `HLPL` → `PL`)**
   - [`StepEvalStmt.deterministic`](../lean-dev/LeanDev/PL/Semantics.lean#L806-L1005) and [`StepEvalStmt.mono_done`](../lean-dev/LeanDev/PL/Semantics.lean#L718-L804) in `PL/Semantics.lean` are completely proven.
   - Lemmas B.3–B.7, Theorem B.2 ([`forward_simulation_hlpl_to_pl`](../lean-dev/LeanDev/PL/Simulation.lean#L1757-L1767)), and Theorem 3.4 ([`diverges_hlpl_to_pl`](../lean-dev/LeanDev/PL/Simulation.lean#L1773-L1781)) in `PL/Simulation.lean` are completely proven and composed in [`LeanDev.lean`](../lean-dev/LeanDev.lean#L15-L45) ([`forward_simulation_llbc_to_pl`](../lean-dev/LeanDev/LeanDev.lean#L15-L31) and [`diverges_llbc_to_pl`](../lean-dev/LeanDev/LeanDev.lean#L36-L44)).

---

## 3. Symbolic Borrow-Checking Language Review (`lean-dev/LeanDev/LLBCSharp` vs. `pdf/2404.02680.pdf`)

`LLBC#` and `LLBC+` are specified in `pdf/2404.02680.pdf` across Section 4 (pp. 15–22) and Appendices C & D, Figures 35–44 (pp. 59–80).

### 3.1 Verified Correspondence & Resolved Issues

1. **[Resolved] `InitSym`, `FinalSym`, and Multiset Abstraction Values (`StateRel.absPerm`)**
   - [`InitSym`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1083-L1095) and [`FinalSym`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1101-L1107) construct the initial and target symbolic states `Ω₀` and `Ω₁` for [`FunBorrowSpec`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1111-L1115) using [`InitExternList`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L863-L870), [`ProjOutputList`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L824-L831), and [`ProjOutput`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L790-L820), sharing the same `absIds`, external borrows `A_ext`, and `canEnd := Bool.false` between `Ω₀` and `Ω₁`.
   - [`StateRel.absPerm`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L340-L343) adds value-list permutation (`A.vals.Perm vals'`) inside region abstractions, giving `RegionAbs.vals` multiset (bag) semantics modulo `StateRel` (`≤`) while preserving multiplicity and positional hole indexing (`Hole.abs`).
   - Hole relocation and operational preservation across `StateRel.absPerm` are proven in:
     - [`State.lookup_update_of_perm_absVals`](../lean-dev/LeanDev/LLBCSharp/Holes.lean#L384-L517), [`ResolvePlace.of_perm_absVals`](../lean-dev/LeanDev/LLBCSharp/Holes.lean#L622-L780), and [`ReadPlace.of_perm_absVals`](../lean-dev/LeanDev/LLBCSharp/Holes.lean#L784-L791) in `LLBCSharp/Holes.lean`,
     - [`StateRel.lookup_update_of_absPerm`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L454-L477), [`StateRel.resolvePlace_of_absPerm`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L481-L509), [`StateRel.readPlace_of_absPerm`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L512-L516), [`StateRel.absPerm_append_comm`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L520-L526), and [`StateRel.absEndDupSharedBorrow_nonAdj`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L531-L553) in `LLBCSharp/Refinement.lean`,
     - [`CopyVal.of_perm_absVals`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L1207-L1218), [`EvalOp.of_perm_absVals`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L1251-L1285), and [`EvalRval.of_perm_absVals`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L1296-L1409) in `LLBCSharp/Simulation.lean`.

2. **[Resolved] Ending shared loans inside region abstractions (`Reorg.endSharedLoan`, Fig. 36)**
   - [`Reorg.endSharedLoan`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L324-L328) no longer restricts `h.insideAbs = Bool.false`, allowing shared loans inside region abstractions to be ended once all corresponding `borrow^{s,r} ℓ` have ended (matching Section 4.1, p. 17 and Figure 36, p. 61).

3. **[Resolved] Disjointness of fresh IDs across pairs and lists (`ProjOutput`, `InitExtern`, `InstSig`, `ToAbs`)**
   - [`DisjProjOutput`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L736-L741), [`DisjProjOutputList`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L745-L750), and [`DisjAbsLoan`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L753-L754) enforce pairwise disjoint symbolic value IDs and loan IDs in [`ProjOutput.pair`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L798-L802), [`ProjOutputList.cons`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L827-L831), [`InitExtern.pair`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L841-L845), [`InitExternList.cons`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L866-L870), and [`InitSym.mk`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1091-L1092).
   - [`InstSig.mk`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L877) and [`InitSym.mk`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1088) enforce `hnodupAbs : absIds.Nodup`.
   - [`ToAbs.pair`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L61-L65) and [`StateRel.toAbs`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L173-L178) enforce pairwise distinct `absId`s ([`ToAbs.nodup_absId`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L91-L102)).

4. **[Resolved] Vector of shared borrows in `Le-Reborrow-SharedLoan-Vec` and `Le-Reborrow-SharedBorrow-Vec` (`Figure 37`)**
   - [`StateRel.reborrowSharedLoanVec`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L247-L259) and [`StateRel.reborrowSharedBorrowVec`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L296-L307) use [`State.lookupAll`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L15-L16) and [`State.updateAll`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L19-L24) to support reborrowing an arbitrary list of shared-borrow holes `hs_bor : List Hole`.

5. **[Resolved] Loop rules in `SymEvalStmt`, `Translation.lean` coincidence proofs, and `LLBCSharp/Simulation.lean`**
   - [`SymEvalStmt`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L995-L1025) includes loop evaluation rules (`loopBreakInner`, `loopBreakOuter`, `loopContinueInner`, `loopContinueOuter`, `loopPanic`, `loopReturn`).
   - [`Translation.lean`](../lean-dev/LeanDev/LLBCSharp/Translation.lean) (2,593 lines, 0 `sorry`s) proves two-way operational equivalence between `LeanDev.LLBC` (`.llbc`) and `LeanDev.LLBCSharp` (`.llbc`) for `ResolvePlace`, `ReadPlace`, `CopyVal`, `EvalOp`, `EvalRval`, `Reorg`, [`StepEvalStmt`](../lean-dev/LeanDev/LLBCSharp/Translation.lean#L2553-L2579), and [`Diverges`](../lean-dev/LeanDev/LLBCSharp/Translation.lean#L2581-L2591).
   - [`LLBCSharp/Simulation.lean`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean) (1,146 lines, 0 `sorry`s) proves stability of `.llbc` inside `.llbcPlus` on concrete states ([`stepEvalStmt_llbcPlus_iff_llbc`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L650-L653)), equivalence with `LeanDev.LLBC` ([`stepEvalStmt_llbcPlus_done_compile_iff`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L666-L673)), and forward/backward simulation between `SymEvalStmt` and `StepEvalStmt` on concrete call-free statements ([`StepEvalStmt.to_symEvalStmt`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L843-L927), [`SymEvalStmt.to_stepEvalStmt_of_isConcrete`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L934-L1125)).

---

### 3.2 Remaining Proofs for General Symbolic Simulation (Appendices C & D)
- While `LLBCSharp/Simulation.lean` proves stability on concrete states (`stepEvalStmt_llbcPlus_iff_llbc`), simulation between `SymEvalStmt` and `StepEvalStmt` on concrete call-free statements, and forward simulation across `StateRel.absPerm`, the remaining theorems from Appendices C & D of `pdf/2404.02680.pdf` (if desired for the full symbolic borrow-checker soundness theorem) are:
  1. **Appendix C (`LLBC+` Forward Simulation)**: Lemma C.1 (`Rvalue-Preserves-LLBC+-Rel`), Lemma C.2 (`Assign-Preserves-LLBC+-Rel`), Lemma C.3 (`Reorg-Preserves-LLBC+-Rel`), and Theorem C.4 (`Eval-Preserves-LLBC+-Rel`) over arbitrary `LLBC+` states related by `StateRel`.
  2. **Appendix D (`LLBC#` → `LLBC+` Framing & Modular Calls)**: Substitution lemmas (D.1–D.2), Frame rules for `StateRel` and `StepEvalStmt .llbcPlus` (D.3–D.4), signature framing lemmas (D.6–D.7), Theorem 4.1 (`BorrowChecks` soundness for `LLBC`), and Theorem 4.2 (backward simulation `PL` → `LLBC` for borrow-checked programs).

---

## 4. Independently Verified Previously Resolved Issues (`LLBC` vs. `src/` and `pdf/rules.pdf`)

All four previously resolved issues were independently re-verified in the current codebase:

### 4.1 [Verified] `canOverwriteInAssign` in LLBC Mode: Outer Loan Check (`src/llbc/interp/mod.rs`)
- [`Value::has_outer_loan`](../src/llbc/interp/mod.rs#L95-L102) and `assert!(!vp.has_outer_loan())` in [`Interp::exec_stmt` (`Statement::Assign`)](../src/llbc/interp/mod.rs#L217) match [`Val.hasOuterLoan`](../lean-dev/LeanDev/LLBC/Syntax.lean#L277-L281) and [`Val.canOverwriteInAssign`](../lean-dev/LeanDev/LLBC/Syntax.lean#L300-L303).

### 4.2 [Verified] Extensional `State` Representation (`LLBC/Syntax.lean`)
- [`State`](../lean-dev/LeanDev/LLBC/Syntax.lean#L365-L382) is represented as `Std.ExtTreeMap Ident Val compare` with extensional equality [`State.ext`](../lean-dev/LeanDev/LLBC/Syntax.lean#L381-L382) (and likewise in [`PL.State`](../lean-dev/LeanDev/PL/Syntax.lean#L455-L463) and [`LLBCSharp.State`](../lean-dev/LeanDev/LLBCSharp/Syntax.lean#L453-L457)).

### 4.3 [Verified] Explicit `LangMode` Guard on `.loc` / `.ptr` via `State.WF` (`LLBC/Validity.lean`)
- [`Val.wf`](../lean-dev/LeanDev/LLBC/Validity.lean#L53-L59) forbids `.loc` and `.ptr`, [`State.WF.isLLBC`](../lean-dev/LeanDev/LLBC/Validity.lean#L2820) proves `Ω.WF → Ω.isLLBC`, and [`StepEvalStmt.preserves_wf`](../lean-dev/LeanDev/LLBC/Validity.lean#L2763-L2802) proves that all `.llbc` evaluations preserve `State.WF`.

### 4.4 [Verified] Equivalence of Single vs. Recursive `.loanShr` Unwrapping Under `State.WF` (`LLBC/Validity.lean`)
- [`State.WF.resolvePlaceIn_unwraps_at_most_one_loanShr`](../lean-dev/LeanDev/LLBC/Validity.lean#L2826) and [`Val.stripLoansAndLocs_of_wf`](../lean-dev/LeanDev/LLBC/Validity.lean#L273-L281) prove that in any valid `.llbc` state (`Ω.WF`), unwrapping at most one `.loanShr` (as in Rust's [`path_to_omegahole`](../src/llbc/interp/places.rs#L42-L50) and [`Value::strip_one_loan`](../src/llbc/interp/mod.rs#L54-L59)) is equivalent to recursive `.loanShr` unwrapping.

---

## 5. Minor / Expected Differences (No Action Required)

1. **Step-indexed Big-Step (`StepEvalStmt`) vs. Loop Fuel in Rust**:
   - Lean's [`StepEvalStmt`](../lean-dev/LeanDev/LLBC/Semantics.lean#L420-L570) decrements `n + 1 → n` on both `loopContinueInner` and `callRet`/`callPanic`/`callDiv`, returning `.div` when `n = 0` (matching Figure 7 of `pdf/2404.02680.pdf`).
   - Rust's [`Interp::exec_stmt`](../src/llbc/interp/mod.rs#L225-L239) decrements `self.loop_fuel` on `ExecResult::Continue(0)`.
2. **Explicit Reorganizations in Rust vs. Implicit `E-Step-Reorg` in Lean**:
   - In Lean, [`StepEvalStmt.reorg`](../lean-dev/LeanDev/LLBC/Semantics.lean#L426-L429) (and `SymEvalStmt.reorg`) is an implicit structural rule matching `E-Reorg` in the paper, whereas the Rust interpreter executes explicit `Statement::Reorg(r)` AST nodes.
3. **Integer Domain**:
   - Lean uses mathematical integers (`Int`), whereas Rust uses `isize`.
