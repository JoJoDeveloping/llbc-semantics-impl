# LLBC Formalization Correspondence Review (`lean-dev/LeanDev/LLBC`, `src/`, `pdf/`)

This document summarizes the problems and discrepancies identified when reviewing the Lean formalization in `lean-dev/LeanDev/LLBC/` (for `LangMode.llbc`) against the reference Rust interpreter in `src/` and the inference rules in `pdf/rules.pdf` (`pdf/rules.tex`).

---

## 1. Substantive Discrepancies & Modeling Issues

### 1.1 Missing Recursion in Rust's `Value::has_outer_loan` (`E-Assign`)

* **Broken Location**:
  * Rust: `src/llbc/interp/mod.rs` (`Value::has_outer_loan`, lines 98–104; called in `Interp::exec_stmt` for `Statement::Assign` at line 219)
  * Paper (informal prose): `pdf/rules.tex` (`E-Assign`, line 581: `$v_p \text{ has no outer } \loansm$`, used without a formal inductive definition in Figures 1–5)
* **Correct Location**:
  * Lean: `lean-dev/LeanDev/LLBC/Syntax.lean` (`Val.hasOuterLoan`, lines 203–207; used by `Val.canOverwriteInAssign` at lines 217–220 and `StepEvalStmt.assign` in `lean-dev/LeanDev/LLBC/Semantics.lean`, lines 429–436)
* **Problem**:
  In `E-Assign`, overwriting the value $v_p$ at place $p$ is only permitted when $v_p$ contains no outer loans ($\mathsf{loan}^{s,m}$ not nested beneath a mutable borrow indirection $\mathsf{borrow}^m$). In Lean, `Val.hasOuterLoan` recursively traverses owned sum and pair constructors (`.left`, `.right`, `.pair`) and stops at `.borrowMut`. In Rust, `Value::has_outer_loan` only checks the top-level constructor (`Value::LoanMut(_)` | `Value::LoanShr(_, _)`), returning `false` for `Value::Left`, `Value::Right`, and `Value::Pair`.
  * *Counterexample*: After `x := (0, 1); py := &mut (x.fst)`, `x` holds `Pair(LoanMut(ℓ), Int(1))`. Executing `x := (2, 3)` succeeds in the Rust interpreter (moving `Pair(LoanMut(ℓ), Int(1))` into an anonymous variable `_u` while `py` remains live), whereas Lean (and LLBC/HLPL semantics) rejects it.
* **Suggested Fix**:
  Update `Value::has_outer_loan` in `src/llbc/interp/mod.rs` to recurse through `Left`, `Right`, and `Pair` (matching `Val.hasOuterLoan` in `lean-dev/LeanDev/LLBC/Syntax.lean`):
  ```rust
  pub fn has_outer_loan(&self) -> bool {
      match self {
          Value::LoanMut(_) | Value::LoanShr(_, _) => true,
          Value::Left(v) | Value::Right(v) => v.has_outer_loan(),
          Value::Pair(v1, v2) => v1.has_outer_loan() || v2.has_outer_loan(),
          Value::Unit
          | Value::True
          | Value::False
          | Value::Int(_)
          | Value::Bottom
          | Value::BorrowMut(_, _)
          | Value::BorrowShr(_)
          | Value::BorrowRes(_) => false,
      }
  }
  ```
  In `pdf/rules.tex` (Figure 5), add the formal definition of "outer $\mathsf{loan}^{s,m}$" (or $\mathsf{has\_outer\_loan}(v)$) to match `Val.hasOuterLoan`.

---

### 1.2 `State` in Lean Is Not Restricted to Finite Partial Maps (`id ⇀_fin v`)

* **Broken Location**:
  * Lean: `lean-dev/LeanDev/LLBC/Syntax.lean` (`abbrev State := Ident → Option Val`, line 279; see also `State.isLLBC`, lines 287–288, and `ValStateRel` in `lean-dev/LeanDev/LLBC/Semantics.lean`, lines 641–643)
* **Correct Location**:
  * Paper: `pdf/rules.tex` (Figure 1, line 155: $\Omega ::= id \rightharpoonup_{\mathrm{fin}} v$)
  * Rust: `src/llbc/state.rs` (`pub type Env = HashMap<EnvVar, Rec<Value>>`, line 39; `State::fresh_unnamed`, lines 48–60)
* **Problem**:
  `State` in Lean is an arbitrary function `Ident → Option Val` with no finiteness restriction on its domain. Consequently, an arbitrary state `Ω : State` may map all infinitely many `Unnamed` (`Nat`) keys to `some v` (or contain all infinitely many `Loan` (`Nat`) IDs simultaneously):
  1. Existence of a fresh anonymous variable `Ω'' (.unnamed u) = none` in `StepEvalStmt.assign` (`Semantics.lean`, line 435) and existence of a fresh loan `Ω.FreshLoan ℓ` in `EvalRval.mutBorrow` (`Semantics.lean`, line 194) and `SharedLoanStep` (`Semantics.lean`, lines 156–158) cannot be proved for a general `Ω : State`.
  2. `ValStateRel` (`Semantics.lean`, lines 641–643) universally quantifies over `u : Unnamed` such that `Ω_l (.unnamed u) = none` and `Ω_r (.unnamed u) = none`, making `ValStateRel v_l Ω_l v_r Ω_r` vacuously `True` whenever all `Unnamed` keys are occupied.
* **Suggested Fix**:
  Either:
  1. Represent `State` using a finite map type (e.g. `Std.ExtDHashMap Ident (fun _ => Val)` or `Finmap`), **or**
  2. Keep `abbrev State := Ident → Option Val` for ergonomic point-updates (`State.set`) and add a finite-support predicate `State.IsFinite (Ω : State) : Prop`:
     ```lean
     def State.IsFinite (Ω : State) : Prop :=
       (∃ u_bound : Unnamed, ∀ u ≥ u_bound, Ω (.unnamed u) = none) ∧
       (∃ ℓ_bound : Loan, ∀ ℓ ≥ ℓ_bound, Ω.FreshLoan ℓ)
     ```
     (or `Set.Finite { id | (Ω id).isSome }`), which is trivially preserved by `State.set`, `State.erase`, and `State.update`.

---

### 1.3 Un-gated HLPL(+) Constructs When `LangMode` Is `.llbc`

* **Broken Location**:
  * Lean:
    * `lean-dev/LeanDev/LLBC/Semantics.lean`: `CopyVal` (lines 23–61), `Reorg` (`.endMutBorrow`, `.endSharedReservedBorrow`, `.endSharedLoan`, `.activateReserved` at lines 279–325), `MatchBranch` (lines 358–360)
    * `lean-dev/LeanDev/LLBC/Syntax.lean`: `Val.canTakeMutBor` (lines 159–164), `Val.canTakeImmBor` (lines 187–191), `Val.canEndMutBor` (lines 195–199), `Val.stripLoansAndLocs` (lines 252–254)
    * `lean-dev/LeanDev/LLBC/Holes.lean`: `ValStep.loc` (line 17), `ValStep.isBorrowed` (lines 23–25), `State.lookup` / `State.update` (lines 97–100, 129–132)
* **Correct Location**:
  * Paper: `pdf/rules.tex` (Figures 1–5)
  * Rust: `src/llbc/state.rs` (`Value`, lines 17–31) and `src/llbc/interp/holes.rs` (`ValueHole`, lines 9–16)
* **Problem**:
  Because `Val` and `ValStep` in Lean combine LLBC and HLPL(+) constructs into single inductive types, un-indexed helpers used by `.llbc` rules still accept `.loc` and `.ptr` when `LangMode` is `.llbc`:
  * `CopyVal` is not parameterized by `LangMode`, so `EvalOp.copy` and `StepEvalStmt.output` in `.llbc` mode accept `CopyVal.ptr` and `CopyVal.loc`.
  * `Val.canTakeMutBor`, `Val.canTakeImmBor`, and `Val.canEndMutBor` return `true` on `.ptr` and recurse through `.loc`.
  * `Val.stripLoansAndLocs` strips `.loc` in `MatchBranch` (`StepEvalStmt.matchSum`) even when `m = .llbc`.
  * `Reorg` in `.llbc` mode quantifies over arbitrary `h : Hole`, which permits `.loc` steps (and `ValStep.isBorrowed` returns `false` on `.loc`).
  While `.llbc` evaluation starting from a state satisfying `State.isLLBC` never introduces `.loc` or `.ptr`, `State.isLLBC` is not required by the `.llbc` rules and its preservation has not been proved (unlike `isHLPL` in `lean-dev/LeanDev/Simulations/HLPLPlusStability.lean`).
* **Suggested Fix**:
  1. Prove `State.isLLBC` preservation for `EvalOp .llbc`, `EvalRval .llbc`, `Reorg .llbc`, and `StepEvalStmt .llbc` (mirroring `HLPLPlusStability.lean`), and assume `Ω.isLLBC` in top-level `.llbc` theorems; **and/or**
  2. Parameterize `CopyVal` and `MatchBranch` (or `stripLoansAndLocs`) by `LangMode` (and optionally forbid `.loc` steps in `Hole` for `.llbc`).

---

### 1.4 Single vs. Repeated `loan^s` Unwrapping in `P-SharedLoan` and `E-Match`

* **Broken Location**:
  * Lean:
    * `lean-dev/LeanDev/LLBC/Holes.lean`: `ResolvePlaceIn.sharedLoan` (lines 287–291)
    * `lean-dev/LeanDev/LLBC/Syntax.lean`: `Val.stripLoansAndLocs` (lines 252–254, used by `MatchBranch` in `Semantics.lean`, lines 358–360)
* **Correct Location**:
  * Paper: `pdf/rules.tex` (`P-SharedLoan` in Figure 2, lines 216–221; `E-Match` in Figure 5, lines 561–568)
  * Rust: `src/llbc/interp/places.rs` (`State::path_to_omegahole`, lines 42–50) and `src/llbc/interp/mod.rs` (`Value::strip_one_loan`, lines 53–58, used in `Statement::Match` at line 199)
* **Problem**:
  * In `P-SharedLoan`, `pdf/rules.tex` (line 217) has premise $\Omega \vdash p \xRightarrow{\mathsf{imm}} h$ (`ResolvePlace`), and Rust (`places.rs`, lines 42–50) uses a single `if let` with `debug_assert!(!matches!(*val_now, Value::LoanShr(..)))`, unwrapping **at most one** `loan^s`. In Lean, `ResolvePlaceIn.sharedLoan` has premise `hp : ResolvePlaceIn m Ω .imm p h` ($\xrightarrow{\mathsf{imm}}$), allowing **arbitrarily many** nested `loan^s` unwrappings.
  * In `E-Match`, `pdf/rules.tex` (line 563) checks $v = C\ v' \lor v = \mathsf{loan}^s\ \ell\ (C\ v')$ and Rust calls `Value::strip_one_loan(v)`, unwrapping **at most one** `loan^s`. In Lean, `Val.stripLoansAndLocs` recursively strips **arbitrarily many** `loan^s` wrappers.
  * On reachable well-formed LLBC states, `SharedLoanStep` reuses an existing `loan^s` rather than wrapping a second `loan^s` directly around it, so all three agree; however, on arbitrary states containing `loan^s ℓ₁ (loan^s ℓ₂ v)`, Lean diverges from both `pdf/rules.pdf` and `src/`.
* **Suggested Fix**:
  Either:
  1. Restrict `.llbc` mode to unwrap at most one `loan^s` in `ResolvePlaceIn.sharedLoan` (using `ResolvePlace` when `m = .llbc`) and `MatchBranch` (stripping at most one `loan^s` when `m = .llbc`), while keeping multi-step unwrapping for `.hlpl` / `.hlplPlus`; **or**
  2. Define a well-formedness invariant on LLBC states (`noNestedLoanShr`) and prove that it is preserved by all `.llbc` rules so that single-step and multi-step unwrapping are provably equivalent on well-formed states.

---

## 2. Minor / Expected Differences (No Action Required)

1. **Step-Indexing / Loop Fuel (`Semantics.lean` vs `src/llbc/interp/mod.rs` vs `pdf/rules.tex`)**:
   * Lean (`StepEvalStmt`, `Semantics.lean`, lines 371–489) uses big-step tree-scoped fuel `n : Nat` with explicit `.div`: `n = 0` always yields `.div` (so `skip` requires `n ≥ 1`), and `seqUnit` passes `n + 1` to both `s₀` and `s₁`.
   * Rust (`Interp.loop_fuel`, `src/llbc/interp/mod.rs`, line 20 and lines 232–235) uses a global mutable counter decremented only on `ExecResult::Continue(0)` (so `loop_fuel = 0` suffices for straight-line code).
2. **Explicit vs. Non-Deterministic Reorganization (`Semantics.lean` vs `src/llbc/statements.rs`)**:
   * Lean (`StepEvalStmt.reorg`, `Semantics.lean`, lines 377–380) and the paper (`E-Reorg`, `pdf/rules.tex`, lines 521–526) apply reorganizations non-deterministically *before* statement evaluation.
   * Rust (`Statement::Reorg`, `src/llbc/statements.rs`, line 27; `src/llbc/interp/reorg.rs`, lines 7–79) models reorganizations as explicit AST statements with single-hole hints resolved via `State::find_loan` (as noted in the Figure 4 caption of `pdf/rules.tex`).
3. **Unbounded Integers vs. `isize` (`Syntax.lean` vs `src/llbc/interp/operators.rs`)**:
   * Lean (`Lit.int Int`) and the paper ($\mathbb{Z}$) use unbounded mathematical integers, whereas Rust uses `isize` and panics on overflow via `.checked_add/.checked_sub/.checked_mul/.checked_neg().unwrap()` in `src/llbc/interp/operators.rs`.
4. **`State.update` Base Case on Unbound Identifiers (`Holes.lean` vs `src/llbc/interp/holes.rs`)**:
   * Lean (`State.update`, `Holes.lean`, line 110) defines `Ω.update (.id i) w = some (Ω.set i w)` even when `Ω i = none` (matching Figure 2 of `pdf/rules.tex`), whereas Rust (`OmegaHole::update`, `src/llbc/interp/holes.rs`, line 98) unwraps `state.env.get_mut(&self.base).unwrap()`. Every rule in `Semantics.lean` guards `State.update` with an explicit `Ω.lookup h = some ...` premise.
5. **Output Trace & Unimplemented `Call` Scaffolding**:
   * Both Lean (`StepEvalStmt.output`, `Semantics.lean`, lines 423–426) and the paper (`E-Output`, `pdf/rules.tex`, lines 570–575) check `ReadPlace` and `CopyVal` and omit the printed value from the state (noted in the Figure 5 caption of `pdf/rules.tex`).
   * Rust includes AST/state scaffolding for function calls (`Statement::Call`, `Func`, `Type`, `State.stack`), which is `todo!()` in `exec_stmt` and omitted in both the paper and Lean.
