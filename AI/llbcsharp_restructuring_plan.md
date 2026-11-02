# LLBCSharp Restructuring Plan & Architecture Specification

**Status**: Proposed Architecture & Implementation Plan (Updated with `State.EnvIsEnvVal`, Completed `LLBC` Call-Stack Refactor & Split Top-Level `LeanDev/Translation/`)  
**Target Codebase**: `LeanDev/LLBCSharp` (~116,401 lines across 31 flat files, including `4,442` lines in `Translation.lean` moving to top-level `LeanDev/Translation/`)  
**Goal**: Restructure into 46 modular files across 8 thematic subdirectories in `LLBCSharp/` (~103,000 lines after deduplication) plus 5 modular files in top-level `LeanDev/Translation/` (~4,135 lines after cleanup) with an umbrella `LeanDev/Translation.lean`, eliminate circularities and scaffolding hypotheses (`ReorgEdgeCaseHyp`, `RvalEdgeCaseHyp`, `SimPreservationHyp`), completely decouple `LLBCSharp/` from `LeanDev/LLBC/`, let 99% of `Translation/` compile in parallel with `LLBCSharp/`, and establish a strict bottom-up import DAG where no file exceeds ~4,200 lines (and nearly all stay under ~3,000 lines).

---

## 1. Executive Summary of Current Structural Issues

1. **Extreme Monolithic Files**:
   - `LLBCPlusPreservation.lean` (18,988 lines)
   - `CallFraming.lean` (15,185 lines)
   - `ReorgPreservation.lean` (9,970 lines)
   - `SubstAndFrame.lean` (7,011 lines)
   - `StateWF.lean` (6,679 lines — recently updated to include `State.EnvIsEnvVal`)
   Account for **57,833 lines (~50% of the directory)** in just 5 files, followed closely by `ReorgEdge_EndAbstraction.lean` (4,674 lines) and `Translation.lean` (4,442 lines — which currently imports `CallFraming` at line 17 solely for its final 50 lines, serializing 4,390 lines of stack-coincidence proofs behind all of `LLBCSharp/`).
2. **Orphaned Files & Large-Scale Code Duplication**:
   - `ReborrowPathHelpers.lean` (2,519 lines) is completely orphaned (imported by no `.lean` file).
   - `Val.BorrowRewrite` and its ~350-line lemma suite are copy-pasted **4 times** across files (`ReborrowLoanInsideHelpers.lean`, `ReborrowSBInsideHelpers.lean`, `ReborrowInsideStepHelpers.lean`, `ReborrowPathHelpers.lean`).
   - `ReborrowSBInsideHelpers.lean` and `ReborrowInsideStepHelpers.lean` duplicate ~800 lines of `private` resolution-lifting helpers.
   - `SubstAndFrame.lean` (`SubstAvoidsFrame`) and `CallFraming.lean` (`CallFrameSubst`) duplicate ~1,500 lines of framing proofs.
   - Across `LLBCSharp/`, **118 declaration names** are defined in multiple files.
3. **Upside-Down Dependency Graph & Scaffolding Hypothesis Bundles**:
   - `ReorgEdgeCaseHyp`, `RvalEdgeCaseHyp`, and `SimPreservationHyp` were introduced as temporary scaffolding to allow downstream files to compile before edge cases were proved.
   - Now that all edge cases are proved, this creates an inverted DAG: all 8 `ReorgEdge_*.lean` files import `ReorgPreservation.lean`, `Instantiations.lean` sits at the top of the DAG, and `SimPreservationHyp` leaks into `LeanDev/Adequacy.lean`.
4. **Grab-Bag Foundational Modules**:
   - `Syntax.lean`, `HoleLemmas.lean`, and `Utils.lean` mix core syntax and state definitions with statement preservation proofs, ad-hoc tactics, counting frameworks, and specialized helpers.

---

## 2. Directory & File Inventory Overview

### Files Moved, Deleted, Merged, or Dissolved
- **Moved & Split at Top-Level**: `Translation.lean` (4,442 lines) is moved out of `LLBCSharp/` and split into `LeanDev/Translation/` (5 files: `Syntax.lean`, `State.lean`, `StackRel.lean`, `Coincidence.lean`, `Simulation.lean`) plus the top-level umbrella `LeanDev/Translation.lean` (matching `PL/`, `LLBC/`, `HLLC/`, `Simulations/`, `Examples/`):
  - `LLBCSharp/` has **zero imports from `LeanDev.LLBC`**.
  - Only the final 65-line `Translation/Simulation.lean` imports `CallFraming/ForwardSimulation.lean`; the remaining ~4,070 lines in `Translation/` depend solely on `LLBC/Semantics` and `LLBCSharp/Basic/`, compiling **completely in parallel** with Layers 2–7 of `LLBCSharp/`.
  - ~230 lines of superseded single-frame proofs (`ResolvePlace.to_llbc`, `ReadPlace.to_llbc`, `EvalOp.to_llbc`, `EvalRval.to_llbc`, `Reorg.to_llbc`) are removed (or kept as 3-line corollaries of `StackRel.top`), and pure `LLBCSharp` `Stmt.shiftVars` helpers (`Translation.lean:1593–1604, 3216–3266`) move into `LLBCSharp/Basic/Syntax.lean`.
- **Deleted**: `ReborrowPathHelpers.lean` (2,519 lines — dead/orphaned code).
- **Deleted**: `Instantiations.lean` (25 lines — obsolete once `ReorgEdgeCaseHyp`, `RvalEdgeCaseHyp`, and `SimPreservationHyp` are removed).
- **Dissolved**: `HoleLemmas.lean` (3,585 lines) and `Utils.lean` (3,645 lines) — distributed cleanly into `Basic/Val.lean`, `Basic/State.lean`, `Basic/Holes.lean`, `Basic/Refinement.lean`, `StateWF/Counting.lean`, and `LLBCPlus/RenameAnon.lean`.
- **Merged**: `ReborrowLoanPostRelHelpers.lean` (211 lines) folded into `Reborrow/PostRel.lean`.

### Target Directory Tree (46 Files in `LLBCSharp/` + 5 Files in Top-Level `Translation/`)

```text
LeanDev/
├── LLBCSharp.lean                              (Umbrella re-export of LLBCSharp layers)
├── Translation.lean                            (Umbrella re-export of Translation.*)
├── Translation/                                # Top-Level Bridge: Call-Stack LLBC ↔ Flat LLBCSharp (~4.1k lines)
│   ├── Syntax.lean                             (~490 lines)
│   ├── State.lean                              (~830 lines)
│   ├── StackRel.lean                           (~1,350 lines, or ~960 if llbc_*_scoped_none moves to LLBC/)
│   ├── Coincidence.lean                        (~1,400 lines)
│   └── Simulation.lean                         (~65 lines — ONLY file in Translation/ importing CallFraming!)
└── LLBCSharp/
    ├── Basic/                                  # Layer 1: Syntax, Values, State, Holes, Refinement, Semantics (~10.6k lines)
    │   ├── Syntax.lean                         (~545 lines)
    │   ├── Val.lean                            (~1,100 lines)
    │   ├── State.lean                          (~1,250 lines)
    │   ├── Holes.lean                          (~2,800 lines)
    │   ├── Refinement.lean                     (~2,400 lines)
    │   ├── Semantics.lean                      (~1,350 lines)
    │   └── Simulation.lean                     (~1,170 lines)
    │
    ├── StateWF/                                # Layer 2: Counting Toolkit & State Well-Formedness (~8.3k lines)
    │   ├── Counting.lean                       (~1,600 lines)
    │   ├── Basic.lean                          (~1,340 lines, includes State.EnvIsEnvVal & NoStackedLoanShr)
    │   ├── Refinement.lean                     (~2,840 lines)
    │   └── Semantics.lean                      (~2,510 lines)
    │
    ├── Reborrow/                               # Layer 3: Shared Reborrow Partitioning & Path/Step Lifting (~11.3k lines)
    │   ├── Split.lean                          (~1,730 lines)
    │   ├── Closure.lean                        (~1,850 lines)
    │   ├── PathLift.lean                       (~750 lines)
    │   ├── BorrowRewrite.lean                  (~900 lines)
    │   ├── Sync.lean                           (~1,570 lines)
    │   ├── PostRel.lean                        (~2,850 lines)
    │   ├── SBInsideStep.lean                   (~850 lines)
    │   └── LoanInsideStep.lean                 (~850 lines)
    │
    ├── Reorg/                                  # Layer 4: Reorganization Preservation — Appendix C Lemma C.3 (~31.2k lines)
    │   ├── Base.lean                           (~3,180 lines)
    │   ├── Pullback.lean                       (~2,950 lines)
    │   ├── EndShrResBorrow.lean                (~1,880 lines)
    │   ├── ActivateReserved.lean               (~2,780 lines)
    │   ├── EndSharedLoan.lean                  (~4,190 lines)
    │   ├── EndMutBorrow.lean                   (~3,830 lines)
    │   ├── ExpandPair/
    │   │   ├── Helpers.lean                    (~1,550 lines)
    │   │   ├── Reborrow.lean                   (~1,480 lines)
    │   │   └── Edge.lean                       (~760 lines)
    │   ├── EndAbstraction/
    │   │   ├── StripLoans.lean                 (~2,340 lines)
    │   │   ├── Reborrow.lean                   (~1,930 lines)
    │   │   ├── StripAbs.lean                   (~3,050 lines)
    │   │   └── Edge.lean                       (~1,620 lines)
    │   └── Preservation.lean                   (~410 lines)
    │
    ├── LLBCPlus/                               # Layer 5: LLBC+ Expression & Statement Preservation — Lemma C.1 & Thm C.4 (~20.5k lines)
    │   ├── RenameAnon.lean                     (~1,520 lines)
    │   ├── ResolveAndAssign.lean               (~3,390 lines)
    │   ├── MatchBranch.lean                    (~2,680 lines)
    │   ├── Copy.lean                           (~1,340 lines)
    │   ├── MutBorrow.lean                      (~1,960 lines)
    │   ├── ReservedBorrow.lean                 (~2,500 lines)
    │   ├── SharedBorrow/
    │   │   ├── FreshLoan.lean                  (~2,800 lines)
    │   │   └── Reborrow.lean                   (~2,800 lines)
    │   └── Preservation.lean                   (~1,450 lines)
    │
    ├── SubstAndFrame/                          # Layer 6: Identifier Substitution, State Union & Framing — Lemmas D.1–D.4 (~9.2k lines)
    │   ├── IdSubst.lean                        (~1,230 lines)
    │   ├── SubstPreservation.lean              (~1,960 lines)
    │   ├── Union.lean                          (~1,060 lines)
    │   ├── ExtBorrowInv.lean                   (~3,700 lines)
    │   └── Frame.lean                          (~2,800 lines)
    │
    ├── CallFraming/                            # Layer 7: Symbolic Instantiation, Call Framing & Forward Simulation — Thm 4.1 (~10.2k lines)
    │   ├── Projections.lean                    (~950 lines)
    │   ├── IfSymbolic.lean                     (~1,370 lines)
    │   ├── MatchSymbolic.lean                  (~2,840 lines)
    │   ├── CallSymbolic.lean                   (~4,030 lines)
    │   └── ForwardSimulation.lean              (~750 lines)
    │
    └── Join/                                   # Layer 8 (Orthogonal): State Join & Collapse — Section 5 & Appendix E (~2.0k lines)
        ├── MarkedState.lean                    (~740 lines)
        └── Collapse.lean                       (~1,280 lines)
```

---

## 3. Detailed Per-File Specification

### Layer 1: `LLBCSharp/Basic/` — Core Syntax, State, Holes, Refinement, Semantics

#### 1.1 `LLBCSharp/Basic/Syntax.lean` (~545 lines)
- **Imports**: `Std.Data.ExtTreeMap`, `Iris.Std.HeapInstances`
- **Source**: `Syntax.lean:1–479` + `Translation.lean:1593–1604, 3216–3266` (`Stmt.shiftVars` & inversion lemmas) + `Utils.lean:13–45`, `Utils.lean:1804–2025`
- **Definitions**:
  - `SymMode` (`.llbc`, `.llbcPlus`, `.llbcSharp`), `Var`, `Unnamed`, `Ident`, `Loan`, `SymId`, `AbsId`, `RegionVar`, `FunName`, `StructName`, `EnumName`, `Field`.
  - `Ty` (`Ty.containsRegionVar`, `Ty.regionVars`, `Ty.hasBorrow`), `Place` (`Place.rootVar` from `LLBCPlusPreservation.lean:178`), `Lit`, `Operand`, `UnOp`, `BinOp`, `Rval`, `Stmt` (`Stmt.doesNotContainCall`), `FunDecl`, `Prog`, `Outcome`.
  - Call-site variable shifting: `shiftVar`, `Place.renameVars`, `Operand.renameVars`, `Rval.renameVars`, `Stmt.renameVars`, `Stmt.shiftVars`, `FunDecl.renameVars`, `FunDecl.shiftVars`.
- **Key Lemmas**:
  - Generic list helpers (`List.getElem?_append_*`, `List.set_append_*`, `List.any_set_eq_of_eq`) from `Utils.lean`.
  - Shifting/renaming injectivity, freshness bounds, and constructor inversion (`Stmt.shiftVars_eq_*`, `FunDecl.shiftVars_*`).

#### 1.2 `LLBCSharp/Basic/Val.lean` (~1,100 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.Syntax`
- **Source**: `Syntax.lean:480–1105` + `Utils.lean:46–502`
- **Definitions**:
  - `Val` (`.lit`, `.bot`, `.pair`, `.inl`, `.inr`, `.borrowMut`, `.borrowShr`, `.borrowShrRes`, `.loanMut`, `.loanShr`, `.sym`) and `RegionAbs` (`absId`, `regions`, `vals`).
  - Value predicates: `Val.isPlainVal`, `Val.isConcrete`, `Val.canBeRval`, `Val.canEndLoan`, `Val.canTakeImmBor`, `Val.hasNoBots`, `Val.hasNoLoans`, `Val.hasNoBorrows`, `Val.hasNoLoansOrBorrows`, `Val.hasNoMutBorrows`, `Val.hasNoReservedBorrows`, `Val.isAtomic`.
  - Containment & collection functions: `Val.containsLoan`, `Val.containsLoanMut`, `Val.containsLoanShr`, `Val.containsBorrow`, `Val.containsBorrowMut`, `Val.containsBorrowShr`, `Val.containsBorrowShrRes`, `Val.containsAnyBorrow`, `Val.containsSym`, `Val.allLoans`, `Val.allLoansShr`, `Val.allLoansMut`, `Val.allBorrowsShr`, `Val.allSyms`, `Val.maxLoan`, `Val.maxSym`, `Val.substLoan`, `Val.substSym`, and their `RegionAbs.*` counterparts.
- **Key Lemmas**:
  - Equivalence between boolean containment predicates and membership in `allLoans*` / `allSyms` (`containsLoan_iff_mem_allLoans`, `containsLoanShr_iff_mem_allLoansShr`, `containsSym_iff_mem_allSyms`).
  - Implication hierarchy among value predicates (`isPlainVal → hasNoLoansOrBorrows ∧ hasNoBots`, `canBeRval_of_isPlainVal`, `substLoan` idempotence on fresh loans).

#### 1.3 `LLBCSharp/Basic/State.lean` (~1,250 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.Val`
- **Source**: `Syntax.lean:1106–1474` + `HoleLemmas.lean:1496–1777` + `Utils.lean:2971–3540`
- **Definitions**:
  - `State` (`env : ExtTreeMap Ident Val compare`, `abs : List RegionAbs`).
  - Environment & abstraction operations: `State.get?`, `State.set`, `State.erase`, `State.findAbs?`, `State.pushAbs`, `State.pushAbsList`, `State.removeAbs`, `State.updateAbsVals`, `State.substLoan`, `State.substSym`.
  - State freshness & global predicates: `State.FreshLoan`, `State.FreshSym`, `State.FreshAbsId`, `State.FreshUnnamed`, `State.FreshVar`, `State.UniqueAbsAt`, `State.UniqueAbsIds`, `State.isConcrete`, `State.maxLoan`, `State.maxSym`, `State.maxAbsId`, `State.maxUnnamed`, `State.maxVar`.
- **Key Lemmas**:
  - Map lookup/set/erase algebra (`get?_set_self`, `get?_set_ne`, `get?_erase_self`, `get?_erase_ne`, `erase_comm`, `set_comm`).
  - Abstraction list algebra (`findAbs?_pushAbs_ne`, `findAbs?_pushAbs_self`, `updateAbsVals_pushAbs_*`, `UniqueAbsAt.eq_of_findAbs?`).
  - Constructive freshness witnesses (`exists_freshLoan`, `exists_freshSym`, `exists_freshAbsId`, `exists_freshUnnamed`, `freshLoan_of_gt_maxLoan`).

#### 1.4 `LLBCSharp/Basic/Holes.lean` (~2,800 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.State`
- **Source**: `Holes.lean:1–1097` + `HoleLemmas.lean:1–1495` + `Utils.lean:2026–2560`
- **Definitions**:
  - `ValStep`, `ValHole` (`ValHole.lookup`, `ValHole.update`, `ValHole.append`, `ValHole.IsPrefixOf`, `ValHole.Disjoint`, `ValHole.depth`).
  - `HoleRoot` (`.id`, `.absSlot`, `HoleRoot.absId?`), `Hole` (`Hole.root`, `Hole.valHole`, `Hole.ofRootValHole`, `Hole.append`, `Hole.insideAbs`, `Hole.insideSharedValue`, `Hole.insideBorrow`, `Hole.uniqueAbsIn`).
  - `State.lookup`, `State.update`, `State.lookupRoot`, `State.updateRoot`, `Hole.IsPrefixOf`, `Hole.Disjoint`.
  - Place resolution (`Cap`, `ResolvePlace`, `ResolvePlaceIn`, `ReadPlace`).
- **Key Lemmas**:
  - Unconditional `ValHole` and `Hole` lookup/update algebra (`lookup_update_self`, `lookup_update_disjoint`, `lookup_append`, `update_append`, `update_idem`, `update_comm_of_disjoint`).
  - Hole trichotomy (`hole_trichotomy`: any two holes are either disjoint, equal, or one is a strict prefix of the other) and atomic-value disjointness (`disjoint_of_lookup_atomic`).
  - `State.lookup_pushAbs_of_absId?_ne`, `State.update_pushAbs_of_absId?_ne`, and containment preservation/inversion under `Val.lookup` / `Val.update` / `State.lookup` / `State.update`.

#### 1.5 `LLBCSharp/Basic/Refinement.lean` (~2,400 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.Holes`
- **Source**: `Refinement.lean:1–823` + `HoleLemmas.lean:1778–1926`, `HoleLemmas.lean:3444–3585` + `ReorgEdge_EndShrResBorrow.lean:5–229` + `Utils.lean:2561–2970`
- **Definitions**:
  - `State.lookupAll`, `State.updateAll`.
  - `ToAbs` ($\vdash v \prec_{\text{to-abs}} \vec{A}$, Fig. 38), `MergeAbs` ($\vdash A_0 \bowtie A_1 = A$, Fig. 39).
  - `RewriteBorrowShr`, `RewriteBorrowShrRes`, `RewriteBorrowShrList`, `SharedReborrowVal` (shared reborrow partitioning & symbolic coarsening).
  - `StateRel` ($\Omega_1 \le \Omega_2$, Figs. 8 & 37 — all 20 constructors) and `StateRelM` (`mergeAbs`-count-indexed refinement relation moved from `ReorgEdge_EndShrResBorrow.lean`).
- **Key Lemmas**:
  - `StateRel.iff_exists_stateRelM` (`StateRel Ω_l Ω_r ↔ ∃ m, StateRelM m Ω_l Ω_r`).
  - Derived refinement rules (Fig. 40: `toSymbolicPair`, `reborrowSharedLoanZero`, `reborrowSharedBorrow_sym`, `absPerm` multiset relocation).
  - Variable domain preservation across `StateRel` (`StateRel.var_dom_iff`) and freshness preservation across `RewriteBorrowShr*` (`RewriteBorrowShr.preserves_freshLoan`, `preserves_freshSym`, `preserves_freshAbsId`).

#### 1.6 `LLBCSharp/Basic/Semantics.lean` (~1,350 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.Refinement`
- **Source**: `Semantics.lean:1–1344` + `HoleLemmas.lean:2046–2092` + `ReorgStar` from `LLBCPlusPreservation.lean:5338–5368`
- **Definitions**:
  - Expression evaluation: `CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`.
  - Reorganization: `ReleaseAbsVals`, `Reorg` (Fig. 36), `ReorgStar`.
  - Step-indexed statement evaluation (`LLBC` & `LLBC+`): `InitVars`, `PassArgs`, `DropVars`, `PopReturn`, `AssignWrite`, `AssignSwapVar`, `StepResult`, `StepResultRel`, `StepEvalStmt`, `Diverges`.
  - Symbolic `LLBC#` evaluation & borrow checking (Figs. 9–12, 41–44): `ProjInput`, `ProjInputs`, `WellTypedArg`, `ProjOutput`, `ProjOutputList`, `InitExtern`, `InitExternList`, `InstSig`, `SymEvalStmt`, `SymEvalCont`, `SymEvalLoopCont`, `InitSym`, `FinalSym`, `FunBorrowSpec`, `FunDecl.BorrowChecks`, `Prog.BorrowChecks`.
- **Key Lemmas**:
  - `ReorgStar.prepend_stepEvalStmt` and basic inversion/determinism helpers on `InitVars`/`DropVars`.

#### 1.7 `LLBCSharp/Basic/Simulation.lean` (~1,170 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.Semantics`
- **Source**: `Simulation.lean:1–1167`
- **Definitions & Key Lemmas**:
  - Concrete state preservation (`CopyVal.preserves_isConcrete`, `EvalOp.preserves_isConcrete`, `EvalRval.preserves_isConcrete`, `Reorg.preserves_isConcrete`, `StepEvalStmt.preserves_isConcrete`).
  - Mode monotonicity (`.llbc → .llbcPlus → .llbcSharp`) and stability of `.llbc` inside `.llbcPlus` on concrete states (`StepEvalStmt.llbc_of_llbcPlus_isConcrete`).
  - Symbolic substitution recovery (`StateRel.of_substSym`) and forward simulation of `CopyVal`, `EvalOp`, `EvalRval` across `StateRel.absPerm`.

---

### Layer 2: `LLBCSharp/StateWF/` — Additive Counting & State Well-Formedness

#### 2.1 `LLBCSharp/StateWF/Counting.lean` (~1,600 lines)
- **Imports**: `LeanDev.LLBCSharp.Basic.Semantics`
- **Source**: `Utils.lean:503–1803` + `ReorgPreservation.lean:7079–7340`
- **Definitions**:
  - `Val.treeSum`, indicator counters `fLoanShr`, `fLoanMut`, `fBorMut`, `fBorShrRes`, `fLoanAny`, `fSym`, `Val.countLoanShr`, `Val.countBorrowShrRes`.
  - `State.AnyValTree`, `ValStepAdditive`, `ValHoleAdditive`, `listSumCnt`, `absSumCnt`, `State.totalCnt`, `IsZeroOf`, `AtMostOneOf`.
- **Key Lemmas**:
  - `state_update_hole_balance` (exact additive balance equation under `State.update`).
  - `AtMostOneOf` and `IsZeroOf` preservation across `set`, `erase`, `pushAbs`, `pushAbsList`, `update`, `ToAbs`, `MergeAbs`, and `RewriteBorrowShr*`.
  - `isZeroOf_countLoanShr_iff_freshLoan` and `isZeroOf_countBorrowShrRes_iff`.

#### 2.2 `LLBCSharp/StateWF/Basic.lean` (~1,340 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Counting`
- **Source**: `StateWF.lean:1–1337`
- **Definitions**:
  - Component invariants:
    - `State.AllUniqueAbs` (no duplicate `absId`s).
    - `State.NoMixedLoans` (no `loan^m` or `borrow^r` inside `loan^s`, and no `loan^{s,m}` inside `borrow^m`).
    - `State.UniqueSym`, `State.UniqueLoanMut`, `State.UniqueBorrowMut`.
    - `State.BorrowShrResHasLoan`, `State.BorrowMutHasLoan`.
    - `State.NoStackedLoanShr` (no `loan^s` directly nested inside another `loan^s`).
    - `State.EnvIsEnvVal` (**recently added refactor**: every value bound in `Ω.env` satisfies `v.isEnvVal = true`, guaranteeing environment values contain no abstraction-only placeholders like `.ignored`).
  - Unified well-formedness structure `State.WF` (`StateWF`).
- **Key Lemmas**:
  - Equivalence between `AtMostOneOf` counting predicates and uniqueness of hole lookups (`unique_hole_of_atMostOneOf`).
  - Preservation of `State.WF`, `NoStackedLoanShr`, and `EnvIsEnvVal` under primitive state operations (`set`, `erase`, `update`, `pushAbs`, `removeAbs`).
  - Elimination of the former `ToAbs.sharedLoan` `henv` FIXME: `ToAbs.sharedLoan` now takes plain values unconditionally, while `State.EnvIsEnvVal` maintains the environment invariant globally in `State.WF`.

#### 2.3 `LLBCSharp/StateWF/Refinement.lean` (~2,840 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Basic`
- **Source**: `StateWF.lean:1338–4169`
- **Key Lemmas**:
  - `ToAbs.preserves_wf`, `MergeAbs.preserves_wf`, `SharedReborrowVal.preserves_wf`.
  - `StateRel.preserves_wf`: $\Omega_1 \le \Omega_2 \implies \text{WF}(\Omega_1) \implies \text{WF}(\Omega_2)$ across all 20 constructors of `StateRel` (including `EnvIsEnvVal` preservation across all rules).

#### 2.4 `LLBCSharp/StateWF/Semantics.lean` (~2,510 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Refinement`, `LeanDev.LLBCSharp.Basic.Simulation`
- **Source**: `StateWF.lean:4170–6679`
- **Key Lemmas**:
  - `CopyVal.preserves_wf`, `EvalOp.preserves_wf`, `EvalRval.preserves_wf`.
  - `Reorg.preserves_wf`, `ReorgStar.preserves_wf`.
  - `StepEvalStmt.preserves_wf`, `SymEvalStmt.preserves_wf`, `InitSym.wf`.

---

### Layer 3: `LLBCSharp/Reborrow/` — Shared Reborrow Partitioning & Path/Step Lifting

#### 3.1 `LLBCSharp/Reborrow/Split.lean` (~1,730 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Semantics`
- **Source**: `ReborrowSplitHelpers.lean:1–1727`
- **Key Lemmas**:
  - `SharedReborrowVal` tree-sum decomposition and split-loan membership bounds.
  - Forward `AnyValTree` transfer and backward `FreshLoan` transfer (`reborrowSB_freshLoan_back`, `reborrowSL_freshLoan_back`) across `RewriteBorrowShr`, `RewriteBorrowShrRes`, and `RewriteBorrowShrList`.
  - Disjoint-hole lookup/update commutation across `RewriteBorrowShr*`, `reborrowSharedBorrow`, and `reborrowSharedLoan`.

#### 3.2 `LLBCSharp/Reborrow/Closure.lean` (~1,850 lines)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.Split`
- **Source**: `ReborrowClosureHelpers.lean:1–1844`
- **Definitions**:
  - `SharedReborrowFocusFresh`, `SharedReborrowFocusKeep`, `SharedReborrowKeptLoanAt`, `SharedReborrowFreshLoanAt`.
- **Key Lemmas**:
  - Closure of `SharedReborrowVal` under fresh-loan wrapping (`wrap_fresh`, `wrap_keep`) and moved-loan splitting (`split_kept`, `split_fresh`).
  - Lookup-driven focus existence and `huniqInner` / `splits` disjointness preservation.

#### 3.3 `LLBCSharp/Reborrow/PathLift.lean` (~750 lines)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.Closure`
- **Source**: `ReborrowLoanInsideHelpers.lean:1–624` + `LLBCPlusPreservation.lean:14164–14226`
- **Definitions**:
  - `Val.RPathLift`, `Val.RLoanShrChain`, `Val.PathLiftIn`, `Val.PathLift`.
- **Key Lemmas**:
  - Composition, inversion, and lookup/update transfer along `RPathLift`, `RLoanShrChain`, and `PathLift`.

#### 3.4 `LLBCSharp/Reborrow/BorrowRewrite.lean` (~900 lines — **Deduplicated 4× → 1×**)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.PathLift`
- **Source**: Deduplicated from `ReborrowLoanInsideHelpers.lean:625–1202`, `ReborrowSBInsideHelpers.lean:13–862`, and `ReborrowInsideStepHelpers.lean:16–829`
- **Definitions**:
  - Public `inductive Val.BorrowRewrite : Val → Val → Prop` (pointwise rewriting of `.borrowShr` / `.borrowShrRes` tags inside a value).
- **Key Lemmas**:
  - Equivalence relation (`BorrowRewrite.refl`, `symm`, `trans`), `sizeof_eq`, `loanShr_inv_left`, `loanShr_inv_right`, `lookup_right`, `pathLift_right`, `of_update_right`.
  - Connection to state-level `RewriteBorrowShr*` (`RewriteBorrowShr.lookup_borrowRewrite`, `RewriteBorrowShrList.lookup_borrowRewrite`).
  - Shared loan-origin uniqueness and `ResolvePlace` lifting lemmas (`Hole.ne_step_loanShr_of_lookup_resolvePlace`, `resolve_of_horigin_existing_loan`, `resolve_of_horigin_top_loan`, `Hole.insideAbs_abs_step_append`).

#### 3.5 `LLBCSharp/Reborrow/Sync.lean` (~1,570 lines)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.BorrowRewrite`
- **Source**: `ReborrowLoanInsideHelpers.lean:1203–2771`
- **Definitions**:
  - `SharedReborrowSyncFresh` and `SharedReborrowSyncKeep` (synchronized path-lifting relations across `SharedReborrowVal`).
- **Key Lemmas**:
  - Synchronized focus extraction, reuse, and wrap/split closure theorems along `SharedReborrowSyncFresh` and `SharedReborrowSyncKeep`.

#### 3.6 `LLBCSharp/Reborrow/PostRel.lean` (~2,850 lines)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.Sync`
- **Source**: `ReborrowPostRelHelpers.lean:1–2555` + `ReborrowLoanInsideHelpers.lean:2772–4425` + `ReborrowLoanPostRelHelpers.lean:1–211`
- **Key Lemmas**:
  - Plain-value reflection (`SharedReborrowVal.wrap_or_split_fresh_of_lookup_keep`).
  - Post-state `StateRel` reconstruction for all 4 families of `reborrowSharedBorrow` and `reborrowSharedLoan` (inside `v_fresh`, inside `v_keep`, disjoint hole, and split-loan insertion).

#### 3.7 `LLBCSharp/Reborrow/SBInsideStep.lean` (~850 lines)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.PostRel`
- **Source**: `ReborrowSBInsideHelpers.lean:863–1646`
- **Key Lemmas**:
  - Step and place-resolution lifting inside `v_fresh` (Branch 1: `h_r.absId? = some absId`) and `v_keep` (Branch 2: `h_r = h_loan.append vh`) for `StateRel.reborrowSharedBorrow`.

#### 3.8 `LLBCSharp/Reborrow/LoanInsideStep.lean` (~850 lines)
- **Imports**: `LeanDev.LLBCSharp.Reborrow.PostRel`, `LeanDev.LLBCSharp.Reborrow.SBInsideStep`
- **Source**: `ReborrowInsideStepHelpers.lean:830–1644`
- **Key Lemmas**:
  - Step and place-resolution lifting inside `v_fresh` and `v_keep` for `StateRel.reborrowSharedLoan`.

---

### Layer 4: `LLBCSharp/Reorg/` — Reorganization Preservation (Appendix C, Lemma C.3)

#### 4.1 `LLBCSharp/Reorg/Base.lean` (~3,180 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Semantics`
- **Source**: `ReorgPreservation.lean:1–3081` + `Utils.lean:3541–3645`
- **Definitions**:
  - `ReleaseAbsValsMin` (bounded fresh-unnamed release relation).
- **Key Lemmas**:
  - `ToAbs` and `MergeAbs` structural commutation lemmas.
  - `ReleaseAbsVals` commutation with all `StateRel` constructors.
  - Constructive base-case commutation lemmas for `Reorg.moveValue` (`moveValue_preserves_rel`), `Reorg.endAbstraction`, `Reorg.endSharedLoan`, `Reorg.endSharedReservedBorrow`, `Reorg.activateReserved`, `Reorg.endMutBorrow`, and `Reorg.expandPair`.

#### 4.2 `LLBCSharp/Reorg/Pullback.lean` (~2,950 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Base`
- **Source**: `ReorgPreservation.lean:3491–6255` + `ReorgEdge_EndShrResBorrow.lean:230–420`
- **Definitions**:
  - `ExtractedToAbs`, `IsZeroOrOneEndSharedReservedBorrow`, universal pullback relations `MoveValueRel`, `FreshMutLoanRel`, `BorrowMutTagRel`.
- **Key Lemmas**:
  - `StateRel.toSymbolic_of_freshOutsideHole`, `endAbstraction_toSymbolic_in_abs` (Field 1), `StateRel.toSymbolic_pair_of_update_fresh` (Field 2).
  - `State.removeAbs` / `ToAbs` lookup lemmas (formerly in `ReorgEdge_EndShrResBorrow.lean`).
  - `State.substLoan` lookup/update/freshness pullback toolkit and `moveValue` / `freshMutLoan` step pullback across `StateRel`.

#### 4.3 `LLBCSharp/Reorg/EndShrResBorrow.lean` (~1,880 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`
- **Source**: `ReorgEdge_EndShrResBorrow.lean:421–2298`
- **Key Lemmas**:
  - Commutation of `Reorg.endSharedReservedBorrow` across `SharedReborrowVal`, `RewriteBorrowShr*`, `ToAbs`, and `MergeAbs`.
  - `Reorg.endSharedReservedBorrow_edge_holds`.

#### 4.4 `LLBCSharp/Reorg/ActivateReserved.lean` (~2,780 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`
- **Source**: `ReorgPreservation.lean:6256–7078`, `ReorgPreservation.lean:7341–9299`
- **Key Lemmas**:
  - Single-loan counting uniqueness for reserved borrows (`countLoanShr = 1`, `countBorrowShrRes = 1`) and impossibility of reserved borrow activation inside `SharedReborrowVal` splits.
  - `Reorg.activateReserved_edge_holds`.

#### 4.5 `LLBCSharp/Reorg/EndSharedLoan.lean` (~4,190 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`, `LeanDev.LLBCSharp.Reorg.EndShrResBorrow`
- **Source**: `ReorgPreservation.lean:9300–9970` + `ReorgEdge_EndSharedLoan.lean:1–3525`
- **Definitions**:
  - `IsEndSharedLoanStepOn`, `IsRawEndSharedLoanStepOn`.
- **Key Lemmas**:
  - Commutation of `Reorg.endSharedLoan` (when `¬ h.insideAbs`) across all 20 `StateRel` constructors, including `reborrowSharedBorrow` and `reborrowSharedLoan` loan-removal/unsplit cases.
  - `Reorg.endSharedLoan_not_insideAbs_edge_holds`.

#### 4.6 `LLBCSharp/Reorg/EndMutBorrow.lean` (~3,830 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`, `LeanDev.LLBCSharp.Reorg.EndShrResBorrow`
- **Source**: `ReorgEdge_EndMutBorrow.lean:1–3832`
- **Key Lemmas**:
  - Commutation of `Reorg.endMutBorrow` across `ToAbs`, `MergeAbs`, `substLoan`, `SharedReborrowVal`, and `StateRelM`.
  - `Reorg.endMutBorrow_edge_holds`.

#### 4.7 `LLBCSharp/Reorg/ExpandPair/Helpers.lean` (~1,550 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`
- **Source**: `ReorgEdge_ExpandPairHelpers.lean:1–1551`
- **Key Lemmas**:
  - Abstraction-slot lookup/update helpers and `Reorg.expandPair` commutation across `ToAbs`, `MergeAbs`, `absDeconstructPair`, and `substLoan`.

#### 4.8 `LLBCSharp/Reorg/ExpandPair/Reborrow.lean` (~1,480 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`
- **Source**: `ReorgEdge_SharedHelpers.lean:1–1481` (renamed to reflect its actual role)
- **Key Lemmas**:
  - `Reorg.expandPair` commutation across `RewriteBorrowShr*`, `SharedReborrowVal`, `reborrowSharedBorrow`, and `reborrowSharedLoan`.

#### 4.9 `LLBCSharp/Reorg/ExpandPair/Edge.lean` (~760 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.ExpandPair.Helpers`, `LeanDev.LLBCSharp.Reorg.ExpandPair.Reborrow`
- **Source**: `ReorgEdge_ExpandPair.lean:1–757`
- **Key Lemmas**:
  - `Reorg.expandPair_edge_holds`.

#### 4.10 `LLBCSharp/Reorg/EndAbstraction/StripLoans.lean` (~2,340 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Pullback`, `LeanDev.LLBCSharp.Reorg.EndShrResBorrow`
- **Source**: `ReorgEdge_EndAbsHelpers.lean:1–2341`
- **Definitions**:
  - `IsEndAbstractionAt`, `IsEndAbstractionSeq`, `MergeAbsSameTy`, `Val.stripLoansShr`, `IsEndAbsWithLoans`, `CanEndAbsWithLoans`.
- **Key Lemmas**:
  - Commutation of `IsEndAbstractionAt` and `CanEndAbsWithLoans` across base `StateRel` steps and `MergeAbs`.

#### 4.11 `LLBCSharp/Reorg/EndAbstraction/Reborrow.lean` (~1,930 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.EndAbstraction.StripLoans`
- **Source**: `ReorgEdge_EndAbsHelpers.lean:2342–4267`
- **Definitions**:
  - `IsEndAbsOrLoanSeq`, `IsEndLoanNotAbsSeq`, `StripLoansVal`, `SplitRenameVal`, `CoarsenVal`.
- **Key Lemmas**:
  - When ending the abstraction `absId` introduced by `reborrowSharedBorrow` or `reborrowSharedLoan`, the post-states remain related by `StateRel` (`reborrowSharedBorrow_eq`, `reborrowSharedLoan_eq`).

#### 4.12 `LLBCSharp/Reorg/EndAbstraction/StripAbs.lean` (~3,050 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.EndAbstraction.Reborrow`, `LeanDev.LLBCSharp.Reorg.EndSharedLoan`, `LeanDev.LLBCSharp.Reorg.EndMutBorrow`
- **Source**: `ReorgEdge_EndAbstraction.lean:1–3058`
- **Definitions**:
  - `State.stripAbs`, `Hole.stripLoansShr`, `PostEndAbsSeq`, `AtMostOneEndAbsSeq`.
- **Key Lemmas**:
  - `endAbsWithLoans_comm_toAbs_mem` and `IsEndAbsWithLoans` commutation across unchanged/rewritten abstractions.

#### 4.13 `LLBCSharp/Reorg/EndAbstraction/Edge.lean` (~1,620 lines)
- **Imports**: `LeanDev.LLBCSharp.Reorg.EndAbstraction.StripAbs`
- **Source**: `ReorgEdge_EndAbstraction.lean:3059–4671`
- **Definitions**:
  - `MergeAbsStep`.
- **Key Lemmas**:
  - Commutation of `stripAbs` with `updateAbsVals`, `substLoan`, `RewriteBorrowShr*`, `reborrowSharedBorrow`/`reborrowSharedLoan` (`a ≠ absId`), and `mergeAbs`.
  - `Reorg.endAbstraction_edge_holds`.

#### 4.14 `LLBCSharp/Reorg/Preservation.lean` (~410 lines — **Unconditional Lemma C.3**)
- **Imports**: `LeanDev.LLBCSharp.Reorg.ActivateReserved`, `LeanDev.LLBCSharp.Reorg.EndShrResBorrow`, `LeanDev.LLBCSharp.Reorg.EndSharedLoan`, `LeanDev.LLBCSharp.Reorg.EndMutBorrow`, `LeanDev.LLBCSharp.Reorg.ExpandPair.Edge`, `LeanDev.LLBCSharp.Reorg.EndAbstraction.Edge`
- **Source**: `ReorgPreservation.lean:3082–3490` (with `ReorgEdgeCaseHyp` removed)
- **Key Theorems**:
  - Unconditional `Reorg.preserves_rel` (Appendix C, Lemma C.3): if $\Omega_1 \le \Omega_2$, $\text{WF}(\Omega_1)$, and $\Omega_1 \vdash_{\text{llbc}^+} \Omega_1'$, then $\exists \Omega_2', (\Omega_2 \vdash_{\text{llbc}^+}^* \Omega_2') \land \Omega_1' \le \Omega_2'$.
  - Unconditional `ReorgStar.preserves_rel`.

---

### Layer 5: `LLBCSharp/LLBCPlus/` — Expression & Statement Preservation (Lemma C.1 & Theorem C.4)

#### 5.1 `LLBCSharp/LLBCPlus/RenameAnon.lean` (~1,520 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Semantics`
- **Source**: `HoleLemmas.lean:1927–3443`
- **Definitions**:
  - `Ty.ofSize` (canonical size-matching type), `ValStateRel` (value-and-state refinement via a fresh named variable), `Hole.renameVarToUnnamed`, `State.renameVarToUnnamed`.
- **Key Lemmas**:
  - `StateRel.renameVarToUnnamed` (renaming a fresh variable `x` to a fresh anonymous `_u` preserves `StateRel`).
  - `InitVars.preserves_rel` and `DropVars.preserves_rel`.

#### 5.2 `LLBCSharp/LLBCPlus/ResolveAndAssign.lean` (~3,390 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.RenameAnon`
- **Source**: `LLBCPlusPreservation.lean:1–3390`
- **Definitions**:
  - `Val.RefinesAtHole`, `Hole.swapVar`, `State.swapVarHole`.
- **Key Lemmas**:
  - Exact hole preservation for `ResolvePlace` with capability $k \ne \text{imm}$ across `StateRel` (`ResolvePlace.preserves_rel_non_imm`).
  - Value refinement at non-shared, non-abstraction holes (`RefinesAtHole.of_lookup_stateRel`).
  - `AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`, and `PopReturn.preserves_rel`.

#### 5.3 `LLBCSharp/LLBCPlus/MatchBranch.lean` (~2,680 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.ResolveAndAssign`
- **Source**: `LLBCPlusPreservation.lean:3682–4372`, `LLBCPlusPreservation.lean:5528–7516`
- **Definitions**:
  - `Val.ImmValRel`, `ReborrowLoanRel`, `State.ImmStepRel`.
- **Key Lemmas**:
  - Immutable place resolution (`ReadPlace .imm`) preservation across `StateRel`, preserving sum tags (`inl`/`inr`) and literal discriminants (`matchBranch_preserves_holds`).

#### 5.4 `LLBCSharp/LLBCPlus/Copy.lean` (~1,340 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.MatchBranch`
- **Source**: `LLBCPlusPreservation.lean:7517–8856`
- **Definitions**:
  - `ValCopyLoanRel`, `ValCopyLoanRelList`, `SplitsRel`, `ValSymRel`, `Val.copyPlainFrom`.
- **Key Lemmas**:
  - `CopyVal` lifting across `ImmValRel` and all 20 `StateRel` constructors (`copy_preserves_holds`).

#### 5.5 `LLBCSharp/LLBCPlus/MutBorrow.lean` (~1,960 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.ResolveAndAssign`
- **Source**: `LLBCPlusPreservation.lean:8857–10817`
- **Definitions**:
  - `Hole.wrapBorrowMut`, `State.wrapBorrowMutHole`.
- **Key Lemmas**:
  - Lookup, update, freshness, and `StateRel` preservation under `wrapBorrowMutHole` (`mutBorrow_preserves_holds`).

#### 5.6 `LLBCSharp/LLBCPlus/ReservedBorrow.lean` (~2,500 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.MutBorrow`
- **Source**: `LLBCPlusPreservation.lean:10818–13315`
- **Definitions**:
  - `mkBor` (`.borrowShr` vs. `.borrowShrRes`).
- **Key Lemmas**:
  - Shared fresh-loan wrapping combinators (`borrowEdge_preserves_holds`) and `reservedBorrow_preserves_holds` (creating a reserved borrow at a non-shared hole `ResolvePlace Ω .mut p h`).

#### 5.7 `LLBCSharp/LLBCPlus/SharedBorrow/FreshLoan.lean` (~2,800 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.ReservedBorrow`, `LeanDev.LLBCSharp.Reborrow.LoanInsideStep`
- **Source**: `LLBCPlusPreservation.lean:13316–16150`
- **Key Lemmas**:
  - Shared borrow (`&shared p`) preservation for the 13 base `StateRel` constructors, `toSymbolic`, `mergeAbs`, `splitSharedLoan`, and existing-loan vs. fresh-loan subcases.

#### 5.8 `LLBCSharp/LLBCPlus/SharedBorrow/Reborrow.lean` (~2,800 lines)
- **Imports**: `LeanDev.LLBCSharp.LLBCPlus.SharedBorrow.FreshLoan`
- **Source**: `LLBCPlusPreservation.lean:16151–18989`
- **Key Lemmas**:
  - Shared borrow (`&shared p`) preservation across `absEndSharedLoan`, `reborrowSharedBorrow`, and `reborrowSharedLoan`, culminating in `sharedBorrow_preserves_holds`.

#### 5.9 `LLBCSharp/LLBCPlus/Preservation.lean` (~1,450 lines — **Unconditional Lemma C.1 & Theorem C.4**)
- **Imports**: `LeanDev.LLBCSharp.Reorg.Preservation`, `LeanDev.LLBCSharp.LLBCPlus.Copy`, `LeanDev.LLBCSharp.LLBCPlus.SharedBorrow.Reborrow`
- **Source**: `LLBCPlusPreservation.lean:3391–3681`, `LLBCPlusPreservation.lean:4373–5527` (with `RvalEdgeCaseHyp` removed)
- **Key Theorems**:
  - `ValStateRel` framing/unframing combinators (`EvalOp` pair evaluation).
  - Unconditional `EvalOp.preserves_rel` and `PassArgs.preserves_rel` (Lemma C.1a).
  - Unconditional `EvalRval.preserves_rel` (Lemma C.1b).
  - Unconditional `StepEvalStmt.preserves_rel` (Theorem C.4: multi-step `LLBC+` statement evaluation preserves `StateRel`).

---

### Layer 6: `LLBCSharp/SubstAndFrame/` — Substitution, State Union & Framing (Appendix D, Lemmas D.1–D.4)

#### 6.1 `LLBCSharp/SubstAndFrame/IdSubst.lean` (~1,230 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Semantics`
- **Source**: `SubstAndFrame.lean:1–1234`
- **Definitions**:
  - `IdSubst` (renaming of `Loan`, `SymId`, `AbsId`, `Unnamed`), `IdSubst.Injective`, `IdSubst.id`, `IdSubst.comp`.
  - `applySubst` on `Val`, `RegionAbs`, `HoleRoot`, `Hole`, and `State`.
- **Key Lemmas**:
  - Lookup, update, containment, and freshness invariance under injective `IdSubst`.

#### 6.2 `LLBCSharp/SubstAndFrame/SubstPreservation.lean` (~1,960 lines)
- **Imports**: `LeanDev.LLBCSharp.SubstAndFrame.IdSubst`
- **Source**: `SubstAndFrame.lean:1235–3198`
- **Key Theorems**:
  - **Lemma D.1**: Preservation of `ToAbs`, `MergeAbs`, `SharedReborrowVal`, and `StateRel` under injective `IdSubst`.
  - **Lemma D.2**: Preservation of `ResolvePlace`, `ReadPlace`, `CopyVal`, `EvalOp`, `EvalRval`, `Reorg`, `StepEvalStmt`, `ProjInput`, `ProjOutput`, `InstSig`, `SymEvalStmt`, and `BorrowChecks` under injective `IdSubst` and plain symbolic substitution (`State.substSym`).

#### 6.3 `LLBCSharp/SubstAndFrame/Union.lean` (~1,060 lines)
- **Imports**: `LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation`
- **Source**: `SubstAndFrame.lean:3199–4262`
- **Definitions**:
  - `State.Disjoint`, `State.union` ($\Omega_1 \uplus \Omega_2$), `IdSubst.shiftDisjoint`, `IdSubst.avoiding`.
- **Key Lemmas**:
  - Lookup, update, `pushAbs`, `removeAbs`, and `erase` algebra on `State.union`.
  - Existence of collision-avoiding identifier substitutions (`exists_avoiding_subst`).

#### 6.4 `LLBCSharp/SubstAndFrame/ExtBorrowInv.lean` (~3,700 lines)
- **Imports**: `LeanDev.LLBCSharp.SubstAndFrame.Union`
- **Source**: `CallFraming.lean:5551–9249`
- **Definitions**:
  - `InitSym` structural invariants, `State.ClosedFor`, `ExtBorrowInv` (tracking external borrows $A_{\text{ext}}$ across function body symbolic evaluation).
- **Key Lemmas**:
  - Preservation of `ExtBorrowInv` across `InitSym`, `Reorg`, `EvalOp`, `EvalRval`, `InstSig`, and `SymEvalStmt`.

#### 6.5 `LLBCSharp/SubstAndFrame/Frame.lean` (~2,800 lines — **Unified Framing Engine, Lemmas D.3 & D.4**)
- **Imports**: `LeanDev.LLBCSharp.SubstAndFrame.ExtBorrowInv`
- **Source**: Unified from `CallFraming.lean:9250–10800` (`CallFrameSubst`) and `SubstAndFrame.lean:4254–7006` (`LeFramable`, `SubstAvoidsFrame`)
- **Definitions**:
  - `CallFrameSubst sub Ω_l Ω_f` (generalized frame compatibility condition allowing controlled external borrows).
  - `SubstAvoidsFrame sub Ω_l Ω_f` and `LeFramable Ω_l Ω_r Ω_f` (special case where `¬ Ω_f.containsAnyBorrow`).
- **Key Theorems**:
  - `SubstAvoidsFrame.toCallFrameSubst`: `SubstAvoidsFrame sub Ω_l Ω_f → CallFrameSubst sub Ω_l Ω_f` (eliminating ~1,500 lines of duplicated proofs).
  - **Lemma D.3**: `StateRel.frame_applySubst` (proved once for `CallFrameSubst`, with `StateRel.frame` for `LeFramable` as an immediate corollary).
  - **Lemma D.4**: Framing of `ResolvePlace`, `ReadPlace`, `CopyVal`, `EvalOp`, `EvalRval`, `Reorg`, `ProjOutput`, `InstSig`, `SymEvalStmt`, and `StepEvalStmt` across `State.union _ Ω_f`.

---

### Layer 7: `LLBCSharp/CallFraming/` — Symbolic Instantiation & Forward Simulation (Theorem 4.1)

#### 7.1 `LLBCSharp/CallFraming/Projections.lean` (~950 lines)
- **Imports**: `LeanDev.LLBCSharp.SubstAndFrame.Frame`
- **Source**: `CallFraming.lean:1–952`
- **Definitions**:
  - `projInputBorrows`, `ReborrowExtSpec`.
- **Key Theorems**:
  - **Lemmas D.6 & D.7**: `frame_body_val` and `frame_body_params` (compositional reborrow-to-external-borrow cancellation for function call arguments).

#### 7.2 `LLBCSharp/CallFraming/IfSymbolic.lean` (~1,370 lines)
- **Imports**: `LeanDev.LLBCSharp.CallFraming.Projections`, `LeanDev.LLBCSharp.LLBCPlus.Preservation`
- **Source**: `CallFraming.lean:953–1195`, `CallFraming.lean:1584–2709`
- **Definitions**:
  - `State.UnsharedSymUnique`.
- **Key Theorems**:
  - `ifSymbolic_preserves`: instantiating a boolean symbolic value $\sigma$ at an `if` branch in `LLBC#` simulates the concrete `LLBC+` branch.

#### 7.3 `LLBCSharp/CallFraming/MatchSymbolic.lean` (~2,840 lines)
- **Imports**: `LeanDev.LLBCSharp.CallFraming.IfSymbolic`
- **Source**: `CallFraming.lean:2710–5550`
- **Definitions**:
  - `State.GlobalSymUnique`, `ValCoarsen`, `AbsCoarsen`, `StateCoarsen`.
- **Key Theorems**:
  - `matchSymbolic_preserves`: instantiating a sum symbolic value $\sigma$ with $\text{inl}(\sigma_1)$ or $\text{inr}(\sigma_2)$ in `LLBC#` simulates the concrete `LLBC+` match branch.

#### 7.4 `LLBCSharp/CallFraming/CallSymbolic.lean` (~4,030 lines)
- **Imports**: `LeanDev.LLBCSharp.CallFraming.Projections`, `LeanDev.LLBCSharp.LLBCPlus.Preservation`
- **Source**: `CallFraming.lean:10801–14836`
- **Definitions**:
  - `IdSubst.callFrame`, `AbsDelta`, `projOutLoans`.
- **Key Theorems**:
  - `frame_single_arg`, post-call abstraction synthesis (`FinalSym` → `InstSig`), and `callSymbolic_preserves` (a function's modular `FunBorrowSpec` summary simulates any concrete `LLBC+` call to that function).

#### 7.5 `LLBCSharp/CallFraming/ForwardSimulation.lean` (~735 lines — **Unconditional Lemma D.5 & Theorem 4.1 for LLBCSharp**)
- **Imports**: `LeanDev.LLBCSharp.CallFraming.IfSymbolic`, `LeanDev.LLBCSharp.CallFraming.MatchSymbolic`, `LeanDev.LLBCSharp.CallFraming.CallSymbolic`
- **Source**: `CallFraming.lean:1196–1583`, `CallFraming.lean:14837–15185` (with `SimPreservationHyp` removed)
- **Zero Cross-Language Imports**: Does **not** import `LeanDev.LLBC` or `Translation.lean` (`CallFraming.lean` already dropped `import LeanDev.LLBCSharp.Translation` during the `LLBC` call-stack refactor). The entire `LLBCSharp/` directory is 100% self-contained!
- **Key Theorems**:
  - Unconditional **Lemma D.5** (`forward_simulation_llbcSharp_to_llbcPlus`): `SymEvalStmt` in `LLBC#` forward-simulates `StepEvalStmt` in `LLBC+` across `StateRel`.
  - Unconditional **Theorem 4.1 for LLBC#** (`forward_simulation_llbcSharp_to_llbc`): if `prog.BorrowChecks`, any `LLBC` execution of a function in `prog` on concrete `LLBCSharp.State` is safe (cannot get stuck).

---

### Layer 8: `LLBCSharp/Join/` — State Join & Collapse (Section 5 & Appendix E)

#### 8.1 `LLBCSharp/Join/MarkedState.lean` (~740 lines)
- **Imports**: `LeanDev.LLBCSharp.StateWF.Counting`, `LeanDev.LLBCSharp.LLBCPlus.RenameAnon`
- **Source**: `Join.lean:1–737`
- **Definitions**:
  - `RegionAbs.shiftAbsId`, `JoinSide` (`.left`, `.right`), `MarkedVal`, `MarkedRegionAbs`, `MarkedState`, `SLoansIncl`, `WFJoinHole`.
- **Key Lemmas**:
  - Projections `.proj .left` and `.proj .right` on `MarkedVal`, `MarkedRegionAbs`, and `MarkedState`, and `StateRel` helper rules for join.

#### 8.2 `LLBCSharp/Join/Collapse.lean` (~1,280 lines)
- **Imports**: `LeanDev.LLBCSharp.Join.MarkedState`
- **Source**: `Join.lean:738–2016`
- **Definitions**:
  - `JoinVal` (Figs. 45 & 47), `JoinState` (Fig. 46), `MergeMarkedAbs`, `Collapse`, `CollapseStar` (Fig. 48), `JoinCollapse`.
- **Key Theorems**:
  - **Lemma E.1** (`JoinVal.preserves_rel` / `join_values_le`).
  - **Lemma E.2** (`JoinState.preserves_rel` / `join_states_le`).
  - **Lemma E.3** (`MergeMarkedAbs.preserves_rel` / `collapse_merge_abs_le`).
  - **Lemma E.4** (`Collapse.preserves_rel`, `CollapseStar.preserves_rel`).
  - **Theorem 5.1** (`join_collapse_le`: if $\Omega_0 \sqcup \Omega_1 \leadsto \Omega$, then $\Omega_0 \le \Omega$ and $\Omega_1 \le \Omega$).

---

### Cross-Language Bridge: Top-Level `LeanDev/Translation/` + `LeanDev/Translation.lean` (~4,135 lines)

Moving `Translation.lean` (4,442 lines) out of `LLBCSharp/` and splitting it into `LeanDev/Translation/` + an umbrella `LeanDev/Translation.lean` mirrors the top-level convention of `PL/`, `LLBC/`, `HLLC/`, `Simulations/`, and `Examples/` while eliminating a major build bottleneck: **4,070 out of 4,135 lines (99%) only import `LeanDev.LLBC.Semantics` and `LLBCSharp/Basic/`, so they compile completely in parallel with Layers 2–7 of `LLBCSharp/`**.

*(Note: ~230 lines of single-frame coincidence proofs at `Translation.lean:1195–1233` and `1276–1467` — `ResolvePlace.to_llbc`, `ReadPlace.to_llbc`, `EvalOp.to_llbc`, `EvalRval.to_llbc`, `Reorg.to_llbc` — were superseded by `*.to_llbc_stack` and can either be deleted or derived as 3-line corollaries of `StackRel.top`.)*

#### T.1 `LeanDev/Translation/Syntax.lean` (~490 lines)
- **Imports**: `LeanDev.LLBC.Holes`, `LeanDev.LLBCSharp.Basic.Holes`
- **Source**: `LLBCSharp/Translation.lean:1–493`
- **Definitions & Key Lemmas**:
  - `toSymbolicIdent`, `toSymbolicIdent?` (active frame `0` partial projection), `ofSymbolicIdent`.
  - `toSymbolic*` / `ofSymbolic*` and round-trip identities (`ofSymbolic*_toSymbolic*`, `toSymbolic*_ofSymbolic*`) for `Field`, `Ty`, `VarTy`, `Place`, `Lit`, `Operand`, `UnOp`, `BinOp`, `Rval`, `Stmt`, `FunDecl`, `Prog`, `Outcome`, and `Cap`.
  - Preservation of `sizeof`, `fstSize`, `derefTy`, `projTy`, `Place.ty`, and `Prog.findFun?`.

#### T.2 `LeanDev/Translation/State.lean` (~830 lines)
- **Imports**: `LeanDev.LLBC.Semantics`, `LeanDev.LLBCSharp.Basic.Semantics`, `LeanDev.Translation.Syntax`
- **Source**: `LLBCSharp/Translation.lean:494–1194`, `1470–1479`, `4270–4391`
- **Definitions & Key Lemmas**:
  - `toSymbolicVal?`, `ofSymbolicVal?`, `toSymbolicVal`, `ofSymbolicVal`, and value-predicate preservation (`isLLBC`, `isConcrete`, `canTakeMutBor`, `canTakeImmBor`, `canEndMutBor`, `hasOuterLoan`, `canOverwriteInAssign`, `containsLoan`, `stripLoans`).
  - `toSymbolicValStep?`, `ofSymbolicValStep`, `toSymbolicHole?`, `ofSymbolicHole`, `toSymbolicStepResult`, `ofSymbolicStepResult`.
  - `toSymbolicState`, `ofSymbolicState`, `isSingleFrame` preservation (`set_var`, `set_unnamed`, `erase_var`), hole lookup/update coincidence (`toSymbolicState_lookup_ofSymbolicHole`, `toSymbolicState_update_ofSymbolicHole`), and `toSymbolicState_stateRel_refl`.
  - Overloaded `ToSymbolic` and `OfSymbolic` typeclasses plus `.toSymbolic` / `.ofSymbolic` dot-notation aliases across all syntax and state types.

#### T.3 `LeanDev/Translation/StackRel.lean` (~1,350 lines)
- **Imports**: `LeanDev.Translation.State`
- **Source**: `LLBCSharp/Translation.lean:1480–1592`, `1605–2850` *(optionally, the ~390 pure-`LLBC` lines `llbc_*_scoped_none` at `2461–2850` have zero `LLBCSharp` dependencies and can also live in `LeanDev/LLBC/Metatheory.lean`, shrinking this file to ~960 lines)*
- **Definitions & Key Lemmas**:
  - Variable-renaming maps `φ_top` and `pushFrameMap`.
  - `StackRel k φ Ω S` (relating multi-frame call-stack `LLBC.State` `Ω` to `k`-shifted flat `LLBCSharp.State` `S`), `SimResult k φ`, and `HoleRel φ`.
  - `StackRel.top`, `StackRel.toSymbolicState_eq`, `SimResult.to_llbc`, `HoleRel.lookup` / `lookup_inv` / `update`, `StackRel.set_scoped` / `set_unnamed` / `erase_active_var` / `popFrame` / `pushFrame_empty`, and loan/borrow/domain equivalences (`containsLoan_iff`, `freshLoan_iff`, `containsBorrowShrRes_iff`, `inDom_iff`).
  - `ResolvePlace.to_llbc_stack`, `ReadPlace.to_llbc_stack`, and `LLBC` scoped-frame non-interference lemmas (`llbc_*_scoped_none`, `llbc_stepEvalStmt_nonneg_none`).

#### T.4 `LeanDev/Translation/Coincidence.lean` (~1,400 lines)
- **Imports**: `LeanDev.Translation.StackRel`
- **Source**: `LLBCSharp/Translation.lean:1234–1275` (`CopyVal`) + `2851–3215` + `3268–4269`
- **Definitions & Key Theorems**:
  - Expression & reorganization stack coincidence: `CopyVal.to_llbc` / `of_llbc` / `iff_llbc`, `EvalOp.to_llbc_stack`, `EvalRval.to_llbc_stack`, `Reorg.to_llbc_stack`.
  - Call-frame lifecycle & staging maps: `InitVars.to_llbc_stack`, `DropVars.to_llbc_stack`, `PopReturn.to_llbc_stack`, `stageFrameMap` (`StackRel.to_stage`, `StackRel.pushFrame_stage`), `PassArgs.to_llbc_stack`, `restrictCallerMap` (`StackRel.restrict`, `StackRel.unrestrict`), `call_setup`, and `call_teardown`.
  - Full interprocedural statement coincidence across call stacks vs. `shiftVars`: `StepEvalStmt.to_llbc_stack` and top-level `StepEvalStmt.to_llbc`.

#### T.5 `LeanDev/Translation/Simulation.lean` (~65 lines — **Only File Importing `CallFraming`**)
- **Imports**: `LeanDev.Translation.Coincidence`, `LeanDev.LLBCSharp.CallFraming.ForwardSimulation`
- **Source**: `LLBCSharp/Translation.lean:4392–4442` (with `SimPreservationHyp` dropped in Phase 5)
- **Key Theorem**:
  - **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**: thin join point combining `LLBCSharp`'s `forward_simulation_llbcSharp_to_llbc` with `StepEvalStmt.to_llbc` from `Translation/Coincidence.lean` to certify safety for multi-frame `LeanDev.LLBC.StepEvalStmt`.

---

## 4. Module Import Architecture

### Layer-Level Import Flow

```mermaid
flowchart BT
    subgraph L1["Layer 1: Basic/"]
        B_Syn["Basic/Syntax"] --> B_Val["Basic/Val"] --> B_St["Basic/State"] --> B_Holes["Basic/Holes"] --> B_Ref["Basic/Refinement"] --> B_Sem["Basic/Semantics"] --> B_Sim["Basic/Simulation"]
    end

    subgraph L2["Layer 2: StateWF/"]
        WF_Cnt["StateWF/Counting"] --> WF_Bas["StateWF/Basic"] --> WF_Ref["StateWF/Refinement"] --> WF_Sem["StateWF/Semantics"]
    end

    subgraph L3["Layer 3: Reborrow/"]
        RB_Spl["Reborrow/Split"] --> RB_Clo["Reborrow/Closure"] --> RB_PL["Reborrow/PathLift"] --> RB_BR["Reborrow/BorrowRewrite"] --> RB_Sync["Reborrow/Sync"] --> RB_Post["Reborrow/PostRel"] --> RB_SB["Reborrow/SBInsideStep"] --> RB_SL["Reborrow/LoanInsideStep"]
    end

    subgraph L4["Layer 4: Reorg/"]
        RG_Base["Reorg/Base"] --> RG_Pull["Reorg/Pullback"]
        RG_Pull --> RG_ShrRes["Reorg/EndShrResBorrow"]
        RG_Pull --> RG_Act["Reorg/ActivateReserved"]
        RG_ShrRes --> RG_SL["Reorg/EndSharedLoan"]
        RG_ShrRes --> RG_MB["Reorg/EndMutBorrow"]
        RG_Pull --> RG_EP["Reorg/ExpandPair/*"]
        RG_SL & RG_MB --> RG_EA["Reorg/EndAbstraction/*"]
        RG_Act & RG_ShrRes & RG_SL & RG_MB & RG_EP & RG_EA --> RG_Pres["Reorg/Preservation"]
    end

    subgraph L5["Layer 5: LLBCPlus/"]
        LP_Ren["LLBCPlus/RenameAnon"] --> LP_Res["LLBCPlus/ResolveAndAssign"]
        LP_Res --> LP_Match["LLBCPlus/MatchBranch"] --> LP_Copy["LLBCPlus/Copy"]
        LP_Res --> LP_Mut["LLBCPlus/MutBorrow"] --> LP_ResB["LLBCPlus/ReservedBorrow"] --> LP_ShrB["LLBCPlus/SharedBorrow/*"]
        LP_Copy & LP_ShrB --> LP_Pres["LLBCPlus/Preservation"]
    end

    subgraph L6["Layer 6: SubstAndFrame/"]
        SF_Id["SubstAndFrame/IdSubst"] --> SF_Sub["SubstAndFrame/SubstPreservation"] --> SF_Uni["SubstAndFrame/Union"] --> SF_Ext["SubstAndFrame/ExtBorrowInv"] --> SF_Frm["SubstAndFrame/Frame"]
    end

    subgraph L7["Layer 7: CallFraming/"]
        CF_Proj["CallFraming/Projections"]
        CF_If["CallFraming/IfSymbolic"]
        CF_Match["CallFraming/MatchSymbolic"]
        CF_Call["CallFraming/CallSymbolic"]
        CF_Proj --> CF_If & CF_Match & CF_Call
        CF_If & CF_Match & CF_Call --> CF_Sim["CallFraming/ForwardSimulation"]
    end

    subgraph L8["Layer 8: Join/"]
        JN_Mark["Join/MarkedState"] --> JN_Col["Join/Collapse"]
    end

    subgraph TR["Top-Level Bridge: LeanDev/Translation/"]
        TR_Syn["Translation/Syntax"] --> TR_St["Translation/State"] --> TR_Stk["Translation/StackRel"] --> TR_Coin["Translation/Coincidence"] --> TR_Sim["Translation/Simulation"]
    end

    B_Sem --> WF_Cnt
    B_Sim --> WF_Sem
    WF_Sem --> RB_Spl
    WF_Sem --> RG_Base
    WF_Sem --> LP_Ren
    WF_Sem --> SF_Id
    RB_SL --> LP_ShrB
    RG_Pres --> LP_Pres
    SF_Frm --> CF_Proj
    LP_Pres --> CF_If & CF_Call
    WF_Cnt & LP_Ren --> JN_Mark

    %% Cross-language bridge outside LLBCSharp (99% compiles in parallel with Layers 2-7!)
    LLBC_Sem["LeanDev.LLBC.*"] --> TR_Syn & TR_St
    B_Holes --> TR_Syn
    B_Sem --> TR_St
    CF_Sim --> TR_Sim
    TR_Sim --> Adequacy["LeanDev/Adequacy.lean"]
```

### Top-Level Umbrella Imports
- `LeanDev/LLBCSharp.lean` simplifies to:
  ```lean
  import LeanDev.LLBCSharp.CallFraming.ForwardSimulation
  import LeanDev.LLBCSharp.Join.Collapse
  ```
  *(Zero dependencies on `LeanDev.LLBC`!)*
- `LeanDev/Translation.lean` re-exports the 5 bridge modules:
  ```lean
  import LeanDev.Translation.Syntax
  import LeanDev.Translation.State
  import LeanDev.Translation.StackRel
  import LeanDev.Translation.Coincidence
  import LeanDev.Translation.Simulation
  ```
- `LeanDev/Adequacy.lean` imports:
  ```lean
  import LeanDev.LLBC
  import LeanDev.LLBCSharp
  import LeanDev.Translation
  import LeanDev.Simulations
  import LeanDev.PL
  ```
  and drops the redundant `(hhyp : LLBCSharp.SimPreservationHyp ...)` argument across `llbcSafe_of_symEvalStmt`, `backward_simulation_pl_to_llbc_of_borrowChecks`, and `FunSafe`.

---

## 5. Phased Refactoring Implementation Order

1. **Phase 1 — Delete Dead Code & Deduplicate `Reborrow/`**:
   - Delete `ReborrowPathHelpers.lean`.
   - Extract `Val.BorrowRewrite` and the shared resolution-lifting lemmas from `ReborrowLoanInsideHelpers.lean`, `ReborrowSBInsideHelpers.lean`, and `ReborrowInsideStepHelpers.lean` into `LLBCSharp/Reborrow/BorrowRewrite.lean`.
   - Move `Val.PathLift` / `Val.PathLiftIn` from `LLBCPlusPreservation.lean:14164–14226` into `LLBCSharp/Reborrow/PathLift.lean` alongside `Val.RPathLift`.
2. **Phase 2 — Split `Basic/` and `StateWF/`, and Extract Top-Level `LeanDev/Translation/`**:
   - Split `Syntax.lean` into `Basic/Syntax.lean` (including `Stmt.shiftVars` & `shiftVars_eq_*` from `Translation.lean`), `Basic/Val.lean`, and `Basic/State.lean` (mirroring `LeanDev/LLBC/`).
   - Move `StateRelM` out of `ReorgEdge_EndShrResBorrow.lean` into `Basic/Refinement.lean`.
   - Merge the counting frameworks from `Utils.lean` and `ReorgPreservation.lean:7079–7340` into `StateWF/Counting.lean`.
   - Split `StateWF.lean` into `Basic.lean` (including `State.EnvIsEnvVal`), `Refinement.lean`, and `Semantics.lean`.
   - Move and split `LLBCSharp/Translation.lean` into `LeanDev/Translation/{Syntax,State,StackRel,Coincidence,Simulation}.lean` + umbrella `LeanDev/Translation.lean` (removing `import LeanDev.LLBCSharp.Translation` from `LeanDev/LLBCSharp.lean` and adding `import LeanDev.Translation` to `LeanDev/Adequacy.lean`). At this point, `LeanDev/LLBCSharp/` has **zero imports from `LeanDev.LLBC`**, and `Translation/{Syntax,State,StackRel,Coincidence}.lean` compile completely in parallel with `LLBCSharp/` Layers 2–7.
3. **Phase 3 — Split `Reorg/` and Eliminate `ReorgEdgeCaseHyp`**:
   - Split `ReorgPreservation.lean` into `Reorg/Base.lean`, `Reorg/Pullback.lean`, and `Reorg/ActivateReserved.lean`.
   - Have `Reorg/Preservation.lean` import all edge-case modules and prove `Reorg.preserves_rel` unconditionally.
4. **Phase 4 — Split `LLBCPlus/` and Eliminate `RvalEdgeCaseHyp`**:
   - Extract `ResolveAndAssign.lean`, `MatchBranch.lean`, `Copy.lean`, `MutBorrow.lean`, `ReservedBorrow.lean`, and `SharedBorrow.lean` from `LLBCPlusPreservation.lean`.
   - Prove `EvalOp.preserves_rel`, `EvalRval.preserves_rel`, and `StepEvalStmt.preserves_rel` unconditionally in `LLBCPlus/Preservation.lean`.
5. **Phase 5 — Unify `SubstAndFrame/`, Split `CallFraming/`, and Wire `Adequacy`**:
   - Unify `SubstAvoidsFrame` as a special case of `CallFrameSubst` in `SubstAndFrame/Frame.lean`.
   - Split `CallFraming.lean` into `Projections.lean`, `IfSymbolic.lean`, `MatchSymbolic.lean`, `CallSymbolic.lean`, and `ForwardSimulation.lean`.
   - Update `LeanDev/Translation/Simulation.lean` to import `LeanDev.LLBCSharp.CallFraming.ForwardSimulation` and remove `hhyp : SimPreservationHyp` from `forward_simulation_llbcSharp_to_llbc_compiled`.
   - Delete `Instantiations.lean` and drop `SimPreservationHyp` across `llbcSafe_of_symEvalStmt`, `backward_simulation_pl_to_llbc_of_borrowChecks`, and `FunSafe` in `LeanDev/Adequacy.lean`.
