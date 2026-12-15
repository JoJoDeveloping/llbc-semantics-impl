import LeanDev.Examples.Aoc.Aoc2018Day03Part1Sort
import LeanDev.Examples.Aoc.Aoc2018Day03Part1BTree

/-!
# Advent of Code 2018 Day 03 Part 1 (`part1`) in Safe Borrow-Checked `LLBC`

End-to-end verified `LLBC` implementation of AoC 2018 Day 03 Part 1 (`2018/day03/src/main.rs:3-63`)
importing the modular companion modules:
- `LeanDev.Examples.Aoc.Aoc2018Day03Part1Sort`: `Vec<Event>` container & insertion sort (`sort_events`).
- `LeanDev.Examples.Aoc.Aoc2018Day03Part1BTree`: `Vec<Int × Int>` container, sorted-`Vec` `BTreeMap`
  operations, and `part1_apply_event_val`.

This top-level module provides:
1. Flat 1-loop `LLBC` declarations & `#compile_llbc` derivations for `ev_get_at`,
   `part1_col_events_val`, `part1_col_iter`, `part1`, `push_rect_events`, and `main`.
2. Universal `wpPure` correctness & panic-freedom (`wp_part1`, `wp_part1_bbox`, `wp_main`).
3. Closed end-to-end `PL.Iris` `.NotStuck` adequacy (`main_aoc2018_day03_part1_adequate`).
-/

namespace LeanDev.LLBC.Aoc2018Day03.Part1

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBC.Aoc2018Day03 LeanDev.LLBCSharp.IrisWP LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Container & Program Wiring -/

abbrev eventTy : LLBC.Ty := Sort.eventTy
abbrev vecEventTy : LLBC.Ty := Sort.vecEventTy
abbrev colEntryTy : LLBC.Ty := BTree.colEntryTy
abbrev vecColTy : LLBC.Ty := BTree.vecColTy

def externFuns : List (ExternFun EmptyE) := Sort.evExternFuns ++ BTree.colExternFuns

/-! ## Section 2: Flat `LLBC` Declarations & `#compile_llbc` Compilation -/

section Declarations

private def EV_SHR_G : TypedVar := Var.of "events" (.ref 0 vecEventTy)
private def EV_REF_TR : TypedVar := Var.of "events" (.refMut 0 vecEventTy)
private def R_EV_G : TypedVar := Var.of "r_ev" (.ref 0 vecEventTy)
private def M_EV_TR : TypedVar := Var.of "m_ev" (.refMut 0 vecEventTy)
private def EREF_SHR_G : TypedVar := Var.of "eref_shr" (.ref 0 eventTy)
private def IDX_G : TypedVar := Var.of "idx" .int
private def RET_EVENT : TypedVar := Var.of "ret" eventTy
private def RET_INT : TypedVar := Var.of "ret" .int
private def RET_UNIT : TypedVar := Var.of "ret" .unit
private def RET_COL_INT : TypedVar := Var.of "ret" (.pair vecColTy .int)

private def COL_SHR_G : TypedVar := Var.of "col" (.ref 0 vecColTy)
private def R_COL_G : TypedVar := Var.of "r_col" (.ref 0 vecColTy)
private def N_CI : TypedVar := Var.of "n_col" .int
private def OVERLAP_CI : TypedVar := Var.of "overlapping" .int
private def SUM_CI : TypedVar := Var.of "sum" .int
private def LAST_Y_CI : TypedVar := Var.of "last_y" .int
private def K_CI : TypedVar := Var.of "k" .int
private def KV_CI : TypedVar := Var.of "kv" colEntryTy
private def DIFF_CI : TypedVar := Var.of "diff" .int

private def EVENTS_P1 : TypedVar := Var.of "events" vecEventTy
private def EV_TMP_P1 : TypedVar := Var.of "ev_tmp" vecEventTy
private def COL_P1 : TypedVar := Var.of "col" vecColTy
private def COL_TMP_P1 : TypedVar := Var.of "col_tmp" vecColTy
private def COL_J_P1 : TypedVar := Var.of "col_j" (.pair vecColTy .int)
private def LAST_X_P1 : TypedVar := Var.of "last_x" .int
private def OVERLAP_P1 : TypedVar := Var.of "overlapping" .int
private def TOTAL_P1 : TypedVar := Var.of "total" .int
private def I_P1 : TypedVar := Var.of "i" .int
private def J_P1 : TypedVar := Var.of "j" .int
private def N_P1 : TypedVar := Var.of "n_len" .int
private def X_P1 : TypedVar := Var.of "x" .int
private def EV_P1 : TypedVar := Var.of "ev" eventTy
private def TMP_P1 : TypedVar := Var.of "tmp" .int
private def C_P1 : TypedVar := Var.of "c" .bool
private def U_P1 : TypedVar := Var.of "u_tmp" .unit

def evGetAtDecl : LLBC.FunDecl := {
  name := "ev_get_at", regions := [0], params := [EV_SHR_G.decl, IDX_G.decl]
  locals := [R_EV_G.decl, EREF_SHR_G.decl], retVar := RET_EVENT, retTy := eventTy
  body := seq [R_EV_G.assign_to (EV_SHR_G.deref.borrowed Shr), call EREF_SHR_G "ev_vec_index" [R_EV_G.moved, IDX_G.copied],
    RET_EVENT.assign_to EREF_SHR_G.deref.copied, ret] }

/-- Applies all events at x-coordinate `x` starting from index `j`, returning `(col', j')`. -/
def part1ColEventsValDecl : LLBC.FunDecl := {
  name := "part1_col_events_val", regions := [0]
  params := [EV_SHR_G.decl, COL_P1.decl, X_P1.decl, J_P1.decl]
  locals := [R_EV_G.decl, N_P1.decl, EV_P1.decl, C_P1.decl]
  retVar := RET_COL_INT, retTy := .pair vecColTy .int
  body := seq [R_EV_G.assign_to (EV_SHR_G.deref.borrowed Shr), call N_P1 "ev_vec_len" [R_EV_G.moved],
    looping (seq [C_P1.assign_to (N_P1.copied.le J_P1.copied),
      ifthen C_P1.copied (break_n 0)
        (seq [R_EV_G.assign_to (EV_SHR_G.deref.borrowed Shr), call EV_P1 "ev_get_at" [R_EV_G.moved, J_P1.copied],
          C_P1.assign_to (((EV_P1.field Fst).copied).eq X_P1.copied),
          ifthen C_P1.copied
            (seq [call COL_P1 "part1_apply_event_val" [COL_P1.moved, ((EV_P1.field Snd).field Fst).copied, ((EV_P1.field Snd).field Snd).copied],
              J_P1.assign_to (J_P1.copied.add (i 1)), continue_n 0])
            (break_n 0)])]),
    RET_COL_INT.assign_to (p COL_P1.moved J_P1.copied), ret] }

/-- Scans the sorted difference-array column `col` to compute total overlapping y-length. -/
def part1ColIterDecl : LLBC.FunDecl := {
  name := "part1_col_iter", regions := [0], params := [COL_SHR_G.decl]
  locals := [R_COL_G.decl, N_CI.decl, OVERLAP_CI.decl, SUM_CI.decl, LAST_Y_CI.decl, K_CI.decl, KV_CI.decl, DIFF_CI.decl, C_P1.decl]
  retVar := RET_INT, retTy := .int
  body := seq [R_COL_G.assign_to (COL_SHR_G.deref.borrowed Shr), call N_CI "col_vec_len" [R_COL_G.moved],
    OVERLAP_CI.assign_to (i 0), SUM_CI.assign_to (i 0), LAST_Y_CI.assign_to (i 0), K_CI.assign_to (i 0), DIFF_CI.assign_to (i 0),
    looping (seq [C_P1.assign_to (N_CI.copied.le K_CI.copied),
      ifthen C_P1.copied (break_n 0)
        (seq [R_COL_G.assign_to (COL_SHR_G.deref.borrowed Shr), call KV_CI "col_get_at" [R_COL_G.moved, K_CI.copied],
          C_P1.assign_to (SUM_CI.copied.le (i 1)),
          ifthen C_P1.copied skip
            (seq [DIFF_CI.assign_to (((KV_CI.field Fst).copied).sub LAST_Y_CI.copied),
              OVERLAP_CI.assign_to (OVERLAP_CI.copied.add DIFF_CI.copied)]),
          SUM_CI.assign_to (SUM_CI.copied.add ((KV_CI.field Snd).copied)),
          LAST_Y_CI.assign_to ((KV_CI.field Fst).copied),
          K_CI.assign_to (K_CI.copied.add (i 1)), continue_n 0])]),
    RET_INT.assign_to OVERLAP_CI.copied, ret] }

/-- Faithful imperative `LLBC` translation of `fn part1(mut events: Vec<(i64, i64, i64)>) -> i64` (`2018/day03/src/main.rs:3-63`). -/
def part1Decl : LLBC.FunDecl := {
  name := "part1", regions := [], params := [EVENTS_P1.decl], retVar := RET_INT, retTy := .int
  locals := [EV_TMP_P1.decl, R_EV_G.decl, M_EV_TR.decl, COL_P1.decl, COL_TMP_P1.decl, COL_J_P1.decl, R_COL_G.decl,
             LAST_X_P1.decl, OVERLAP_P1.decl, TOTAL_P1.decl, I_P1.decl, N_P1.decl, X_P1.decl, EV_P1.decl,
             TMP_P1.decl, C_P1.decl, U_P1.decl]
  body := seq [M_EV_TR.assign_to (EVENTS_P1.borrowed Mut), call U_P1 "sort_events" [M_EV_TR.moved],
    call COL_P1 "col_vec_new" [], R_EV_G.assign_to (EVENTS_P1.borrowed Shr), call N_P1 "ev_vec_len" [R_EV_G.moved],
    EV_TMP_P1.assign_to EVENTS_P1.moved, EVENTS_P1.assign_to EV_TMP_P1.moved,
    LAST_X_P1.assign_to (i 0), OVERLAP_P1.assign_to (i 0), TOTAL_P1.assign_to (i 0), I_P1.assign_to (i 0),
    looping (seq [C_P1.assign_to (N_P1.copied.le I_P1.copied),
      ifthen C_P1.copied (break_n 0)
        (seq [R_EV_G.assign_to (EVENTS_P1.borrowed Shr), call EV_P1 "ev_get_at" [R_EV_G.moved, I_P1.copied],
          EV_TMP_P1.assign_to EVENTS_P1.moved, EVENTS_P1.assign_to EV_TMP_P1.moved,
          X_P1.assign_to ((EV_P1.field Fst).copied), TMP_P1.assign_to (X_P1.copied.sub LAST_X_P1.copied),
          TMP_P1.assign_to (OVERLAP_P1.copied.mul TMP_P1.copied), TOTAL_P1.assign_to (TOTAL_P1.copied.add TMP_P1.copied),
          LAST_X_P1.assign_to X_P1.copied,
          R_EV_G.assign_to (EVENTS_P1.borrowed Shr),
          call COL_J_P1 "part1_col_events_val" [R_EV_G.moved, COL_P1.moved, X_P1.copied, I_P1.copied],
          EV_TMP_P1.assign_to EVENTS_P1.moved, EVENTS_P1.assign_to EV_TMP_P1.moved,
          COL_P1.assign_to ((COL_J_P1.field Fst).moved), I_P1.assign_to ((COL_J_P1.field Snd).moved),
          R_COL_G.assign_to (COL_P1.borrowed Shr), call OVERLAP_P1 "part1_col_iter" [R_COL_G.moved],
          COL_TMP_P1.assign_to COL_P1.moved, COL_P1.assign_to COL_TMP_P1.moved,
          continue_n 0])]),
    call U_P1 "col_vec_free" [COL_P1.moved], call U_P1 "ev_vec_free" [EVENTS_P1.moved],
    RET_INT.assign_to TOTAL_P1.copied, ret] }

private def X_PR : TypedVar := Var.of "x" .int
private def Y_PR : TypedVar := Var.of "y" .int
private def W_PR : TypedVar := Var.of "w" .int
private def H_PR : TypedVar := Var.of "h" .int
private def XW_PR : TypedVar := Var.of "xw" .int
private def NH_PR : TypedVar := Var.of "nh" .int
private def YH_PR : TypedVar := Var.of "yh" colEntryTy
private def EV_PR : TypedVar := Var.of "ev" eventTy

/-- Pushes `(x, (y, h))` and `(x + w, (y, 0 - h))` onto `events`, matching `main.rs:103-104`. -/
def pushRectEventsDecl : LLBC.FunDecl := {
  name := "push_rect_events", regions := [0], retVar := RET_UNIT, retTy := .unit
  params := [EV_REF_TR.decl, X_PR.decl, Y_PR.decl, W_PR.decl, H_PR.decl]
  locals := [M_EV_TR.decl, XW_PR.decl, NH_PR.decl, YH_PR.decl, EV_PR.decl, U_P1.decl]
  body := seq [YH_PR.assign_to (p Y_PR.copied H_PR.copied), EV_PR.assign_to (p X_PR.copied YH_PR.moved),
    M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), call U_P1 "ev_vec_push" [M_EV_TR.moved, EV_PR.moved],
    XW_PR.assign_to (X_PR.copied.add W_PR.copied), NH_PR.assign_to ((i 0).sub H_PR.copied),
    YH_PR.assign_to (p Y_PR.copied NH_PR.copied), EV_PR.assign_to (p XW_PR.copied YH_PR.moved),
    M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), call U_P1 "ev_vec_push" [M_EV_TR.moved, EV_PR.moved],
    RET_UNIT.assign_to u, ret] }

private def ANS_M : TypedVar := Var.of "ans" .int

/-- Entry point constructing `exampleEvents`, running `part1` (which frees `col` and `events`), and asserting `ans == 4`. -/
def mainDecl : LLBC.FunDecl := {
  name := "main", regions := [], params := []
  locals := [EVENTS_P1.decl, M_EV_TR.decl, ANS_M.decl, C_P1.decl, U_P1.decl], retVar := RET_UNIT, retTy := .unit
  body := seq [call EVENTS_P1 "ev_vec_new" [],
    M_EV_TR.assign_to (EVENTS_P1.borrowed Mut), call U_P1 "push_rect_events" [M_EV_TR.moved, i 1, i 3, i 4, i 4],
    M_EV_TR.assign_to (EVENTS_P1.borrowed Mut), call U_P1 "push_rect_events" [M_EV_TR.moved, i 3, i 1, i 4, i 4],
    M_EV_TR.assign_to (EVENTS_P1.borrowed Mut), call U_P1 "push_rect_events" [M_EV_TR.moved, i 5, i 5, i 2, i 2],
    call ANS_M "part1" [EVENTS_P1.moved], C_P1.assign_to (ANS_M.copied.eq (i 4)), assert_ C_P1.copied,
    RET_UNIT.assign_to u, ret] }

def safeFuns : LLBC.Prog :=
  Sort.sortSafeFuns ++ BTree.btreeSafeFuns ++
  [evGetAtDecl, part1ColEventsValDecl, part1ColIterDecl, part1Decl, pushRectEventsDecl, mainDecl]

def symExternStubs : LLBCSharp.Prog :=
  [(VecLib.vecNewSigOf eventTy "ev_vec_new").toSymbolicStub, (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub,
   (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub, (VecLib.vecPopSigOf eventTy "ev_vec_pop").toSymbolicStub,
   (VecLib.vecIndexSigOf eventTy "ev_vec_index").toSymbolicStub, (VecLib.vecIndexMutSigOf eventTy "ev_vec_index_mut").toSymbolicStub,
   (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub, (VecLib.vecNewSigOf colEntryTy "col_vec_new").toSymbolicStub,
   (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub, (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub,
   (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub, (VecLib.vecIndexSigOf colEntryTy "col_vec_index").toSymbolicStub,
   (VecLib.vecIndexMutSigOf colEntryTy "col_vec_index_mut").toSymbolicStub, (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub]

def symProg : LLBCSharp.Prog := LLBCSharp.toSymbolicProg safeFuns ++ symExternStubs

@[reducible] private def noExtUnw : LLBCSharp.FunName → Bool := fun _ => Bool.false
@[reducible] def mayUnwindSub (nm : LLBCSharp.FunName) : Bool :=
  nm == "ev_vec_index" || nm == "ev_vec_index_mut" || nm == "col_vec_index" || nm == "col_vec_index_mut" ||
  nm == "ev_get_at" || nm == "col_get_at" ||
  nm == "sort_events_shift_val" || nm == "sort_events_val" || nm == "sort_events" ||
  nm == "btree_find_pos" || nm == "btree_entry_or_default" || nm == "btree_remove" ||
  nm == "btree_update_delta_val" || nm == "part1_apply_event_val" ||
  nm == "part1_col_events_val" || nm == "part1_col_iter" || nm == "part1"

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv [("ev_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf eventTy "ev_vec_index").toSymbolicStub Sort.evVecIndexFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl evGetAtDecl, (VecLib.vecIndexSigOf eventTy "ev_vec_index").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl evGetAtDecl)
attribute [irreducible] ev_get_at

set_option synthInstance.maxSize 1024 in set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub Sort.evVecLenFn),
     ("ev_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl evGetAtDecl) ev_get_at),
     ("part1_apply_event_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.part1ApplyEventValDecl) BTree.part1_apply_event_val)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl part1ColEventsValDecl,
    (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl evGetAtDecl,
    LLBCSharp.toSymbolicFunDecl BTree.part1ApplyEventValDecl]
  (LLBCSharp.toSymbolicFunDecl part1ColEventsValDecl)
attribute [irreducible] part1_col_events_val

set_option synthInstance.maxSize 1024 in set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("col_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub BTree.colVecLenFn),
     ("col_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.colGetAtDecl) BTree.col_get_at)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl part1ColIterDecl,
    (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl BTree.colGetAtDecl]
  (LLBCSharp.toSymbolicFunDecl part1ColIterDecl)
attribute [irreducible] part1_col_iter

set_option synthInstance.maxSize 1024 in set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 80) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("sort_events", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl Sort.sortEventsDecl) Sort.sort_events),
     ("col_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf colEntryTy "col_vec_new").toSymbolicStub BTree.colVecNewFn),
     ("ev_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub Sort.evVecLenFn),
     ("ev_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl evGetAtDecl) ev_get_at),
     ("part1_col_events_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1ColEventsValDecl) part1_col_events_val),
     ("part1_col_iter", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1ColIterDecl) part1_col_iter),
     ("col_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub BTree.colVecFreeFn),
     ("ev_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub Sort.evVecFreeFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl part1Decl,
    LLBCSharp.toSymbolicFunDecl Sort.sortEventsDecl,
    (VecLib.vecNewSigOf colEntryTy "col_vec_new").toSymbolicStub,
    (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl evGetAtDecl,
    LLBCSharp.toSymbolicFunDecl part1ColEventsValDecl,
    LLBCSharp.toSymbolicFunDecl part1ColIterDecl,
    (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub,
    (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl part1Decl)
attribute [irreducible] part1

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv [("ev_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub Sort.evVecPushFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl pushRectEventsDecl, (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl pushRectEventsDecl)
attribute [irreducible] push_rect_events

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf eventTy "ev_vec_new").toSymbolicStub Sort.evVecNewFn),
     ("push_rect_events", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRectEventsDecl) push_rect_events),
     ("part1", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1Decl) part1)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl mainDecl, (VecLib.vecNewSigOf eventTy "ev_vec_new").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl pushRectEventsDecl, LLBCSharp.toSymbolicFunDecl part1Decl]
  (LLBCSharp.toSymbolicFunDecl mainDecl)
attribute [irreducible] main

end Declarations

/-! ## Section 3: Universal `wpPure` Correctness & Panic-Freedom (`wp_part1` & `wp_part1_bbox`) -/

section WPSpecs
variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private theorem wpPure_later_intro {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]; imodintro; inext; exact h

private theorem wpPure_wand {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R}
    {Φ₁ Φ₂ : R → IProp GF} (ht : ⊢ wpPure ⊤ t Φ₁) (hΦ : ⊢ ∀ x, Φ₁ x -∗ Φ₂ x) : ⊢ wpPure ⊤ t Φ₂ := by
  dsimp only [wpPure, ITree.Iris.wp] at ht ⊢
  iapply (wpWith_wand (Φ₁ := Φ₁))
  · exact hΦ
  · exact ht

private theorem wpPure_catchUnwind_apply {α : Type} (t : ITree (BaseE ⊕ₑ EmptyE) α) (Q : α → Prop)
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (Φ : α ⊕ PUnit → IProp GF) (hΦ : ⊢ ∀ x, ⌜Q x⌝ -∗ Φ (.inl x)) : ⊢ wpPure ⊤ t.catchUnwind Φ := by
  dsimp only [wpPure, ITree.Iris.wp, ITree.Iris.wpWith] at ht ⊢
  rw [ITree.Iris.wpWithAbort_catchUnwind_eq]; ihave Ht := ht; ihave HΦ := hΦ
  iapply (ITree.Iris.wpWithAbort_wand_fupd (MSpecs := MagicSpecs.empty) (M := ⊤)) $$ [] [] [HΦ] Ht
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro %x %hx; imodintro; iapply HΦ; ipureintro; exact hx

private theorem wp_loop_inv_apply {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ EmptyE) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF)
    (hstep : ⊢ ∀ a, I a -∗ wpPure ⊤ (body a) (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : ⊢ I a₀) : ⊢ wpPure ⊤ (ITree.loop body a₀) Φ := by
  iapply (ITree.Iris.wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I body a₀ Φ)
  · iintro !>; istop; exact hstep
  · iapply hinit

local macro "simp_binds" : tactic => `(tactic| repeat (erw [ITree.bind_ret]; try dsimp only))
local macro "simp_ty" : tactic => `(tactic|
  try dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.EraseTuple])

theorem wp_ev_get_at {xs : List Event} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    ⊢@{IProp GF} wpPure ⊤ (ev_get_at (xs, idx)) (fun r => iprop(⌜r = xs[idx.toNat]'hlt⌝)) := by
  unfold ev_get_at; simp_ty; apply wpPure_later_intro
  erw [Sort.evVecIndexFn_ok hnn hlt]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; rfl

theorem wp_part1_col_events_val {rects : List Rect} {events : List Event} {x i : Int} {col : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hsort_ev : events.Pairwise (fun a b => a.1 ≤ b.1))
    (hi : i < (events.length : Int)) (hi_nat : i.toNat < events.length) (hx : x = (events[i.toNat]'hi_nat).1)
    (henter : Part1ColEventsInvInt rects events x i col i) :
    ⊢@{IProp GF} wpPure ⊤ (part1_col_events_val (events, col, x, i))
      (fun (col', j') => iprop(⌜Part1ColEventsPostInt rects events x i col' j'⌝)) := by
  unfold part1_col_events_val; simp_ty; apply wpPure_later_intro; dsimp only [Sort.evVecLenFn]; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun r => iprop(⌜match r with
    | .inl v => Part1ColEventsPostInt rects events x i v.1.2.1 v.1.2.2.2.2.1 ∧ ∃ l, v.2.2 [] = .ret l
    | .inr (.inl _) => False
    | .inr (.inr (.inl _)) => False
    | .inr (.inr (.inr v)) => Part1ColEventsPostInt rects events x i v.1.2.1 v.1.2.2.2.1⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.2.1 = events ∧ a.1.2.2.2.1 = (events.length : Int) ∧ a.1.2.2.2.2.1 = x ∧
        Part1ColEventsInvInt rects events x i a.1.1 a.1.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hev, %hn, %hx_a, %hinv⟩
      by_cases hj_ge : a.1.2.2.2.1 ≤ a.1.2.2.1
      · erw [ite_eq_left hj_ge]; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
        exact part1ColEventsInvInt_exit_end hi hinv (by omega)
      · erw [ite_eq_right hj_ge]
        have hj_int : a.1.2.2.1 < (events.length : Int) := by omega
        have hj_nat : a.1.2.2.1.toNat < events.length := by have := hinv.2.1; omega
        have hj_a : a.1.2.2.1.toNat < a.1.2.1.length := by rw [hev]; exact hj_nat
        apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_ev_get_at hinv.2.1 hj_a) _ ?_
        iintro %ev_j %hev_j; (try dsimp only)
        have hevj_eq : ev_j = events[a.1.2.2.1.toNat]'hj_nat := by subst hev; exact hev_j
        by_cases heq_x : ev_j.1 = a.1.2.2.2.2.1
        · erw [ite_eq_left heq_x]; apply wpPure_later_intro; wp_bind
          have hev_pair : events[a.1.2.2.1.toNat]'hj_nat = (x, (ev_j.2.1, ev_j.2.2)) := by
            rw [← hevj_eq, ← hx_a, ← heq_x]
          refine wpPure_catchUnwind_apply _ _ (BTree.wp_part1_apply_event_val hvalid hperm hinv hj_int hj_nat hev_pair) _ ?_
          iintro %col' %hcol'; (try dsimp only); erw [wpPure_ret]; imodintro; inext; ipureintro
          exact ⟨hev, hn, hx_a, hcol'⟩
        · erw [ite_eq_right heq_x]; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
          refine ⟨part1ColEventsInvInt_exit_ne hsort_ev hinv hi hi_nat hx hj_int hj_nat ?_, _, rfl⟩
          rw [← hevj_eq, ← hx_a]; exact heq_x
    · ipureintro; exact ⟨rfl, rfl, rfl, henter⟩
  · iintro %r %hr; rcases r with v | (u | (u | v))
    · rcases v with ⟨_, _, vb⟩; dsimp only at hr ⊢; rcases hr with ⟨hpost, l, hl⟩
      rw [hl]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact hpost
    · exact False.elim hr
    · exact False.elim hr
    · dsimp only at hr ⊢; erw [wpPure_ret]; imodintro; ipureintro; exact hr

theorem wp_part1_col_iter (col : List (Int × Int)) :
    ⊢@{IProp GF} wpPure ⊤ (part1_col_iter col)
      (fun overlapping => iprop(⌜overlapping = overlapSliceLen col⌝)) := by
  unfold part1_col_iter; simp_ty; apply wpPure_later_intro; dsimp only [BTree.colVecLenFn]; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun r => iprop(⌜match r with
    | .inl _ => False
    | .inr v => v.1.2.2.2.2.2.2.1 = overlapSliceLen col⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.1 = col ∧ a.1.2.2.2.2.1 = (col.length : Int) ∧
        Part1ColIterInvInt col a.1.2.2.2.2.2.1 a.1.2.2.2.2.2.2.1 a.1.2.2.2.1 a.1.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hcol, %hn, %hinv⟩
      by_cases hk_ge : a.1.2.2.2.2.1 ≤ a.1.2.2.1
      · erw [ite_eq_left hk_ge]; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
        exact part1ColIterInvInt_exit hinv (by omega)
      · erw [ite_eq_right hk_ge]
        have hk_int : a.1.2.2.1 < (col.length : Int) := by omega
        have hk_nat : a.1.2.2.1.toNat < col.length := by have := hinv.1; omega
        have hk_a : a.1.2.2.1.toNat < a.1.1.length := by rw [hcol]; exact hk_nat
        apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (BTree.wp_col_get_at hinv.1 hk_a) _ ?_
        iintro %kv %hkv; (try dsimp only)
        have hkv_col : col[a.1.2.2.1.toNat]'hk_nat = (kv.1, kv.2) := by subst hcol; exact hkv.symm
        by_cases hsum_le : a.1.2.2.2.2.2.2.1 ≤ 1
        · erw [ite_eq_left hsum_le]; erw [wpPure_ret]; imodintro; inext; ipureintro
          exact ⟨hcol, hn, part1ColIterInvInt_step_le hinv hk_int hk_nat hkv_col (by omega)⟩
        · erw [ite_eq_right hsum_le]; erw [wpPure_ret]; imodintro; inext; ipureintro
          exact ⟨hcol, hn, part1ColIterInvInt_step_gt hinv hk_int hk_nat hkv_col (by omega)⟩
    · ipureintro; exact ⟨rfl, rfl, part1ColIterInvInt_init col⟩
  · iintro %r %hr; rcases r with u | v
    · exact False.elim hr
    · dsimp only at hr ⊢; erw [wpPure_ret]; imodintro; ipureintro; exact hr

/-- Universal correctness & panic-freedom specification for `part1`:
    for **all** `rects : List Rect` and `events : List Event` with `(∀ r ∈ rects, ValidRect r)`
    and `List.Perm (mkEvents rects) events`, `part1 events` executes without panic or OOB access
    and returns `overlapArea rects`. -/
theorem wp_part1 (rects : List Rect) (events : List Event)
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (part1 events)
      (fun r => iprop(⌜r = overlapArea rects⌝)) := by
  unfold part1; simp_ty; apply wpPure_later_intro; wp_bind
  refine wpPure_wand (Sort.wp_sort_events events) ?_
  iintro %sres ⟨%sback, %evs', %hsres, %hsback, %hperm_s, %hsort_s⟩
  rw [hsres]; dsimp only; rw [hsback]; simp_binds
  apply wpPure_later_intro; (try dsimp only [BTree.colVecNewFn]); simp_binds
  apply wpPure_later_intro; (try dsimp only [Sort.evVecLenFn]); simp_binds; wp_bind
  have hperm' : List.Perm (mkEvents rects) evs' := hperm.trans hperm_s
  refine wpPure_wand (Φ₁ := fun r => iprop(⌜match r with
    | .inl _ => False
    | .inr (.inl _) => False
    | .inr (.inr (.inl _)) => False
    | .inr (.inr (.inr v)) => v.2.2.2.2.2.2.2.1 = overlapArea rects⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.2.1 = evs' ∧ a.2.2.2.2.1 = (evs'.length : Int) ∧
        Part1OuterInvInt rects evs' a.1 a.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hevs, %hn, %hinv⟩
      by_cases hge : a.2.2.2.2.1 ≤ a.2.2.1
      · erw [ite_eq_left hge]; erw [wpPure_ret]; imodintro; ipureintro
        dsimp only; exact part1OuterInvInt_exit hvalid hperm' hinv (by omega)
      · erw [ite_eq_right hge]
        have hi_int : a.2.2.1 < (evs'.length : Int) := by omega
        have hi_nat : a.2.2.1.toNat < evs'.length := by have := hinv.1; omega
        have hi_a : a.2.2.1.toNat < a.2.1.length := by rw [hevs]; exact hi_nat
        apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_ev_get_at hinv.1 hi_a) _ ?_
        iintro %ev_i %hev_i; (try dsimp only)
        have hx_eq : ev_i.1 = (evs'[a.2.2.1.toNat]'hi_nat).1 := by rw [hev_i]; subst hevs; rfl
        have henter := part1OuterInvInt_enter_colEvents hvalid hperm' hinv hi_int hi_nat hx_eq
        apply wpPure_later_intro; wp_bind
        have hcol_ev : ⊢@{IProp GF} wpPure ⊤ (part1_col_events_val (a.2.1, a.1, ev_i.1, a.2.2.1))
            (fun (col', j') => iprop(⌜Part1ColEventsPostInt rects evs' ev_i.1 a.2.2.1 col' j'⌝)) := by
          rw [hevs]; exact wp_part1_col_events_val hvalid hperm' hsort_s hi_int hi_nat hx_eq henter
        refine wpPure_catchUnwind_apply _ _ hcol_ev _ ?_
        iintro %p_cj %hpost_j; rcases p_cj with ⟨col', j'⟩; dsimp only at hpost_j ⊢
        apply wpPure_later_intro; wp_bind
        refine wpPure_catchUnwind_apply _ _ (wp_part1_col_iter col') _ ?_
        iintro %ov' %hov'; (try dsimp only); erw [wpPure_ret]; imodintro; inext; ipureintro
        exact ⟨hevs, hn, (part1OuterInvInt_step hvalid hperm' hsort_s hinv hi_int hi_nat hx_eq hpost_j hov').2⟩
    · ipureintro; exact ⟨rfl, rfl, part1OuterInvInt_init rects evs' 0⟩
  · iintro %r %hr; rcases r with u | (u | (u | v))
    · exact False.elim hr
    · exact False.elim hr
    · exact False.elim hr
    · dsimp only at hr ⊢; apply wpPure_later_intro; (try dsimp only [BTree.colVecFreeFn]); simp_binds
      apply wpPure_later_intro; (try dsimp only [Sort.evVecFreeFn]); simp_binds
      erw [wpPure_ret]; imodintro; ipureintro; exact hr

/-- Arbitrary bounding-box corollary of `wp_part1`: for any bounding box `[xMin, xMax) × [yMin, yMax)`
    containing `rects`, `part1 events` returns `overlapCellsInBox rects xMin xMax yMin yMax`. -/
theorem wp_part1_bbox (rects : List Rect) (events : List Event)
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (xMin xMax yMin yMax : Int) (hx : xMin ≤ xMax) (hy : yMin ≤ yMax)
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (part1 events)
      (fun r => iprop(⌜r = overlapCellsInBox rects xMin xMax yMin yMax⌝)) := by
  rw [overlapCellsInBox_eq_overlapArea rects hvalid hx hy hbbox]
  exact wp_part1 rects events hvalid hperm

theorem wp_push_rect_events (xs : List Event) (x y w h : Int) :
    ⊢@{IProp GF} wpPure ⊤ (push_rect_events (xs, x, y, w, h))
      (fun (_, back) => iprop(⌜back () = .ret ((xs ++ [(x, (y, h))]) ++ [(x + w, (y, 0 - h))])⌝)) := by
  unfold push_rect_events; simp_ty; dsimp only [Sort.evVecPushFn]
  apply wpPure_later_intro; simp_binds; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; rfl

private theorem exampleRects_all_valid : ∀ r ∈ exampleRects, ValidRect r := by decide

theorem wp_main : ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  unfold main; simp_ty; apply wpPure_later_intro; dsimp only [Sort.evVecNewFn]; simp_binds
  apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_push_rect_events [] 1 3 4 4) ?_
  iintro %p1 %hb1; rcases p1 with ⟨_, back1⟩; dsimp only at hb1 ⊢; rw [hb1]; simp_binds
  apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_push_rect_events _ 3 1 4 4) ?_
  iintro %p2 %hb2; rcases p2 with ⟨_, back2⟩; dsimp only at hb2 ⊢; rw [hb2]; simp_binds
  apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_push_rect_events _ 5 5 2 2) ?_
  iintro %p3 %hb3; rcases p3 with ⟨_, back3⟩; dsimp only at hb3 ⊢; rw [hb3]; simp_binds
  apply wpPure_later_intro; wp_bind
  have hex : ((((([] ++ [(1, (3, 4))]) ++ [(1 + 4, (3, 0 - 4))]) ++ [(3, (1, 4))]) ++
      [(3 + 4, (1, 0 - 4))]) ++ [(5, (5, 2))]) ++ [(5 + 2, (5, 0 - 2))] = exampleEvents := rfl
  rw [hex]; refine wpPure_wand (wp_part1 exampleRects exampleEvents exampleRects_all_valid (List.Perm.refl _)) ?_
  iintro %ans %hans; (try dsimp only); rw [overlapArea_exampleRects] at hans; subst hans
  simp only [↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; trivial

end WPSpecs

/-! ## Section 4: Linking & Closed End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("ev_drain_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Sort.evDrainRevDecl) Sort.ev_drain_rev),
      ("ev_append_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Sort.evAppendRevDecl) Sort.ev_append_rev),
      ("sort_events_shift_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Sort.sortEventsShiftValDecl) Sort.sort_events_shift_val),
      ("sort_events_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Sort.sortEventsValDecl) Sort.sort_events_val),
      ("sort_events", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl Sort.sortEventsDecl) Sort.sort_events),
      ("col_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.colGetAtDecl) BTree.col_get_at),
      ("col_drain_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.colDrainRevDecl) BTree.col_drain_rev),
      ("btree_insert_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.btreeInsertStepDecl) BTree.btree_insert_step),
      ("btree_insert_refill", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.btreeInsertRefillDecl) BTree.btree_insert_refill),
      ("btree_remove_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.btreeRemoveStepDecl) BTree.btree_remove_step),
      ("btree_remove_refill", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.btreeRemoveRefillDecl) BTree.btree_remove_refill),
      ("btree_find_pos", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.btreeFindPosDecl) BTree.btree_find_pos),
      ("btree_entry_or_default", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl BTree.btreeEntryOrDefaultDecl) BTree.btree_entry_or_default),
      ("btree_remove", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl BTree.btreeRemoveDecl) BTree.btree_remove),
      ("btree_update_delta_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.btreeUpdateDeltaValDecl) BTree.btree_update_delta_val),
      ("part1_apply_event_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl BTree.part1ApplyEventValDecl) BTree.part1_apply_event_val),
      ("ev_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl evGetAtDecl) ev_get_at),
      ("part1_col_events_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1ColEventsValDecl) part1_col_events_val),
      ("part1_col_iter", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1ColIterDecl) part1_col_iter),
      ("part1", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1Decl) part1),
      ("push_rect_events", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRectEventsDecl) push_rect_events),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    fun _ => none

def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns, safeFuns := safeFuns, safeFnEnv := safeFnEnv
    adtEnv := fun {_ _ _} => VecLib.vecAdtEnv, adtEnv_wf := fun {_ _ _} => VecLib.vecAdtEnv_wf }

private theorem linkedProg_toSymbolicProg_eq : linkedProg.toSymbolicProg = symProg := rfl

private theorem fnEnv_ev_vec_new : linkedProg.fnEnv "ev_vec_new" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf eventTy "ev_vec_new").toSymbolicStub Sort.evVecNewFn) := by
  change some (VecLib.vecNewExternOf eventTy "ev_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [Sort.vecNewFnOf_eventTy_eq]
private theorem fnEnv_ev_vec_len : linkedProg.fnEnv "ev_vec_len" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub Sort.evVecLenFn) := by
  change some (VecLib.vecLenExternOf eventTy "ev_vec_len").fSem = _; dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [Sort.vecLenFnOf_eventTy_eq]
private theorem fnEnv_ev_vec_push : linkedProg.fnEnv "ev_vec_push" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub Sort.evVecPushFn) := by
  change some (VecLib.vecPushExternOf eventTy "ev_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [Sort.vecPushFnOf_eventTy_eq]
private theorem fnEnv_ev_vec_pop : linkedProg.fnEnv "ev_vec_pop" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf eventTy "ev_vec_pop").toSymbolicStub Sort.evVecPopFn) := by
  change some (VecLib.vecPopExternOf eventTy "ev_vec_pop").fSem = _; dsimp only [VecLib.vecPopExternOf, ExternFun.ofFnLean]; rw [Sort.vecPopFnOf_eventTy_eq]
private theorem fnEnv_ev_vec_index : linkedProg.fnEnv "ev_vec_index" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf eventTy "ev_vec_index").toSymbolicStub Sort.evVecIndexFn) := by
  change some (VecLib.vecIndexExternOf eventTy "ev_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [Sort.vecIndexFnOf_eventTy_eq]
private theorem fnEnv_ev_vec_index_mut : linkedProg.fnEnv "ev_vec_index_mut" =
    some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf eventTy "ev_vec_index_mut").toSymbolicStub Sort.evVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf eventTy "ev_vec_index_mut").fSem = _; dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]; rw [Sort.vecIndexMutFnOf_eventTy_eq]
private theorem fnEnv_ev_vec_free : linkedProg.fnEnv "ev_vec_free" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub Sort.evVecFreeFn) := by
  change some (VecLib.vecFreeExternOf eventTy "ev_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [Sort.vecFreeFnOf_eventTy_eq]
private theorem fnEnv_col_vec_new : linkedProg.fnEnv "col_vec_new" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf colEntryTy "col_vec_new").toSymbolicStub BTree.colVecNewFn) := by
  change some (VecLib.vecNewExternOf colEntryTy "col_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [BTree.vecNewFnOf_colEntryTy_eq]
private theorem fnEnv_col_vec_len : linkedProg.fnEnv "col_vec_len" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub BTree.colVecLenFn) := by
  change some (VecLib.vecLenExternOf colEntryTy "col_vec_len").fSem = _; dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [BTree.vecLenFnOf_colEntryTy_eq]
private theorem fnEnv_col_vec_push : linkedProg.fnEnv "col_vec_push" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub BTree.colVecPushFn) := by
  change some (VecLib.vecPushExternOf colEntryTy "col_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [BTree.vecPushFnOf_colEntryTy_eq]
private theorem fnEnv_col_vec_pop : linkedProg.fnEnv "col_vec_pop" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub BTree.colVecPopFn) := by
  change some (VecLib.vecPopExternOf colEntryTy "col_vec_pop").fSem = _; dsimp only [VecLib.vecPopExternOf, ExternFun.ofFnLean]; rw [BTree.vecPopFnOf_colEntryTy_eq]
private theorem fnEnv_col_vec_index : linkedProg.fnEnv "col_vec_index" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf colEntryTy "col_vec_index").toSymbolicStub BTree.colVecIndexFn) := by
  change some (VecLib.vecIndexExternOf colEntryTy "col_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [BTree.vecIndexFnOf_colEntryTy_eq]
private theorem fnEnv_col_vec_index_mut : linkedProg.fnEnv "col_vec_index_mut" =
    some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf colEntryTy "col_vec_index_mut").toSymbolicStub BTree.colVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf colEntryTy "col_vec_index_mut").fSem = _; dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]; rw [BTree.vecIndexMutFnOf_colEntryTy_eq]
private theorem fnEnv_col_vec_free : linkedProg.fnEnv "col_vec_free" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub BTree.colVecFreeFn) := by
  change some (VecLib.vecFreeExternOf colEntryTy "col_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [BTree.vecFreeFnOf_colEntryTy_eq]

private theorem lift_bc {prog₀ : LLBCSharp.Prog} {fnEnv₀ : LLBCSharp.FnEnv EmptyE}
    {fd : LLBCSharp.FunDecl} {fSem : LLBCSharp.FnSem EmptyE}
    (hbc : LLBCSharp.BorrowChecksSem prog₀ fnEnv₀ fd fSem)
    (h : ∀ fn ∈ fd.body.calledFuns, symProg.findFun? fn = prog₀.findFun? fn ∧ linkedProg.fnEnv fn = fnEnv₀ fn) :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv fd fSem := by
  rw [linkedProg_toSymbolicProg_eq]
  exact Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv (fun fn hfn => (h fn hfn).1) (fun fn hfn => (h fn hfn).2) hbc

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, Sort.sortSafeFuns, BTree.btreeSafeFuns,
    List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, lift_bc Sort.ev_drain_rev_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl Sort.evDrainRevDecl).body.calledFuns, f = "ev_vec_new" ∨ f = "ev_vec_pop" ∨ f = "ev_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, fnEnv_ev_vec_new⟩ | exact ⟨rfl, fnEnv_ev_vec_pop⟩ | exact ⟨rfl, fnEnv_ev_vec_push⟩
  · refine ⟨_, rfl, lift_bc Sort.ev_append_rev_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl Sort.evAppendRevDecl).body.calledFuns, f = "ev_vec_pop" ∨ f = "ev_vec_push" ∨ f = "ev_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, fnEnv_ev_vec_pop⟩ | exact ⟨rfl, fnEnv_ev_vec_push⟩ | exact ⟨rfl, fnEnv_ev_vec_free⟩
  · refine ⟨_, rfl, lift_bc Sort.sort_events_shift_val_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl Sort.sortEventsShiftValDecl).body.calledFuns, f = "ev_vec_index" ∨ f = "ev_vec_index_mut" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, fnEnv_ev_vec_index⟩ | exact ⟨rfl, fnEnv_ev_vec_index_mut⟩
  · refine ⟨_, rfl, lift_bc Sort.sort_events_val_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl Sort.sortEventsValDecl).body.calledFuns, f = "ev_vec_len" ∨ f = "sort_events_shift_val" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_ev_vec_len⟩
  · refine ⟨_, rfl, lift_bc Sort.sort_events_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl Sort.sortEventsDecl).body.calledFuns, f = "ev_drain_rev" ∨ f = "sort_events_val" ∨ f = "ev_vec_free" ∨ f = "ev_append_rev" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_ev_vec_free⟩
  · refine ⟨_, rfl, lift_bc BTree.col_get_at_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.colGetAtDecl).body.calledFuns, f = "col_vec_index" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_col_vec_index⟩
  · refine ⟨_, rfl, lift_bc BTree.col_drain_rev_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.colDrainRevDecl).body.calledFuns, f = "col_vec_new" ∨ f = "col_vec_pop" ∨ f = "col_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, fnEnv_col_vec_new⟩ | exact ⟨rfl, fnEnv_col_vec_pop⟩ | exact ⟨rfl, fnEnv_col_vec_push⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_insert_step_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeInsertStepDecl).body.calledFuns, f = "col_vec_push" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_col_vec_push⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_insert_refill_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeInsertRefillDecl).body.calledFuns, f = "col_vec_pop" ∨ f = "btree_insert_step" ∨ f = "col_vec_push" ∨ f = "col_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_pop⟩ | exact ⟨rfl, fnEnv_col_vec_push⟩ | exact ⟨rfl, fnEnv_col_vec_free⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_remove_step_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeRemoveStepDecl).body.calledFuns, f = "col_vec_push" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_col_vec_push⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_remove_refill_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeRemoveRefillDecl).body.calledFuns, f = "col_vec_pop" ∨ f = "btree_remove_step" ∨ f = "col_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_pop⟩ | exact ⟨rfl, fnEnv_col_vec_free⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_find_pos_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeFindPosDecl).body.calledFuns, f = "col_vec_len" ∨ f = "col_get_at" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_len⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_entry_or_default_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeEntryOrDefaultDecl).body.calledFuns,
        f = "btree_find_pos" ∨ f = "col_vec_len" ∨ f = "col_get_at" ∨ f = "col_drain_rev" ∨ f = "btree_insert_refill" ∨ f = "col_vec_index_mut" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_len⟩ | exact ⟨rfl, fnEnv_col_vec_index_mut⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_remove_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeRemoveDecl).body.calledFuns,
        f = "btree_find_pos" ∨ f = "col_vec_len" ∨ f = "col_get_at" ∨ f = "col_drain_rev" ∨ f = "btree_remove_refill" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_len⟩
  · refine ⟨_, rfl, lift_bc BTree.btree_update_delta_val_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.btreeUpdateDeltaValDecl).body.calledFuns, f = "btree_entry_or_default" ∨ f = "btree_remove" := by decide
    rcases hc fn hfn with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc BTree.part1_apply_event_val_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl BTree.part1ApplyEventValDecl).body.calledFuns, f = "btree_update_delta_val" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc ev_get_at_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl evGetAtDecl).body.calledFuns, f = "ev_vec_index" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_ev_vec_index⟩
  · refine ⟨_, rfl, lift_bc part1_col_events_val_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part1ColEventsValDecl).body.calledFuns,
        f = "ev_vec_len" ∨ f = "ev_get_at" ∨ f = "part1_apply_event_val" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_ev_vec_len⟩
  · refine ⟨_, rfl, lift_bc part1_col_iter_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part1ColIterDecl).body.calledFuns, f = "col_vec_len" ∨ f = "col_get_at" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_len⟩
  · refine ⟨_, rfl, lift_bc part1_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part1Decl).body.calledFuns,
        f = "sort_events" ∨ f = "col_vec_new" ∨ f = "ev_vec_len" ∨ f = "ev_get_at" ∨
        f = "part1_col_events_val" ∨ f = "part1_col_iter" ∨ f = "col_vec_free" ∨ f = "ev_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_col_vec_new⟩ | exact ⟨rfl, fnEnv_ev_vec_len⟩ |
        exact ⟨rfl, fnEnv_col_vec_free⟩ | exact ⟨rfl, fnEnv_ev_vec_free⟩
  · refine ⟨_, rfl, lift_bc push_rect_events_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pushRectEventsDecl).body.calledFuns, f = "ev_vec_push" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_ev_vec_push⟩
  · refine ⟨_, rfl, lift_bc main_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns, f = "ev_vec_new" ∨ f = "push_rect_events" ∨ f = "part1" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_ev_vec_new⟩

private theorem vecExternFunsOf_wf (τ : LLBC.Ty) (n1 n2 n3 n4 n5 n6 n7 : String) :
    ∀ ef ∈ VecLib.vecExternFunsOf τ n1 n2 n3 n4 n5 n6 n7, ef.WellFormed := by
  intro ef hef; simp only [VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VecLib.vecNew_wellFormed τ n1
  · exact VecLib.vecLen_wellFormed τ n2
  · exact VecLib.vecPush_wellFormed τ n3
  · exact VecLib.vecPop_wellFormed τ n4
  · exact VecLib.vecIndex_wellFormed τ n5
  · exact VecLib.vecIndexMut_wellFormed τ n6
  · exact VecLib.vecFree_wellFormed τ n7

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2018 Day 03 Part 1:
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` never panics, never gets stuck
    or accesses out-of-bounds memory, allocates and frees both `Vec<Event>` and `Vec<Int × Int>`,
    verifies overlap area `4` on `exampleRects`, and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2018_day03_part1_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp (lp := linkedProg)
    (by decide) ?_ safe_borrowChecksSem ?_ (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl) (f_main := main) rfl rfl rfl HEq.rfl) wp_main
  · intro ef hef; simp only [linkedProg, externFuns, List.mem_append] at hef
    rcases hef with h1 | h2
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef h1
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef h2
  · intro _ ef hef; simp only [linkedProg, externFuns, List.mem_append] at hef
    rcases hef with h1 | h2
    · simp only [Sort.evExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound eventTy Sort.validVecElem_eventTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · simp only [BTree.colExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound colEntryTy BTree.validVecElem_colEntryTy VecLib.vecAdtEnv_hasVecAdtEnv rfl

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def aoc2018Day03Part1Decls : LLBC.Prog := safeFuns

def example_aoc2018_day03_part1 : IO Unit := do
  IO.println "=== aoc_2018_day03_part1 ==="
  let externStr := "\n".intercalate (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{aoc2018Day03Part1Decls.toStr}\n"
  IO.println s!"Worked example overlap area: {overlapArea exampleRects}"

end LeanDev.LLBC.Aoc2018Day03.Part1
