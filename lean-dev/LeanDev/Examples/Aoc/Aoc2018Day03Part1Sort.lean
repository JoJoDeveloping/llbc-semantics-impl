import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2018Day03Part1Spec
import LeanDev.ITree.Iris.Tactics

/-!
# Advent of Code 2018 Day 03 Part 1 — `Vec<Event>` Container & Insertion Sort (`sort_events`)

Modular companion module providing:
1. The `Vec<Event>` (`"ev_vec_*"`) container instantiation and `@[simp]` pure `ITree` unfolding bridges.
2. Safe borrow-checked `LLBC` declarations & `#compile_llbc` compilation for `ev_drain_rev`,
   `ev_append_rev`, `sort_events_val`, and `sort_events`.
3. Universal `wpPure` correctness & panic-freedom specifications (`wp_ev_drain_rev`,
   `wp_ev_append_rev`, `wp_sort_events_val`, `wp_sort_events`).
-/

namespace LeanDev.LLBC.Aoc2018Day03.Part1.Sort

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBC.Aoc2018Day03 LeanDev.LLBCSharp.IrisWP LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `Vec<Event>` Container Setup -/

section ContainerSetup

abbrev eventTy : LLBC.Ty := .pair .int (.pair .int .int)
abbrev vecEventTy : LLBC.Ty := .adt (VecLib.vecSpec eventTy)

theorem eraseTy_eventTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy eventTy) = Event := rfl
theorem eraseTy_vecEventTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecEventTy) = List Event := rfl
theorem validVecElem_eventTy : VecLib.ValidVecElem eventTy = Bool.true := rfl

def evExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf eventTy
    "ev_vec_new" "ev_vec_len" "ev_vec_push" "ev_vec_pop" "ev_vec_index" "ev_vec_index_mut" "ev_vec_free"

@[simp] theorem elemToModel_eventTy (x : Event) : VecLib.elemToModel eventTy x = x := rfl
@[simp] theorem modelToElem_eventTy (x : Event) : VecLib.modelToElem eventTy x = x := rfl

def evVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Event) := fun _ => .ret []
def evVecLenFn : List Event → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def evVecPushFn : List Event × Event → ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Event))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def evVecPopFn : List Event → ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Event) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Event))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret []) else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def evVecIndexFn : List Event × Int → ITree (BaseE ⊕ₑ EmptyE) Event :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def evVecIndexMutFn : List Event × Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Event × (Event → ITree (BaseE ⊕ₑ EmptyE) (List Event))) ⊕ (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Event))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1))) (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def evVecFreeFn : List Event → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

theorem evVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind evVecNewFn := fun _ => LLBCSharp.noUnwindWith_ret trivial
theorem evVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind evVecLenFn := fun _ => LLBCSharp.noUnwindWith_ret trivial
theorem evVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind evVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
theorem evVecPopFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind evVecPopFn := by
  intro xs; dsimp only [evVecPopFn]; split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨⟨trivial, ⟨trivial, trivial⟩⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
theorem evVecIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind evVecIndexMutFn := by
  intro ⟨xs, idx⟩; dsimp only [evVecIndexMutFn]; by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]; exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]; cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨⟨trivial, ⟨trivial, trivial⟩⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
theorem evVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind evVecFreeFn := fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp] theorem vecNewFnOf_eventTy (u : Unit) : VecLib.vecNewFnOf eventTy "ev_vec_new" u = .ret ([] : List Event) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_eventTy_eq : VecLib.vecNewFnOf eventTy "ev_vec_new" = evVecNewFn := funext vecNewFnOf_eventTy

@[simp] theorem vecLenFnOf_eventTy (xs : List Event) : VecLib.vecLenFnOf eventTy "ev_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_eventTy]; exact cast_eq _ _
theorem vecLenFnOf_eventTy_eq : VecLib.vecLenFnOf eventTy "ev_vec_len" = evVecLenFn := funext vecLenFnOf_eventTy

@[simp] theorem vecPushFnOf_eventTy (xs : List Event) (x : Event) :
    VecLib.vecPushFnOf eventTy "ev_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_eventTy]; exact cast_eq _ _
theorem vecPushFnOf_eventTy_eq : VecLib.vecPushFnOf eventTy "ev_vec_push" = evVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_eventTy xs x

@[simp] theorem vecPopFnOf_eventTy (xs : List Event) : VecLib.vecPopFnOf eventTy "ev_vec_pop" xs = evVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, evVecPopFn]; rw [dite_eq_left validVecElem_eventTy]; exact cast_eq _ _
theorem vecPopFnOf_eventTy_eq : VecLib.vecPopFnOf eventTy "ev_vec_pop" = evVecPopFn := funext vecPopFnOf_eventTy

@[simp] theorem vecIndexFnOf_eventTy (xs : List Event) (idx : Int) :
    VecLib.vecIndexFnOf eventTy "ev_vec_index" (xs, idx) = evVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, evVecIndexFn]; rw [dite_eq_left validVecElem_eventTy]; exact cast_eq _ _
theorem vecIndexFnOf_eventTy_eq : VecLib.vecIndexFnOf eventTy "ev_vec_index" = evVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_eventTy xs idx

@[simp] theorem vecIndexMutFnOf_eventTy (xs : List Event) (idx : Int) :
    VecLib.vecIndexMutFnOf eventTy "ev_vec_index_mut" (xs, idx) = evVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, evVecIndexMutFn]; rw [dite_eq_left validVecElem_eventTy]; exact cast_eq _ _
theorem vecIndexMutFnOf_eventTy_eq : VecLib.vecIndexMutFnOf eventTy "ev_vec_index_mut" = evVecIndexMutFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_eventTy xs idx

@[simp] theorem vecFreeFnOf_eventTy (xs : List Event) : VecLib.vecFreeFnOf eventTy "ev_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_eventTy_eq : VecLib.vecFreeFnOf eventTy "ev_vec_free" = evVecFreeFn := funext vecFreeFnOf_eventTy

theorem evVecIndexFn_ok {xs : List Event} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    evVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [evVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem evVecIndexMutFn_ok {xs : List Event} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    evVecIndexMutFn (xs, idx) = .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [evVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

end ContainerSetup

/-! ## Section 2: Safe Borrow-Checked `LLBC` Declarations & Compilation -/

section Declarations

private def EV_REF_TR : TypedVar := Var.of "events" (.refMut 0 vecEventTy)
private def EV_OWN_TR : TypedVar := Var.of "buf" vecEventTy
private def EV_TMP_TR : TypedVar := Var.of "buf_tmp" vecEventTy
private def M_EV_TR : TypedVar := Var.of "m_ev" (.refMut 0 vecEventTy)
private def M_BUF_TR : TypedVar := Var.of "m_buf" (.refMut 0 vecEventTy)
private def EV_POP_TR : TypedVar := Var.of "pop_res" (.sum .unit eventTy)
private def EV_ELEM_TR : TypedVar := Var.of "elem" eventTy
private def U_TR : TypedVar := Var.of "u_tmp" .unit
private def RET_EV_VEC : TypedVar := Var.of "ret" vecEventTy
private def RET_UNIT : TypedVar := Var.of "ret" .unit

def evDrainRevDecl : LLBC.FunDecl := {
  name := "ev_drain_rev", regions := [0], params := [EV_REF_TR.decl], retVar := RET_EV_VEC, retTy := vecEventTy
  locals := [EV_OWN_TR.decl, EV_TMP_TR.decl, M_EV_TR.decl, M_BUF_TR.decl, EV_POP_TR.decl, EV_ELEM_TR.decl, U_TR.decl]
  body := seq [call EV_OWN_TR "ev_vec_new" [],
    looping (seq [M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), call EV_POP_TR "ev_vec_pop" [M_EV_TR.moved],
      matchon EV_POP_TR.toPlace (seq [U_TR.assign_to ((EV_POP_TR.field Left).moved), break_n 0])
        (seq [EV_ELEM_TR.assign_to ((EV_POP_TR.field Right).copied), M_BUF_TR.assign_to (EV_OWN_TR.borrowed Mut),
          call U_TR "ev_vec_push" [M_BUF_TR.moved, EV_ELEM_TR.copied], EV_TMP_TR.assign_to EV_OWN_TR.moved,
          EV_OWN_TR.assign_to EV_TMP_TR.moved, M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), continue_n 0])]),
    RET_EV_VEC.assign_to EV_OWN_TR.moved, ret] }

def evAppendRevDecl : LLBC.FunDecl := {
  name := "ev_append_rev", regions := [0], params := [EV_REF_TR.decl, EV_OWN_TR.decl], retVar := RET_UNIT, retTy := .unit
  locals := [EV_TMP_TR.decl, M_EV_TR.decl, M_BUF_TR.decl, EV_POP_TR.decl, EV_ELEM_TR.decl, U_TR.decl]
  body := seq [looping (seq [M_BUF_TR.assign_to (EV_OWN_TR.borrowed Mut), call EV_POP_TR "ev_vec_pop" [M_BUF_TR.moved],
      matchon EV_POP_TR.toPlace (seq [U_TR.assign_to ((EV_POP_TR.field Left).moved), break_n 0])
        (seq [EV_ELEM_TR.assign_to ((EV_POP_TR.field Right).copied), EV_TMP_TR.assign_to EV_OWN_TR.moved,
          EV_OWN_TR.assign_to EV_TMP_TR.moved, M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut),
          call U_TR "ev_vec_push" [M_EV_TR.moved, EV_ELEM_TR.copied], M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), continue_n 0])]),
    call U_TR "ev_vec_free" [EV_OWN_TR.moved], RET_UNIT.assign_to u, ret] }

private def EV_OWN_SE : TypedVar := Var.of "events" vecEventTy
private def N_SE : TypedVar := Var.of "n" .int
private def I_SE : TypedVar := Var.of "i" .int
private def J_SE : TypedVar := Var.of "j" .int
private def C_SE : TypedVar := Var.of "c" .bool
private def ZZ_EREF : TypedVar := Var.of "zz_eref" (.ref 0 eventTy)
private def ZZ_JM1 : TypedVar := Var.of "zz_jm1" .int
private def ZZ_R_EV : TypedVar := Var.of "zz_r_ev" (.ref 0 vecEventTy)
private def ZZ_EV_J : TypedVar := Var.of "zz_ev_j" eventTy
private def ZZ_EV_JM1 : TypedVar := Var.of "zz_ev_jm1" eventTy
private def ZZ_EV_TMP : TypedVar := Var.of "zz_ev_tmp" vecEventTy
private def ZZ_M_EV : TypedVar := Var.of "zz_m_ev" (.refMut 0 vecEventTy)
private def ZZ_MREF : TypedVar := Var.of "zz_mref" (.refMut 0 eventTy)

def sortEventsShiftValDecl : LLBC.FunDecl := {
  name := "sort_events_shift_val", regions := [], params := [EV_OWN_SE.decl, J_SE.decl], retVar := RET_EV_VEC, retTy := vecEventTy
  locals := [C_SE.decl, ZZ_EREF.decl, ZZ_JM1.decl, ZZ_R_EV.decl,
             ZZ_EV_J.decl, ZZ_EV_JM1.decl, ZZ_EV_TMP.decl, ZZ_M_EV.decl, ZZ_MREF.decl]
  body := seq [ZZ_JM1.assign_to (i 0),
    looping (seq [C_SE.assign_to (J_SE.copied.le (i 0)),
      ifthen C_SE.copied (break_n 0)
        (seq [ZZ_JM1.assign_to (J_SE.copied.sub (i 1)),
          ZZ_R_EV.assign_to (EV_OWN_SE.borrowed Shr),
          call ZZ_EREF "ev_vec_index" [ZZ_R_EV.moved, J_SE.copied], ZZ_EV_J.assign_to ZZ_EREF.deref.copied,
          ZZ_EV_TMP.assign_to EV_OWN_SE.moved, EV_OWN_SE.assign_to ZZ_EV_TMP.moved,
          ZZ_R_EV.assign_to (EV_OWN_SE.borrowed Shr),
          call ZZ_EREF "ev_vec_index" [ZZ_R_EV.moved, ZZ_JM1.copied], ZZ_EV_JM1.assign_to ZZ_EREF.deref.copied,
          ZZ_EV_TMP.assign_to EV_OWN_SE.moved, EV_OWN_SE.assign_to ZZ_EV_TMP.moved,
          C_SE.assign_to (((ZZ_EV_JM1.field Fst).copied).le ((ZZ_EV_J.field Fst).copied)),
          ifthen C_SE.copied (break_n 0)
            (seq [ZZ_M_EV.assign_to (EV_OWN_SE.borrowed Mut),
              call ZZ_MREF "ev_vec_index_mut" [ZZ_M_EV.moved, ZZ_JM1.copied], ZZ_MREF.deref.assign_to ZZ_EV_J.copied,
              ZZ_M_EV.assign_to (EV_OWN_SE.borrowed Mut),
              call ZZ_MREF "ev_vec_index_mut" [ZZ_M_EV.moved, J_SE.copied], ZZ_MREF.deref.assign_to ZZ_EV_JM1.copied,
              ZZ_EV_TMP.assign_to EV_OWN_SE.moved, EV_OWN_SE.assign_to ZZ_EV_TMP.moved,
              J_SE.assign_to ZZ_JM1.copied, continue_n 0])])]),
    RET_EV_VEC.assign_to EV_OWN_SE.moved, ret] }

def sortEventsValDecl : LLBC.FunDecl := {
  name := "sort_events_val", regions := [], params := [EV_OWN_SE.decl], retVar := RET_EV_VEC, retTy := vecEventTy
  locals := [N_SE.decl, I_SE.decl, C_SE.decl, ZZ_R_EV.decl, ZZ_EV_TMP.decl]
  body := seq [ZZ_R_EV.assign_to (EV_OWN_SE.borrowed Shr), call N_SE "ev_vec_len" [ZZ_R_EV.moved],
    ZZ_EV_TMP.assign_to EV_OWN_SE.moved, EV_OWN_SE.assign_to ZZ_EV_TMP.moved,
    I_SE.assign_to (i 0),
    looping (seq [C_SE.assign_to (N_SE.copied.le I_SE.copied),
      ifthen C_SE.copied (break_n 0)
        (seq [call EV_OWN_SE "sort_events_shift_val" [EV_OWN_SE.moved, I_SE.copied],
          I_SE.assign_to (I_SE.copied.add (i 1)), continue_n 0])]),
    RET_EV_VEC.assign_to EV_OWN_SE.moved, ret] }

/-- `sort_events<'0>(events: &'0 mut Vec<Event>) -> Unit`: sorts `events` in place by `ev.fst`. -/
def sortEventsDecl : LLBC.FunDecl := {
  name := "sort_events", regions := [0], params := [EV_REF_TR.decl]
  locals := [EV_OWN_TR.decl, EV_TMP_TR.decl, M_EV_TR.decl, M_BUF_TR.decl, U_TR.decl], retVar := RET_UNIT, retTy := .unit
  body := seq [M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), call EV_OWN_TR "ev_drain_rev" [M_EV_TR.moved],
    call EV_OWN_TR "sort_events_val" [EV_OWN_TR.moved], M_BUF_TR.assign_to (EV_OWN_TR.borrowed Mut),
    call EV_TMP_TR "ev_drain_rev" [M_BUF_TR.moved], call U_TR "ev_vec_free" [EV_OWN_TR.moved],
    M_EV_TR.assign_to (EV_REF_TR.deref.borrowed Mut), call U_TR "ev_append_rev" [M_EV_TR.moved, EV_TMP_TR.moved],
    RET_UNIT.assign_to u, ret] }

def sortSafeFuns : LLBC.Prog :=
  [evDrainRevDecl, evAppendRevDecl, sortEventsShiftValDecl, sortEventsValDecl, sortEventsDecl]

@[reducible] private def noExtUnw : LLBCSharp.FunName → Bool := fun _ => Bool.false
@[reducible] private def mayUnwindSub (nm : LLBCSharp.FunName) : Bool :=
  nm == "ev_vec_index" || nm == "ev_vec_index_mut" ||
  nm == "sort_events_shift_val" || nm == "sort_events_val" || nm == "sort_events"

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf eventTy "ev_vec_new").toSymbolicStub evVecNewFn),
     ("ev_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf eventTy "ev_vec_pop").toSymbolicStub evVecPopFn),
     ("ev_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub evVecPushFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl evDrainRevDecl, (VecLib.vecNewSigOf eventTy "ev_vec_new").toSymbolicStub,
    (VecLib.vecPopSigOf eventTy "ev_vec_pop").toSymbolicStub, (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl evDrainRevDecl)
attribute [irreducible] ev_drain_rev

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf eventTy "ev_vec_pop").toSymbolicStub evVecPopFn),
     ("ev_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub evVecPushFn),
     ("ev_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub evVecFreeFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl evAppendRevDecl, (VecLib.vecPopSigOf eventTy "ev_vec_pop").toSymbolicStub,
    (VecLib.vecPushSigOf eventTy "ev_vec_push").toSymbolicStub, (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl evAppendRevDecl)
attribute [irreducible] ev_append_rev

set_option synthInstance.maxSize 1024 in set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf eventTy "ev_vec_index").toSymbolicStub evVecIndexFn),
     ("ev_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf eventTy "ev_vec_index_mut").toSymbolicStub evVecIndexMutFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl sortEventsShiftValDecl,
    (VecLib.vecIndexSigOf eventTy "ev_vec_index").toSymbolicStub,
    (VecLib.vecIndexMutSigOf eventTy "ev_vec_index_mut").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl sortEventsShiftValDecl)
attribute [irreducible] sort_events_shift_val

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub evVecLenFn),
     ("sort_events_shift_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sortEventsShiftValDecl) sort_events_shift_val)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl sortEventsValDecl,
    (VecLib.vecLenSigOf eventTy "ev_vec_len").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl sortEventsShiftValDecl]
  (LLBCSharp.toSymbolicFunDecl sortEventsValDecl)
attribute [irreducible] sort_events_val

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("ev_drain_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl evDrainRevDecl) ev_drain_rev),
     ("ev_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub evVecFreeFn),
     ("sort_events_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sortEventsValDecl) sort_events_val),
     ("ev_append_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl evAppendRevDecl) ev_append_rev)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl sortEventsDecl, LLBCSharp.toSymbolicFunDecl evDrainRevDecl,
    (VecLib.vecFreeSigOf eventTy "ev_vec_free").toSymbolicStub, LLBCSharp.toSymbolicFunDecl sortEventsValDecl, LLBCSharp.toSymbolicFunDecl evAppendRevDecl]
  (LLBCSharp.toSymbolicFunDecl sortEventsDecl)
attribute [irreducible] sort_events

end Declarations

/-! ## Section 3: Universal `wpPure` Specifications for `sort_events` -/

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

theorem wp_ev_drain_rev (xs₀ : List Event) :
    ⊢@{IProp GF} wpPure ⊤ (ev_drain_rev xs₀) (fun (rev, back) => iprop(⌜rev = xs₀.reverse ∧ back () = .ret []⌝)) := by
  unfold ev_drain_rev; simp_ty; dsimp only [evVecNewFn, evVecPushFn]
  apply wpPure_later_intro; erw [ITree.bind_ret]; wp_bind
  refine wpPure_wand (Φ₁ := fun out => iprop(⌜out.1.1 = xs₀.reverse ∧ (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun a => iprop(⌜a.1.1 ++ a.1.2.1.reverse = xs₀.reverse ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hrev, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.2.1 = []
      · simp only [evVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil, List.reverse_nil, List.append_nil] at hrev
        exact ⟨hrev, fun z => by (try dsimp only); rw [hback z], rfl⟩
      · simp only [evVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro
        refine ⟨?_, fun z => by (try dsimp only); rw [hback z]⟩
        have hrev_cur : a.1.2.1.reverse = [a.1.2.1.getLast hnil] ++ a.1.2.1.dropLast.reverse := by
          simpa using congrArg List.reverse (List.dropLast_concat_getLast hnil).symm
        rw [List.append_assoc, ← hrev_cur]; exact hrev
    · ipureintro; exact ⟨List.nil_append xs₀.reverse, fun _ => rfl⟩
  · iintro %out ⟨%htmp, %hback, %hback1⟩; rcases out with ⟨⟨bClean, _⟩, back, back_1⟩; dsimp only at htmp hback hback1 ⊢
    rw [hback1]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; refine ⟨htmp, ?_⟩; rw [hback []]

theorem wp_ev_append_rev (acc₀ rev₀ : List Event) :
    ⊢@{IProp GF} wpPure ⊤ (ev_append_rev (acc₀, rev₀)) (fun (_, back) => iprop(⌜back () = .ret (acc₀ ++ rev₀.reverse)⌝)) := by
  unfold ev_append_rev; simp_ty; dsimp only [evVecPushFn, evVecFreeFn]; wp_bind
  refine wpPure_wand (Φ₁ := fun out =>
    iprop(⌜out.1.2.2.2.2.1 = acc₀ ++ rev₀.reverse ∧ (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.2.1 ++ a.1.1.reverse = acc₀ ++ rev₀.reverse ∧ a.1.2.2.2 = a.1.2.1 ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hrev, %hdup, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.1 = []
      · simp only [evVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil, List.reverse_nil, List.append_nil] at hrev
        exact ⟨by rw [hdup, hrev], fun z => by (try dsimp only); rw [hback z], rfl⟩
      · simp only [evVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro
        refine ⟨?_, rfl, fun z => by (try dsimp only); rw [hback z]⟩
        have hrev_cur : a.1.1.reverse = [a.1.1.getLast hnil] ++ a.1.1.dropLast.reverse := by
          simpa using congrArg List.reverse (List.dropLast_concat_getLast hnil).symm
        rw [List.append_assoc, ← hrev_cur]; exact hrev
    · ipureintro; exact ⟨rfl, rfl, fun _ => rfl⟩
  · iintro %out ⟨%htmp, %hback, %hback1⟩
    rw [hback1]; simp_binds; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; rw [htmp, hback _]

theorem wp_sort_events_shift_val {evs₀ evs : List Event} {i_cur : Int}
    (hout : SortOuterInvInt evs₀ evs i_cur) (hi : i_cur < (evs.length : Int)) :
    ⊢@{IProp GF} wpPure ⊤ (sort_events_shift_val (evs, i_cur))
      (fun evs' => iprop(⌜SortOuterInvInt evs₀ evs' (i_cur + 1)⌝)) := by
  unfold sort_events_shift_val; simp_ty; wp_bind
  refine wpPure_wand (Φ₁ := fun r => iprop(⌜match r with
    | .inl _ => False
    | .inr (.inl _) => False
    | .inr (.inr (.inl val)) => SortOuterInvInt evs₀ val.2.1 (i_cur + 1)
    | .inr (.inr (.inr (.inl _))) => False
    | .inr (.inr (.inr (.inr (.inl _)))) => False
    | .inr (.inr (.inr (.inr (.inr val)))) => SortOuterInvInt evs₀ val.2.1 (i_cur + 1)⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun a => iprop(⌜SortInnerInvInt evs₀ a.1 i_cur a.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a %hsinv
      by_cases hj : a.2.1 ≤ 0
      · erw [ite_eq_left hj]; erw [wpPure_ret]; imodintro; ipureintro
        dsimp only; exact sortInnerInvInt_exit_zero hsinv (by omega)
      · erw [ite_eq_right hj]
        have hj_pos : 0 < a.2.1 := by omega
        have hj0 : 0 ≤ a.2.1 := by omega
        have hjm1_0 : 0 ≤ a.2.1 - 1 := by omega
        have hj_lt : a.2.1.toNat < a.1.length := by have := hsinv.2.2.2.1; have := hsinv.2.2.2.2.1; omega
        have hjm1_lt : (a.2.1 - 1).toNat < a.1.length := by have := hsinv.2.2.2.1; have := hsinv.2.2.2.2.1; omega
        apply wpPure_later_intro
        erw [evVecIndexFn_ok hj0 hj_lt, LeanDev.ITree.catchUnwind_ret]; simp_binds
        apply wpPure_later_intro
        erw [evVecIndexFn_ok hjm1_0 hjm1_lt, LeanDev.ITree.catchUnwind_ret]; simp_binds
        by_cases hle : (a.1[(a.2.1 - 1).toNat]'hjm1_lt).1 ≤ (a.1[a.2.1.toNat]'hj_lt).1
        · erw [ite_eq_left hle]; erw [wpPure_ret]; imodintro; ipureintro
          dsimp only; exact sortInnerInvInt_exit_ge hsinv hj_pos hj_lt hjm1_lt (by omega)
        · erw [ite_eq_right hle]; apply wpPure_later_intro
          erw [evVecIndexMutFn_ok hjm1_0 hjm1_lt]; simp_binds; apply wpPure_later_intro
          have hj_lt_set : a.2.1.toNat < (a.1.set (a.2.1 - 1).toNat (a.1[a.2.1.toNat]'hj_lt)).length := by
            simp [hj_lt]
          erw [evVecIndexMutFn_ok hj0 hj_lt_set]; simp_binds; erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          exact sortInnerInvInt_step hsinv hj_pos hj_lt hjm1_lt rfl rfl (by omega)
    · ipureintro; exact sortInnerInvInt_init hout hi
  · iintro %r %hr; rcases r with u | (u | (val | (u | (u | val))))
    · exact False.elim hr
    · exact False.elim hr
    · dsimp only at hr ⊢; erw [wpPure_ret]; imodintro; ipureintro; exact hr
    · exact False.elim hr
    · exact False.elim hr
    · dsimp only at hr ⊢; erw [wpPure_ret]; imodintro; ipureintro; exact hr

theorem wp_sort_events_val (evs₀ : List Event) :
    ⊢@{IProp GF} wpPure ⊤ (sort_events_val evs₀)
      (fun evs' => iprop(⌜List.Perm evs₀ evs' ∧ evs'.Pairwise (fun a b => a.1 ≤ b.1)⌝)) := by
  unfold sort_events_val; simp_ty; apply wpPure_later_intro; dsimp only [evVecLenFn]; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun r => iprop(⌜match r with
    | .inl _ => False
    | .inr v => List.Perm evs₀ v.2.1 ∧ v.2.1.Pairwise (fun a b => a.1 ≤ b.1)⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun a => iprop(⌜SortOuterInvInt evs₀ a.1 a.2.1 ∧ a.2.2.1 = (evs₀.length : Int)⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hout, %hn⟩
      have hlen_eq : evs₀.length = a.1.length := hout.2.1.length_eq
      by_cases hge : a.2.2.1 ≤ a.2.1
      · erw [ite_eq_left hge]; erw [wpPure_ret]; imodintro; ipureintro
        dsimp only; exact sortOuterInvInt_exit hout (by omega)
      · erw [ite_eq_right hge]; apply wpPure_later_intro; wp_bind
        refine wpPure_catchUnwind_apply _ _ (wp_sort_events_shift_val hout (by omega)) _ ?_
        iintro %evs' %hout'; dsimp only; erw [wpPure_ret]; imodintro; inext; ipureintro
        exact ⟨hout', hn⟩
    · ipureintro; exact ⟨sortOuterInvInt_init_zero evs₀, rfl⟩
  · iintro %r %hr; rcases r with u | v
    · exact False.elim hr
    · dsimp only at hr ⊢; erw [wpPure_ret]; imodintro; ipureintro; exact hr

theorem wp_sort_events (evs₀ : List Event) :
    ⊢@{IProp GF} wpPure ⊤ (sort_events evs₀)
      (fun res => iprop(∃ (back : PUnit → ITree (BaseE ⊕ₑ EmptyE) (List Event)) (evs' : List Event),
        ⌜res = .inl ((), back) ∧ back () = .ret evs' ∧ List.Perm evs₀ evs' ∧ evs'.Pairwise (fun a b => a.1 ≤ b.1)⌝)) := by
  unfold sort_events; simp_ty; apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_ev_drain_rev evs₀) ?_
  iintro %p1 ⟨%hrev1, %hb1⟩; rcases p1 with ⟨rev1, back1⟩; dsimp only at hrev1 hb1 ⊢
  rw [hb1]; simp_binds; apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_sort_events_val rev1) _ ?_
  iintro %sorted ⟨%hperm_s, %hsort_s⟩; dsimp only; apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_ev_drain_rev sorted) ?_
  iintro %p2 ⟨%hrev2, %hb2⟩; rcases p2 with ⟨rev2, back2⟩; dsimp only at hrev2 hb2 ⊢
  rw [hb2]; simp_binds; apply wpPure_later_intro; (try dsimp only [evVecFreeFn]); simp_binds
  apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_ev_append_rev [] rev2) ?_
  iintro %p3 %hb3; rcases p3 with ⟨_, back3⟩; dsimp only at hb3 ⊢
  rw [hb3, hrev2, List.nil_append, List.reverse_reverse]; simp_binds; erw [wpPure_ret]
  imodintro; iexists (fun _ => pure sorted), sorted; ipureintro
  refine ⟨rfl, rfl, ?_, hsort_s⟩; rw [hrev1] at hperm_s; exact (List.reverse_perm evs₀).symm.trans hperm_s

end WPSpecs

end LeanDev.LLBC.Aoc2018Day03.Part1.Sort
