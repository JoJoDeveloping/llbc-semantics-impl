import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2018Day03Part1Spec
import LeanDev.ITree.Iris.Tactics

/-!
# Advent of Code 2018 Day 03 Part 1 — Sorted-`Vec` `BTreeMap` & Event-Apply Companion Module

Modular companion file for `LeanDev.Examples.Aoc.Aoc2018Day03Part1` containing:
1. **`Vec<Int × Int>` Container Setup (`col_vec_*`)**: types, erasure/validity lemmas,
   extern specifications, pure `ITree` models, deep-no-unwind proofs, and `VecLib` bridges.
2. **11 Safe Borrow-Checked `LLBC` Declarations & `#compile_llbc` Derivations**:
   `col_get_at`, `col_drain_rev`, `btree_insert_step`, `btree_insert_refill`,
   `btree_remove_step`, `btree_remove_refill`, `btree_find_pos`,
   `btree_entry_or_default`, `btree_remove`, `btree_update_delta_val`, and
   `part1_apply_event_val`, together with `btreeSafeFuns`.
3. **Universal `wpPure` Correctness & Panic-Freedom Specs**:
   `wp_col_get_at` through `wp_part1_apply_event_val`.
-/

namespace LeanDev.LLBC.Aoc2018Day03.Part1.BTree

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBC.Aoc2018Day03 LeanDev.LLBCSharp.IrisWP LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `Vec<Int × Int>` Container Setup (`col_vec_*`) -/

section ContainerSetup
abbrev colEntryTy : LLBC.Ty := .pair .int .int
abbrev vecColTy : LLBC.Ty := .adt (VecLib.vecSpec colEntryTy)

theorem eraseTy_colEntryTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy colEntryTy) = (Int × Int) := rfl
theorem eraseTy_vecColTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecColTy) = List (Int × Int) := rfl
theorem validVecElem_colEntryTy : VecLib.ValidVecElem colEntryTy = Bool.true := rfl

def colExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf colEntryTy "col_vec_new" "col_vec_len" "col_vec_push" "col_vec_pop" "col_vec_index" "col_vec_index_mut" "col_vec_free"

@[simp] theorem elemToModel_colEntryTy (x : Int × Int) : VecLib.elemToModel colEntryTy x = x := rfl
@[simp] theorem modelToElem_colEntryTy (x : Int × Int) : VecLib.modelToElem colEntryTy x = x := rfl

def colVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List (Int × Int)) := fun _ => .ret []
def colVecLenFn : List (Int × Int) → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def colVecPushFn : List (Int × Int) × (Int × Int) →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (Int × Int)))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def colVecPopFn : List (Int × Int) →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ (Int × Int)) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (Int × Int)))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret []) else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def colVecIndexFn : List (Int × Int) × Int → ITree (BaseE ⊕ₑ EmptyE) (Int × Int) :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def colVecIndexMutFn : List (Int × Int) × Int →
    ITree (BaseE ⊕ₑ EmptyE) (((Int × Int) × ((Int × Int) → ITree (BaseE ⊕ₑ EmptyE) (List (Int × Int)))) ⊕
       (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (Int × Int)))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1))) (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def colVecFreeFn : List (Int × Int) → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

theorem colVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind colVecNewFn := fun _ => LLBCSharp.noUnwindWith_ret trivial
theorem colVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind colVecLenFn := fun _ => LLBCSharp.noUnwindWith_ret trivial
theorem colVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind colVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
theorem colVecPopFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind colVecPopFn := by
  intro xs; dsimp only [colVecPopFn]; split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨⟨trivial, trivial⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
theorem colVecIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind colVecIndexMutFn := by
  intro ⟨xs, idx⟩; dsimp only [colVecIndexMutFn]; by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]; exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]; cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨⟨trivial, trivial⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
theorem colVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind colVecFreeFn := fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp] theorem vecNewFnOf_colEntryTy (u : Unit) : VecLib.vecNewFnOf colEntryTy "col_vec_new" u = .ret ([] : List (Int × Int)) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_colEntryTy_eq : VecLib.vecNewFnOf colEntryTy "col_vec_new" = colVecNewFn := funext vecNewFnOf_colEntryTy
@[simp] theorem vecLenFnOf_colEntryTy (xs : List (Int × Int)) : VecLib.vecLenFnOf colEntryTy "col_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_colEntryTy]; exact cast_eq _ _
theorem vecLenFnOf_colEntryTy_eq : VecLib.vecLenFnOf colEntryTy "col_vec_len" = colVecLenFn := funext vecLenFnOf_colEntryTy
@[simp] theorem vecPushFnOf_colEntryTy (xs : List (Int × Int)) (x : Int × Int) :
    VecLib.vecPushFnOf colEntryTy "col_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_colEntryTy]; exact cast_eq _ _
theorem vecPushFnOf_colEntryTy_eq : VecLib.vecPushFnOf colEntryTy "col_vec_push" = colVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_colEntryTy xs x
@[simp] theorem vecPopFnOf_colEntryTy (xs : List (Int × Int)) : VecLib.vecPopFnOf colEntryTy "col_vec_pop" xs = colVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, colVecPopFn]; rw [dite_eq_left validVecElem_colEntryTy]; exact cast_eq _ _
theorem vecPopFnOf_colEntryTy_eq : VecLib.vecPopFnOf colEntryTy "col_vec_pop" = colVecPopFn := funext vecPopFnOf_colEntryTy
@[simp] theorem vecIndexFnOf_colEntryTy (xs : List (Int × Int)) (idx : Int) :
    VecLib.vecIndexFnOf colEntryTy "col_vec_index" (xs, idx) = colVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, colVecIndexFn]; rw [dite_eq_left validVecElem_colEntryTy]; exact cast_eq _ _
theorem vecIndexFnOf_colEntryTy_eq : VecLib.vecIndexFnOf colEntryTy "col_vec_index" = colVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_colEntryTy xs idx
@[simp] theorem vecIndexMutFnOf_colEntryTy (xs : List (Int × Int)) (idx : Int) :
    VecLib.vecIndexMutFnOf colEntryTy "col_vec_index_mut" (xs, idx) = colVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, colVecIndexMutFn]; rw [dite_eq_left validVecElem_colEntryTy]; exact cast_eq _ _
theorem vecIndexMutFnOf_colEntryTy_eq : VecLib.vecIndexMutFnOf colEntryTy "col_vec_index_mut" = colVecIndexMutFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_colEntryTy xs idx
@[simp] theorem vecFreeFnOf_colEntryTy (xs : List (Int × Int)) : VecLib.vecFreeFnOf colEntryTy "col_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_colEntryTy_eq : VecLib.vecFreeFnOf colEntryTy "col_vec_free" = colVecFreeFn := funext vecFreeFnOf_colEntryTy

theorem colVecIndexFn_ok {xs : List (Int × Int)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    colVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [colVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem colVecIndexMutFn_ok {xs : List (Int × Int)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    colVecIndexMutFn (xs, idx) = .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [colVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
end ContainerSetup

/-! ## Section 2: Sorted-`Vec` `BTreeMap` & Event-Apply Declarations and `#compile_llbc` -/

section Declarations
private def IDX_G : TypedVar := Var.of "idx" .int
private def U_TR : TypedVar := Var.of "u_tmp" .unit
private def RET_UNIT : TypedVar := Var.of "ret" .unit

private def COL_SHR_G : TypedVar := Var.of "col" (.ref 0 vecColTy)
private def COL_REF_TR : TypedVar := Var.of "col" (.refMut 0 vecColTy)
private def COL_OWN_TR : TypedVar := Var.of "rev" vecColTy
private def COL_TMP_TR : TypedVar := Var.of "rev_tmp" vecColTy
private def R_COL_G : TypedVar := Var.of "r_col" (.ref 0 vecColTy)
private def M_COL_TR : TypedVar := Var.of "m_col" (.refMut 0 vecColTy)
private def M_CBUF_TR : TypedVar := Var.of "m_rev" (.refMut 0 vecColTy)
private def COL_POP_TR : TypedVar := Var.of "pop_res" (.sum .unit colEntryTy)
private def COL_ELEM_TR : TypedVar := Var.of "elem" colEntryTy
private def CREF_SHR_G : TypedVar := Var.of "cref_shr" (.ref 0 colEntryTy)
private def KEY_FP : TypedVar := Var.of "key" .int
private def POS_FP : TypedVar := Var.of "pos" .int
private def ZERO_ED : TypedVar := Var.of "zero_entry" colEntryTy
private def C_FP : TypedVar := Var.of "c" .bool
private def RET_COL_ENTRY : TypedVar := Var.of "ret" colEntryTy
private def RET_COL_VEC : TypedVar := Var.of "ret" vecColTy
private def RET_INT : TypedVar := Var.of "ret" .int

def colGetAtDecl : LLBC.FunDecl := {
  name := "col_get_at", regions := [0], params := [COL_SHR_G.decl, IDX_G.decl]
  locals := [R_COL_G.decl, CREF_SHR_G.decl], retVar := RET_COL_ENTRY, retTy := colEntryTy
  body := seq [R_COL_G.assign_to (COL_SHR_G.deref.borrowed Shr), call CREF_SHR_G "col_vec_index" [R_COL_G.moved, IDX_G.copied],
    RET_COL_ENTRY.assign_to CREF_SHR_G.deref.copied, ret] }

def colDrainRevDecl : LLBC.FunDecl := {
  name := "col_drain_rev", regions := [0], params := [COL_REF_TR.decl], retVar := RET_COL_VEC, retTy := vecColTy
  locals := [COL_OWN_TR.decl, COL_TMP_TR.decl, M_COL_TR.decl, M_CBUF_TR.decl, COL_POP_TR.decl, COL_ELEM_TR.decl, U_TR.decl]
  body := seq [call COL_OWN_TR "col_vec_new" [],
    looping (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call COL_POP_TR "col_vec_pop" [M_COL_TR.moved],
      matchon COL_POP_TR.toPlace (seq [U_TR.assign_to ((COL_POP_TR.field Left).moved), break_n 0])
        (seq [COL_ELEM_TR.assign_to ((COL_POP_TR.field Right).copied), M_CBUF_TR.assign_to (COL_OWN_TR.borrowed Mut),
          call U_TR "col_vec_push" [M_CBUF_TR.moved, COL_ELEM_TR.copied], COL_TMP_TR.assign_to COL_OWN_TR.moved,
          COL_OWN_TR.assign_to COL_TMP_TR.moved, M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), continue_n 0])]),
    RET_COL_VEC.assign_to COL_OWN_TR.moved, ret] }

def btreeInsertStepDecl : LLBC.FunDecl := {
  name := "btree_insert_step", regions := [0], retVar := RET_INT, retTy := .int
  params := [COL_REF_TR.decl, COL_ELEM_TR.decl, ZERO_ED.decl, IDX_G.decl, POS_FP.decl], locals := [M_COL_TR.decl, C_FP.decl, U_TR.decl]
  body := seq [C_FP.assign_to (IDX_G.copied.eq POS_FP.copied),
    ifthen C_FP.copied (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call U_TR "col_vec_push" [M_COL_TR.moved, ZERO_ED.copied]]) skip,
    M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call U_TR "col_vec_push" [M_COL_TR.moved, COL_ELEM_TR.copied],
    RET_INT.assign_to (IDX_G.copied.add (i 1)), ret] }

def btreeInsertRefillDecl : LLBC.FunDecl := {
  name := "btree_insert_refill", regions := [0], params := [COL_REF_TR.decl, COL_OWN_TR.decl, KEY_FP.decl, POS_FP.decl]
  locals := [COL_TMP_TR.decl, M_COL_TR.decl, M_CBUF_TR.decl, COL_POP_TR.decl, COL_ELEM_TR.decl, ZERO_ED.decl, IDX_G.decl, C_FP.decl, U_TR.decl]
  retVar := RET_UNIT, retTy := .unit
  body := seq [ZERO_ED.assign_to (p KEY_FP.copied (i 0)), IDX_G.assign_to (i 0),
    looping (seq [M_CBUF_TR.assign_to (COL_OWN_TR.borrowed Mut), call COL_POP_TR "col_vec_pop" [M_CBUF_TR.moved],
      matchon COL_POP_TR.toPlace (seq [U_TR.assign_to ((COL_POP_TR.field Left).moved), break_n 0])
        (seq [COL_ELEM_TR.assign_to ((COL_POP_TR.field Right).copied), COL_TMP_TR.assign_to COL_OWN_TR.moved,
          COL_OWN_TR.assign_to COL_TMP_TR.moved, M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut),
          call IDX_G "btree_insert_step" [M_COL_TR.moved, COL_ELEM_TR.copied, ZERO_ED.copied, IDX_G.copied, POS_FP.copied],
          M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), continue_n 0])]),
    C_FP.assign_to (IDX_G.copied.eq POS_FP.copied),
    ifthen C_FP.copied (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call U_TR "col_vec_push" [M_COL_TR.moved, ZERO_ED.copied]]) skip,
    call U_TR "col_vec_free" [COL_OWN_TR.moved], RET_UNIT.assign_to u, ret] }

def btreeRemoveStepDecl : LLBC.FunDecl := {
  name := "btree_remove_step", regions := [0], params := [COL_REF_TR.decl, COL_ELEM_TR.decl, IDX_G.decl, POS_FP.decl]
  locals := [M_COL_TR.decl, C_FP.decl, U_TR.decl], retVar := RET_INT, retTy := .int
  body := seq [C_FP.assign_to (IDX_G.copied.eq POS_FP.copied),
    ifthen C_FP.copied skip (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call U_TR "col_vec_push" [M_COL_TR.moved, COL_ELEM_TR.copied]]),
    RET_INT.assign_to (IDX_G.copied.add (i 1)), ret] }

def btreeRemoveRefillDecl : LLBC.FunDecl := {
  name := "btree_remove_refill", regions := [0], params := [COL_REF_TR.decl, COL_OWN_TR.decl, POS_FP.decl]
  locals := [COL_TMP_TR.decl, M_COL_TR.decl, M_CBUF_TR.decl, COL_POP_TR.decl, COL_ELEM_TR.decl, IDX_G.decl, U_TR.decl]
  retVar := RET_UNIT, retTy := .unit
  body := seq [IDX_G.assign_to (i 0),
    looping (seq [M_CBUF_TR.assign_to (COL_OWN_TR.borrowed Mut), call COL_POP_TR "col_vec_pop" [M_CBUF_TR.moved],
      matchon COL_POP_TR.toPlace (seq [U_TR.assign_to ((COL_POP_TR.field Left).moved), break_n 0])
        (seq [COL_ELEM_TR.assign_to ((COL_POP_TR.field Right).copied), COL_TMP_TR.assign_to COL_OWN_TR.moved,
          COL_OWN_TR.assign_to COL_TMP_TR.moved, M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut),
          call IDX_G "btree_remove_step" [M_COL_TR.moved, COL_ELEM_TR.copied, IDX_G.copied, POS_FP.copied],
          M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), continue_n 0])]),
    call U_TR "col_vec_free" [COL_OWN_TR.moved], RET_UNIT.assign_to u, ret] }

private def N_FP : TypedVar := Var.of "n" .int
private def ENTRY_FP : TypedVar := Var.of "entry" colEntryTy
private def ENTRY_REF_ED : TypedVar := Var.of "entry_ref" (.refMut 0 colEntryTy)
private def RET_MUT_INT : TypedVar := Var.of "ret" (.refMut 0 .int)

/-- Lower-bound position scan on `col : &'0 Vec<Int × Int>`, matching `BTreeFindPosInvInt`. -/
def btreeFindPosDecl : LLBC.FunDecl := {
  name := "btree_find_pos", regions := [0], params := [COL_SHR_G.decl, KEY_FP.decl]
  locals := [R_COL_G.decl, N_FP.decl, POS_FP.decl, ENTRY_FP.decl, C_FP.decl], retVar := RET_INT, retTy := .int
  body := seq [R_COL_G.assign_to (COL_SHR_G.deref.borrowed Shr), call N_FP "col_vec_len" [R_COL_G.moved], POS_FP.assign_to (i 0),
    looping (seq [C_FP.assign_to (N_FP.copied.le POS_FP.copied),
      ifthen C_FP.copied (break_n 0)
        (seq [R_COL_G.assign_to (COL_SHR_G.deref.borrowed Shr), call ENTRY_FP "col_get_at" [R_COL_G.moved, POS_FP.copied],
          C_FP.assign_to (KEY_FP.copied.le ((ENTRY_FP.field Fst).copied)),
          ifthen C_FP.copied (break_n 0) (seq [POS_FP.assign_to (POS_FP.copied.add (i 1)), continue_n 0])])]),
    RET_INT.assign_to POS_FP.copied, ret] }

/-- `btree_entry_or_default<'0>(col: &'0 mut Vec<Int × Int>, key: Int) -> &'0 mut Int` -/
def btreeEntryOrDefaultDecl : LLBC.FunDecl := {
  name := "btree_entry_or_default", regions := [0], params := [COL_REF_TR.decl, KEY_FP.decl]
  locals := [R_COL_G.decl, M_COL_TR.decl, COL_OWN_TR.decl, N_FP.decl, POS_FP.decl, ENTRY_FP.decl, C_FP.decl, ENTRY_REF_ED.decl, U_TR.decl]
  retVar := RET_MUT_INT, retTy := .refMut 0 .int
  body := seq [R_COL_G.assign_to (COL_REF_TR.deref.borrowed Shr), call POS_FP "btree_find_pos" [R_COL_G.moved, KEY_FP.copied],
    R_COL_G.assign_to (COL_REF_TR.deref.borrowed Shr), call N_FP "col_vec_len" [R_COL_G.moved],
    C_FP.assign_to (N_FP.copied.le POS_FP.copied),
    ifthen C_FP.copied
      (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call COL_OWN_TR "col_drain_rev" [M_COL_TR.moved],
        M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut),
        call U_TR "btree_insert_refill" [M_COL_TR.moved, COL_OWN_TR.moved, KEY_FP.copied, POS_FP.copied],
        M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call ENTRY_REF_ED "col_vec_index_mut" [M_COL_TR.moved, POS_FP.copied],
        RET_MUT_INT.assign_to ((ENTRY_REF_ED.deref.field Snd).borrowed Mut), ret])
      (seq [R_COL_G.assign_to (COL_REF_TR.deref.borrowed Shr), call ENTRY_FP "col_get_at" [R_COL_G.moved, POS_FP.copied],
        C_FP.assign_to (((ENTRY_FP.field Fst).copied).eq KEY_FP.copied),
        ifthen C_FP.copied
          (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call ENTRY_REF_ED "col_vec_index_mut" [M_COL_TR.moved, POS_FP.copied],
            RET_MUT_INT.assign_to ((ENTRY_REF_ED.deref.field Snd).borrowed Mut), ret])
          (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call COL_OWN_TR "col_drain_rev" [M_COL_TR.moved],
            M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut),
            call U_TR "btree_insert_refill" [M_COL_TR.moved, COL_OWN_TR.moved, KEY_FP.copied, POS_FP.copied],
            M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call ENTRY_REF_ED "col_vec_index_mut" [M_COL_TR.moved, POS_FP.copied],
            RET_MUT_INT.assign_to ((ENTRY_REF_ED.deref.field Snd).borrowed Mut), ret])])] }

/-- `btree_remove<'0>(col: &'0 mut Vec<Int × Int>, key: Int) -> Unit` -/
def btreeRemoveDecl : LLBC.FunDecl := {
  name := "btree_remove", regions := [0], params := [COL_REF_TR.decl, KEY_FP.decl]
  locals := [R_COL_G.decl, M_COL_TR.decl, COL_OWN_TR.decl, N_FP.decl, POS_FP.decl, ENTRY_FP.decl, C_FP.decl, U_TR.decl]
  retVar := RET_UNIT, retTy := .unit
  body := seq [R_COL_G.assign_to (COL_REF_TR.deref.borrowed Shr), call POS_FP "btree_find_pos" [R_COL_G.moved, KEY_FP.copied],
    R_COL_G.assign_to (COL_REF_TR.deref.borrowed Shr), call N_FP "col_vec_len" [R_COL_G.moved],
    C_FP.assign_to (N_FP.copied.le POS_FP.copied),
    ifthen C_FP.copied
      (seq [RET_UNIT.assign_to u, ret])
      (seq [R_COL_G.assign_to (COL_REF_TR.deref.borrowed Shr), call ENTRY_FP "col_get_at" [R_COL_G.moved, POS_FP.copied],
        C_FP.assign_to (((ENTRY_FP.field Fst).copied).eq KEY_FP.copied),
        ifthen C_FP.copied
          (seq [M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut), call COL_OWN_TR "col_drain_rev" [M_COL_TR.moved],
            M_COL_TR.assign_to (COL_REF_TR.deref.borrowed Mut),
            call U_TR "btree_remove_refill" [M_COL_TR.moved, COL_OWN_TR.moved, POS_FP.copied],
            RET_UNIT.assign_to u, ret])
          (seq [RET_UNIT.assign_to u, ret])])] }

private def DELTA_UD : TypedVar := Var.of "delta" .int
private def REM_ZERO_UD : TypedVar := Var.of "remove_if_zero" .bool
private def VAL_REF_UD : TypedVar := Var.of "val_ref" (.refMut 0 .int)
private def NV_UD : TypedVar := Var.of "nv" .int

def btreeUpdateDeltaValDecl : LLBC.FunDecl := {
  name := "btree_update_delta_val", regions := [], retVar := RET_COL_VEC, retTy := vecColTy
  params := [COL_OWN_TR.decl, KEY_FP.decl, DELTA_UD.decl, REM_ZERO_UD.decl]
  locals := [COL_TMP_TR.decl, M_COL_TR.decl, VAL_REF_UD.decl, NV_UD.decl, C_FP.decl, U_TR.decl]
  body := seq [M_COL_TR.assign_to (COL_OWN_TR.borrowed Mut), call VAL_REF_UD "btree_entry_or_default" [M_COL_TR.moved, KEY_FP.copied],
    NV_UD.assign_to (VAL_REF_UD.deref.copied.add DELTA_UD.copied), VAL_REF_UD.deref.assign_to NV_UD.copied,
    COL_TMP_TR.assign_to COL_OWN_TR.moved, COL_OWN_TR.assign_to COL_TMP_TR.moved,
    ifthen REM_ZERO_UD.copied
      (seq [C_FP.assign_to (NV_UD.copied.eq (i 0)),
        ifthen C_FP.copied
          (seq [M_COL_TR.assign_to (COL_OWN_TR.borrowed Mut), call U_TR "btree_remove" [M_COL_TR.moved, KEY_FP.copied],
            RET_COL_VEC.assign_to COL_OWN_TR.moved, ret])
          (seq [RET_COL_VEC.assign_to COL_OWN_TR.moved, ret])])
      (seq [RET_COL_VEC.assign_to COL_OWN_TR.moved, ret])] }

private def COL_P1 : TypedVar := Var.of "col" vecColTy
private def Y_P1 : TypedVar := Var.of "y" .int
private def H_P1 : TypedVar := Var.of "h" .int
private def Y2_P1 : TypedVar := Var.of "y2" .int
private def C_P1 : TypedVar := Var.of "c" .bool

def part1ApplyEventValDecl : LLBC.FunDecl := {
  name := "part1_apply_event_val", regions := [], params := [COL_P1.decl, Y_P1.decl, H_P1.decl]
  locals := [Y2_P1.decl, C_P1.decl], retVar := RET_COL_VEC, retTy := vecColTy
  body := seq [C_P1.assign_to (H_P1.copied.le (i 0)),
    ifthen C_P1.copied
      (seq [call COL_P1 "btree_update_delta_val" [COL_P1.moved, Y_P1.copied, i (-1), b Bool.true],
        Y2_P1.assign_to (Y_P1.copied.sub H_P1.copied),
        call RET_COL_VEC "btree_update_delta_val" [COL_P1.moved, Y2_P1.copied, i 1, b Bool.false], ret])
      (seq [call COL_P1 "btree_update_delta_val" [COL_P1.moved, Y_P1.copied, i 1, b Bool.false],
        Y2_P1.assign_to (Y_P1.copied.add H_P1.copied),
        call RET_COL_VEC "btree_update_delta_val" [COL_P1.moved, Y2_P1.copied, i (-1), b Bool.true], ret])] }

def btreeSafeFuns : LLBC.Prog :=
  [colGetAtDecl, colDrainRevDecl, btreeInsertStepDecl, btreeInsertRefillDecl,
   btreeRemoveStepDecl, btreeRemoveRefillDecl, btreeFindPosDecl,
   btreeEntryOrDefaultDecl, btreeRemoveDecl, btreeUpdateDeltaValDecl,
   part1ApplyEventValDecl]

@[reducible] private def noExtUnw : LLBCSharp.FunName → Bool := fun _ => Bool.false
@[reducible] private def mayUnwindSub (nm : LLBCSharp.FunName) : Bool :=
  nm == "col_vec_index" || nm == "col_vec_index_mut" ||
  nm == "col_get_at" || nm == "btree_find_pos" ||
  nm == "btree_entry_or_default" || nm == "btree_remove" || nm == "btree_update_delta_val" ||
  nm == "part1_apply_event_val"

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv [("col_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf colEntryTy "col_vec_index").toSymbolicStub colVecIndexFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl colGetAtDecl, (VecLib.vecIndexSigOf colEntryTy "col_vec_index").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl colGetAtDecl)
attribute [irreducible] col_get_at

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [("col_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf colEntryTy "col_vec_new").toSymbolicStub colVecNewFn),
     ("col_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub colVecPopFn),
     ("col_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub colVecPushFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl colDrainRevDecl, (VecLib.vecNewSigOf colEntryTy "col_vec_new").toSymbolicStub,
    (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub, (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl colDrainRevDecl)
attribute [irreducible] col_drain_rev

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv [("col_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub colVecPushFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeInsertStepDecl, (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl btreeInsertStepDecl)
attribute [irreducible] btree_insert_step

set_option synthInstance.maxSize 1024 in set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [("col_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub colVecPopFn),
     ("col_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub colVecPushFn),
     ("col_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub colVecFreeFn),
     ("btree_insert_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeInsertStepDecl) btree_insert_step)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeInsertRefillDecl, (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub,
    (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub, (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl btreeInsertStepDecl]
  (LLBCSharp.toSymbolicFunDecl btreeInsertRefillDecl)
attribute [irreducible] btree_insert_refill

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv [("col_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub colVecPushFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeRemoveStepDecl, (VecLib.vecPushSigOf colEntryTy "col_vec_push").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl btreeRemoveStepDecl)
attribute [irreducible] btree_remove_step

set_option synthInstance.maxSize 1024 in set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [("col_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub colVecPopFn),
     ("col_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub colVecFreeFn),
     ("btree_remove_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeRemoveStepDecl) btree_remove_step)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeRemoveRefillDecl, (VecLib.vecPopSigOf colEntryTy "col_vec_pop").toSymbolicStub,
    (VecLib.vecFreeSigOf colEntryTy "col_vec_free").toSymbolicStub, LLBCSharp.toSymbolicFunDecl btreeRemoveStepDecl]
  (LLBCSharp.toSymbolicFunDecl btreeRemoveRefillDecl)
attribute [irreducible] btree_remove_refill

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("col_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub colVecLenFn),
     ("col_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl colGetAtDecl) col_get_at)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeFindPosDecl, (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub, LLBCSharp.toSymbolicFunDecl colGetAtDecl]
  (LLBCSharp.toSymbolicFunDecl btreeFindPosDecl)
attribute [irreducible] btree_find_pos

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("btree_find_pos", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeFindPosDecl) btree_find_pos),
     ("col_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub colVecLenFn),
     ("col_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl colGetAtDecl) col_get_at),
     ("col_drain_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl colDrainRevDecl) col_drain_rev),
     ("btree_insert_refill", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeInsertRefillDecl) btree_insert_refill),
     ("col_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf colEntryTy "col_vec_index_mut").toSymbolicStub colVecIndexMutFn)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeEntryOrDefaultDecl, LLBCSharp.toSymbolicFunDecl btreeFindPosDecl,
    (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub, LLBCSharp.toSymbolicFunDecl colGetAtDecl,
    LLBCSharp.toSymbolicFunDecl colDrainRevDecl, LLBCSharp.toSymbolicFunDecl btreeInsertRefillDecl,
    (VecLib.vecIndexMutSigOf colEntryTy "col_vec_index_mut").toSymbolicStub]
  (LLBCSharp.toSymbolicFunDecl btreeEntryOrDefaultDecl)
attribute [irreducible] btree_entry_or_default

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("btree_find_pos", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeFindPosDecl) btree_find_pos),
     ("col_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub colVecLenFn),
     ("col_get_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl colGetAtDecl) col_get_at),
     ("col_drain_rev", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl colDrainRevDecl) col_drain_rev),
     ("btree_remove_refill", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeRemoveRefillDecl) btree_remove_refill)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeRemoveDecl, LLBCSharp.toSymbolicFunDecl btreeFindPosDecl,
    (VecLib.vecLenSigOf colEntryTy "col_vec_len").toSymbolicStub, LLBCSharp.toSymbolicFunDecl colGetAtDecl,
    LLBCSharp.toSymbolicFunDecl colDrainRevDecl, LLBCSharp.toSymbolicFunDecl btreeRemoveRefillDecl]
  (LLBCSharp.toSymbolicFunDecl btreeRemoveDecl)
attribute [irreducible] btree_remove

#compile_llbc (eff := EmptyE) (fuel := 25) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [("btree_entry_or_default", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl btreeEntryOrDefaultDecl) btree_entry_or_default),
     ("btree_remove", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl btreeRemoveDecl) btree_remove)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl btreeUpdateDeltaValDecl, LLBCSharp.toSymbolicFunDecl btreeEntryOrDefaultDecl, LLBCSharp.toSymbolicFunDecl btreeRemoveDecl]
  (LLBCSharp.toSymbolicFunDecl btreeUpdateDeltaValDecl)
attribute [irreducible] btree_update_delta_val

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv [("btree_update_delta_val", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl btreeUpdateDeltaValDecl) btree_update_delta_val)] fun _ => none)
  [LLBCSharp.toSymbolicFunDecl part1ApplyEventValDecl, LLBCSharp.toSymbolicFunDecl btreeUpdateDeltaValDecl]
  (LLBCSharp.toSymbolicFunDecl part1ApplyEventValDecl)
attribute [irreducible] part1_apply_event_val
end Declarations

/-! ## Section 3: Universal `wpPure` Correctness & Panic-Freedom Specs -/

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

theorem wp_col_get_at {xs : List (Int × Int)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    ⊢@{IProp GF} wpPure ⊤ (col_get_at (xs, idx)) (fun r => iprop(⌜r = xs[idx.toNat]'hlt⌝)) := by
  unfold col_get_at; simp_ty; apply wpPure_later_intro
  erw [colVecIndexFn_ok hnn hlt]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; rfl

theorem wp_col_drain_rev (col₀ : List (Int × Int)) :
    ⊢@{IProp GF} wpPure ⊤ (col_drain_rev col₀) (fun (rev, back) => iprop(⌜rev = col₀.reverse ∧ back () = .ret []⌝)) := by
  unfold col_drain_rev; simp_ty; dsimp only [colVecNewFn, colVecPushFn]
  apply wpPure_later_intro; erw [ITree.bind_ret]; wp_bind
  refine wpPure_wand (Φ₁ := fun out => iprop(⌜out.1.2.2.1 = col₀.reverse ∧ (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun a => iprop(⌜a.1.2.1 ++ a.1.1.reverse = col₀.reverse ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hrev, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.1 = []
      · simp only [colVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil, List.reverse_nil, List.append_nil] at hrev
        exact ⟨hrev, fun z => by (try dsimp only); rw [hback z], rfl⟩
      · simp only [colVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro
        refine ⟨?_, fun z => by (try dsimp only); rw [hback z]⟩
        have hrev_cur : a.1.1.reverse = [a.1.1.getLast hnil] ++ a.1.1.dropLast.reverse := by
          simpa using congrArg List.reverse (List.dropLast_concat_getLast hnil).symm
        rw [List.append_assoc, ← hrev_cur]; exact hrev
    · ipureintro; exact ⟨List.nil_append col₀.reverse, fun _ => rfl⟩
  · iintro %out ⟨%htmp, %hback, %hback1⟩; rcases out with ⟨⟨_, _, bClean, _⟩, back, back_1⟩; dsimp only at htmp hback hback1 ⊢
    rw [hback1]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; refine ⟨htmp, ?_⟩; rw [hback []]

theorem wp_btree_insert_step (col : List (Int × Int)) (elem zero : Int × Int) (idx pos : Int) :
    ⊢@{IProp GF} wpPure ⊤ (btree_insert_step (col, elem, zero, idx, pos))
      (fun (nextIdx, back) => iprop(⌜nextIdx = idx + 1 ∧
        back () = .ret (if idx = pos then (col ++ [zero]) ++ [elem] else col ++ [elem])⌝)) := by
  unfold btree_insert_step; simp_ty; dsimp only [colVecPushFn]
  by_cases h : idx = pos
  · simp only [h, ↓reduceIte]; apply wpPure_later_intro; simp_binds
    apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨rfl, rfl⟩
  · simp only [h, ↓reduceIte]; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨rfl, rfl⟩

private theorem getLast_snoc {α : Type} (xs : List α) (x : α) (h : xs ++ [x] ≠ []) : (xs ++ [x]).getLast h = x := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : tl ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil tl (List.cons_ne_nil x [])
    revert h; change ∀ (h : hd :: (tl ++ [x]) ≠ []), (hd :: (tl ++ [x])).getLast h = x
    cases htl : tl ++ [x] with
    | nil => exact fun _ => False.elim (hne htl)
    | cons b bs =>
      intro h
      have hih : ∀ (h' : b :: bs ≠ []), (b :: bs).getLast h' = x :=
        Eq.mp (congrArg (fun l => ∀ (h' : l ≠ []), l.getLast h' = x) htl) ih
      exact hih (List.cons_ne_nil b bs)

private theorem getLast_eq_of_eq_snoc {α : Type} {xs ys : List α} {x : α} (h : xs = ys ++ [x]) (hne : xs ≠ []) : xs.getLast hne = x := by
  subst h; exact getLast_snoc ys x hne

private theorem dropLast_snoc {α : Type} (xs : List α) (x : α) : (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : tl ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil tl (List.cons_ne_nil x [])
    cases h : tl ++ [x] with
    | nil => exact False.elim (hne h)
    | cons b bs =>
      have hdl : (hd :: b :: bs).dropLast = hd :: (b :: bs).dropLast := rfl
      change (hd :: (tl ++ [x])).dropLast = hd :: tl; rw [h, hdl, ← h, ih]

private theorem take_succ_eq_snoc {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : xs.take (k + 1) = xs.take k ++ [xs[k]'h] := by
  induction xs generalizing k with
  | nil => cases h
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change hd :: tl.take (k' + 1) = hd :: (tl.take k' ++ [tl[k']'(Nat.lt_of_succ_lt_succ h)])
      exact congrArg (hd :: ·) (ih k' (Nat.lt_of_succ_lt_succ h))

private theorem drop_append_of_le_length {α : Type} (xs ys : List α) (k : Nat) (hk : k ≤ xs.length) : (xs ++ ys).drop k = xs.drop k ++ ys := by
  induction xs generalizing k with
  | nil => have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0; rfl
  | cons _ tl ih => cases k with | zero => rfl | succ k' => exact ih k' (Nat.le_of_succ_le_succ hk)

private theorem drop_length_self {α : Type} (xs : List α) : xs.drop xs.length = [] := by
  induction xs with | nil => rfl | cons _ _ ih => exact ih
private theorem take_length_self {α : Type} (xs : List α) : xs.take xs.length = xs := by
  induction xs with | nil => rfl | cons hd _ ih => exact congrArg (hd :: ·) ih

private theorem length_take_of_le {α : Type} (xs : List α) (k : Nat) (hk : k ≤ xs.length) : (xs.take k).length = k := by
  induction xs generalizing k with
  | nil => have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0; rfl
  | cons _ tl ih => cases k with | zero => rfl | succ k' => exact congrArg Nat.succ (ih k' (Nat.le_of_succ_le_succ hk))

private theorem drop_eq_getElem_cons_aux {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : xs.drop k = (xs[k]'h) :: xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => cases h
  | cons _ tl ih => cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ h)

private theorem length_le_of_drop_eq_nil {α : Type} (xs : List α) (k : Nat) (h : xs.drop k = []) : xs.length ≤ k := by
  induction xs generalizing k with
  | nil => exact Nat.zero_le k
  | cons _ tl ih => cases k with | zero => cases h | succ k' => exact Nat.succ_le_succ (ih k' h)

private def InsertRefillInv (col₀ : List (Int × Int)) (key pos : Int) (col : List (Int × Int)) (idx : Int) (rev : List (Int × Int)) : Prop :=
  0 ≤ idx ∧ idx.toNat ≤ col₀.length ∧ rev = (col₀.drop idx.toNat).reverse ∧
  col = (if pos < idx then col₀.take pos.toNat ++ (key, 0) :: (col₀.take idx.toNat).drop pos.toNat else col₀.take idx.toNat)

private theorem insertRefillInv_init (col₀ : List (Int × Int)) (key pos : Int) (hp0 : 0 ≤ pos) :
    InsertRefillInv col₀ key pos [] 0 col₀.reverse := by
  refine ⟨by omega, Nat.zero_le _, rfl, ?_⟩; rw [ite_eq_right (by omega)]; rfl

private theorem insertRefillInv_step {col₀ col rev : List (Int × Int)} {key pos idx : Int}
    (hp0 : 0 ≤ pos) (hinv : InsertRefillInv col₀ key pos col idx rev) (hnil : rev ≠ []) :
    InsertRefillInv col₀ key pos
      (if idx = pos then (col ++ [(key, 0)]) ++ [rev.getLast hnil] else col ++ [rev.getLast hnil]) (idx + 1) rev.dropLast := by
  rcases hinv with ⟨hidx0, hidx_le, hrev, hcol⟩
  have hlt : idx.toNat < col₀.length :=
    if h : idx.toNat < col₀.length then h
    else False.elim <| hnil <| by
      have hdrop : col₀.drop idx.toNat = [] :=
        (Nat.eq_or_lt_of_le hidx_le).elim (fun heq => heq ▸ drop_length_self col₀) (fun h' => False.elim (h h'))
      rw [hrev, hdrop]; rfl
  have hrev_snoc : rev = (col₀.drop (idx.toNat + 1)).reverse ++ [col₀[idx.toNat]'hlt] := by
    rw [hrev, drop_eq_getElem_cons_aux col₀ idx.toNat hlt, List.reverse_cons]
  have hlast : rev.getLast hnil = col₀[idx.toNat]'hlt := getLast_eq_of_eq_snoc hrev_snoc hnil
  have hdropL : rev.dropLast = (col₀.drop (idx.toNat + 1)).reverse := by rw [hrev_snoc, dropLast_snoc]
  have htoNat_succ : (idx + 1).toNat = idx.toNat + 1 := by omega
  refine ⟨by omega, by omega, by rw [hdropL, htoNat_succ], ?_⟩; rw [hlast, htoNat_succ]
  have htake_succ : col₀.take (idx.toNat + 1) = col₀.take idx.toNat ++ [col₀[idx.toNat]'hlt] := take_succ_eq_snoc col₀ idx.toNat hlt
  have hlen_take : (col₀.take idx.toNat).length = idx.toNat := length_take_of_le col₀ idx.toNat (Nat.le_of_lt hlt)
  by_cases heq : idx = pos
  · subst heq; rw [ite_eq_left rfl, hcol, ite_eq_right (by omega), ite_eq_left (by omega), htake_succ]
    have hdrop_k : (col₀.take idx.toNat ++ [col₀[idx.toNat]'hlt]).drop idx.toNat = [col₀[idx.toNat]'hlt] := by
      rw [drop_append_of_le_length _ _ idx.toNat (by omega)]
      have hd := drop_length_self (col₀.take idx.toNat); rw [hlen_take] at hd; rw [hd]; rfl
    change (col₀.take idx.toNat ++ [(key, 0)]) ++ [col₀[idx.toNat]'hlt] =
      col₀.take idx.toNat ++ (key, 0) :: (col₀.take idx.toNat ++ [col₀[idx.toNat]'hlt]).drop idx.toNat
    rw [hdrop_k, List.append_assoc]; rfl
  · rw [ite_eq_right heq]
    by_cases hplt : pos < idx
    · have hple_k : pos.toNat ≤ (col₀.take idx.toNat).length := by rw [hlen_take]; omega
      rw [hcol, ite_eq_left hplt, ite_eq_left (by omega), htake_succ, drop_append_of_le_length _ _ pos.toNat hple_k]
      simp [List.append_assoc]
    · rw [hcol, ite_eq_right hplt, ite_eq_right (by omega), htake_succ]

private theorem insertRefillInv_exit {col₀ col : List (Int × Int)} {key pos idx : Int}
    (hp0 : 0 ≤ pos) (hple : pos.toNat ≤ col₀.length) (hinv : InsertRefillInv col₀ key pos col idx []) :
    (if idx = pos then col ++ [(key, 0)] else col) = col₀.take pos.toNat ++ (key, 0) :: col₀.drop pos.toNat := by
  rcases hinv with ⟨hidx0, hidx_le, hrev, hcol⟩
  have hdrop_nil : col₀.drop idx.toNat = [] := by
    simpa only [List.reverse_nil, List.reverse_reverse] using (congrArg List.reverse hrev).symm
  have hidx_eq_len : idx.toNat = col₀.length := Nat.le_antisymm hidx_le (length_le_of_drop_eq_nil col₀ idx.toNat hdrop_nil)
  by_cases heq : idx = pos
  · rw [ite_eq_left heq, hcol, ite_eq_right (by omega), hidx_eq_len, take_length_self]
    have hpos_len : pos.toNat = col₀.length := by rw [← heq]; exact hidx_eq_len
    rw [hpos_len, take_length_self, drop_length_self]
  · rw [ite_eq_right heq, hcol, ite_eq_left (by omega), hidx_eq_len, take_length_self]

theorem wp_btree_insert_refill (col₀ : List (Int × Int)) (key pos : Int) (hp0 : 0 ≤ pos) (hple : pos.toNat ≤ col₀.length) :
    ⊢@{IProp GF} wpPure ⊤ (btree_insert_refill ([], col₀.reverse, key, pos))
      (fun (_, back) => iprop(⌜back () = .ret (col₀.take pos.toNat ++ (key, 0) :: col₀.drop pos.toNat)⌝)) := by
  unfold btree_insert_refill; simp_ty; dsimp only [colVecPushFn, colVecFreeFn]; wp_bind
  refine wpPure_wand (Φ₁ := fun out =>
    iprop(⌜InsertRefillInv col₀ key pos out.1.1 out.1.2.1 [] ∧
      out.1.2.2.2.2.1 = pos ∧ out.1.2.2.2.2.2.2.2.1 = (key, 0) ∧ out.1.2.2.2.2.2.2.2.2.1 = out.1.1 ∧
      (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜InsertRefillInv col₀ key pos a.1.1 a.1.2.1 a.1.2.2.2.2.1 ∧
        a.1.2.2.2.1 = pos ∧ a.1.2.2.2.2.2.1 = (key, 0) ∧ a.1.2.2.2.2.2.2.1 = a.1.1 ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hinv, %hposa, %hzeroa, %hdupa, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.2.2.2.2.1 = []
      · simp only [colVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil] at hinv
        exact ⟨hinv, hposa, by rw [hzeroa], hdupa, fun z => by (try dsimp only); rw [hback z], rfl⟩
      · simp only [colVecPopFn, hnil, ↓reduceDIte]; simp_binds; apply wpPure_later_intro; wp_bind
        refine wpPure_wand (wp_btree_insert_step a.1.1 (a.1.2.2.2.2.1.getLast hnil)
          (a.1.2.2.2.2.2.1.1, a.1.2.2.2.2.2.1.2) a.1.2.1 a.1.2.2.2.1) ?_
        iintro %p ⟨%hnext, %hb_step⟩; rcases p with ⟨nextIdx, back_step⟩; dsimp only at hnext hb_step ⊢
        rw [hb_step]; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro
        refine ⟨?_, hposa, by rw [hzeroa], rfl, fun z => by (try dsimp only); rw [hback z]⟩
        rw [hnext, hposa, hzeroa]; exact insertRefillInv_step hp0 hinv hnil
    · ipureintro; exact ⟨insertRefillInv_init col₀ key pos hp0, rfl, rfl, rfl, fun _ => rfl⟩
  · iintro %out ⟨%hinv_exit, %hpos_out, %hzero_out, %hdup_out, %hback, %hback1⟩
    have hexit := insertRefillInv_exit hp0 hple hinv_exit
    by_cases heq : out.1.2.1 = out.1.2.2.2.2.1
    · erw [ite_eq_left heq]; apply wpPure_later_intro; rw [hback1]; simp_binds
      apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; rw [hback _]
      rw [hpos_out] at heq; rw [ite_eq_left heq] at hexit; rw [hzero_out]; exact congrArg ITree.ret hexit
    · erw [ite_eq_right heq]; rw [hback1]; simp_binds; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
      imodintro; ipureintro; rw [hback _, hdup_out]; rw [hpos_out] at heq; rw [ite_eq_right heq] at hexit
      exact congrArg ITree.ret hexit

theorem wp_btree_remove_step (col : List (Int × Int)) (elem : Int × Int) (idx pos : Int) :
    ⊢@{IProp GF} wpPure ⊤ (btree_remove_step (col, elem, idx, pos))
      (fun (nextIdx, back) => iprop(⌜nextIdx = idx + 1 ∧ back () = .ret (if idx = pos then col else col ++ [elem])⌝)) := by
  unfold btree_remove_step; simp_ty; dsimp only [colVecPushFn]
  by_cases h : idx = pos
  · simp only [h, ↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨rfl, rfl⟩
  · simp only [h, ↓reduceIte]; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨rfl, rfl⟩

private def RemoveRefillInv (col₀ : List (Int × Int)) (pos : Int) (col : List (Int × Int)) (idx : Int) (rev : List (Int × Int)) : Prop :=
  0 ≤ idx ∧ idx.toNat ≤ col₀.length ∧ rev = (col₀.drop idx.toNat).reverse ∧
  col = (if pos < idx then col₀.take pos.toNat ++ (col₀.take idx.toNat).drop (pos.toNat + 1) else col₀.take idx.toNat)

private theorem removeRefillInv_init (col₀ : List (Int × Int)) (pos : Int) (hp0 : 0 ≤ pos) :
    RemoveRefillInv col₀ pos [] 0 col₀.reverse := by
  refine ⟨by omega, Nat.zero_le _, rfl, ?_⟩; rw [ite_eq_right (by omega)]; rfl

private theorem removeRefillInv_step {col₀ col rev : List (Int × Int)} {pos idx : Int}
    (hp0 : 0 ≤ pos) (hinv : RemoveRefillInv col₀ pos col idx rev) (hnil : rev ≠ []) :
    RemoveRefillInv col₀ pos (if idx = pos then col else col ++ [rev.getLast hnil]) (idx + 1) rev.dropLast := by
  rcases hinv with ⟨hidx0, hidx_le, hrev, hcol⟩
  have hlt : idx.toNat < col₀.length :=
    if h : idx.toNat < col₀.length then h
    else False.elim <| hnil <| by
      have hdrop : col₀.drop idx.toNat = [] :=
        (Nat.eq_or_lt_of_le hidx_le).elim (fun heq => heq ▸ drop_length_self col₀) (fun h' => False.elim (h h'))
      rw [hrev, hdrop]; rfl
  have hrev_snoc : rev = (col₀.drop (idx.toNat + 1)).reverse ++ [col₀[idx.toNat]'hlt] := by
    rw [hrev, drop_eq_getElem_cons_aux col₀ idx.toNat hlt, List.reverse_cons]
  have hlast : rev.getLast hnil = col₀[idx.toNat]'hlt := getLast_eq_of_eq_snoc hrev_snoc hnil
  have hdropL : rev.dropLast = (col₀.drop (idx.toNat + 1)).reverse := by rw [hrev_snoc, dropLast_snoc]
  have htoNat_succ : (idx + 1).toNat = idx.toNat + 1 := by omega
  refine ⟨by omega, by omega, by rw [hdropL, htoNat_succ], ?_⟩; rw [hlast, htoNat_succ]
  have htake_succ : col₀.take (idx.toNat + 1) = col₀.take idx.toNat ++ [col₀[idx.toNat]'hlt] := take_succ_eq_snoc col₀ idx.toNat hlt
  have hlen_take1 : (col₀.take (idx.toNat + 1)).length = idx.toNat + 1 := length_take_of_le col₀ (idx.toNat + 1) hlt
  have hlen_take : (col₀.take idx.toNat).length = idx.toNat := length_take_of_le col₀ idx.toNat (Nat.le_of_lt hlt)
  by_cases heq : idx = pos
  · subst heq; rw [ite_eq_left rfl, hcol, ite_eq_right (by omega), ite_eq_left (by omega)]
    have hd : (col₀.take (idx.toNat + 1)).drop (idx.toNat + 1) = [] := by
      have := drop_length_self (col₀.take (idx.toNat + 1)); rwa [hlen_take1] at this
    change col₀.take idx.toNat = col₀.take idx.toNat ++ (col₀.take (idx.toNat + 1)).drop (idx.toNat + 1)
    rw [hd, List.append_nil]
  · rw [ite_eq_right heq]
    by_cases hplt : pos < idx
    · have hple_k : pos.toNat + 1 ≤ (col₀.take idx.toNat).length := by rw [hlen_take]; omega
      rw [hcol, ite_eq_left hplt, ite_eq_left (by omega), htake_succ, drop_append_of_le_length _ _ (pos.toNat + 1) hple_k, List.append_assoc]
    · rw [hcol, ite_eq_right hplt, ite_eq_right (by omega), htake_succ]

private theorem removeRefillInv_exit {col₀ col : List (Int × Int)} {pos idx : Int}
    (hp0 : 0 ≤ pos) (hplt : pos.toNat < col₀.length) (hinv : RemoveRefillInv col₀ pos col idx []) :
    col = col₀.take pos.toNat ++ col₀.drop (pos.toNat + 1) := by
  rcases hinv with ⟨hidx0, hidx_le, hrev, hcol⟩
  have hdrop_nil : col₀.drop idx.toNat = [] := by
    simpa only [List.reverse_nil, List.reverse_reverse] using (congrArg List.reverse hrev).symm
  have hidx_eq_len : idx.toNat = col₀.length := Nat.le_antisymm hidx_le (length_le_of_drop_eq_nil col₀ idx.toNat hdrop_nil)
  rw [hcol, ite_eq_left (by omega), hidx_eq_len, take_length_self]

theorem wp_btree_remove_refill (col₀ : List (Int × Int)) (pos : Int) (hp0 : 0 ≤ pos) (hplt : pos.toNat < col₀.length) :
    ⊢@{IProp GF} wpPure ⊤ (btree_remove_refill ([], col₀.reverse, pos))
      (fun (_, back) => iprop(⌜back () = .ret (col₀.take pos.toNat ++ col₀.drop (pos.toNat + 1))⌝)) := by
  unfold btree_remove_refill; simp_ty; dsimp only [colVecFreeFn]; wp_bind
  refine wpPure_wand (Φ₁ := fun out =>
    iprop(⌜RemoveRefillInv col₀ pos out.1.1 out.1.2.1 [] ∧
      out.1.2.2.2.2.2.2.1 = out.1.1 ∧ (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜RemoveRefillInv col₀ pos a.1.1 a.1.2.1 a.1.2.2.2.1 ∧
        a.1.2.2.1 = pos ∧ a.1.2.2.2.2.1 = a.1.1 ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hinv, %hposa, %hdupa, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.2.2.2.1 = []
      · simp only [colVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil] at hinv
        exact ⟨hinv, hdupa, fun z => by (try dsimp only); rw [hback z], rfl⟩
      · simp only [colVecPopFn, hnil, ↓reduceDIte]; simp_binds; apply wpPure_later_intro; wp_bind
        refine wpPure_wand (wp_btree_remove_step a.1.1 (a.1.2.2.2.1.getLast hnil) a.1.2.1 a.1.2.2.1) ?_
        iintro %p ⟨%hnext, %hb_step⟩; rcases p with ⟨nextIdx, back_step⟩; dsimp only at hnext hb_step ⊢
        rw [hb_step]; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro
        refine ⟨?_, hposa, rfl, fun z => by (try dsimp only); rw [hback z]⟩
        rw [hnext, hposa]; exact removeRefillInv_step hp0 hinv hnil
    · ipureintro; exact ⟨removeRefillInv_init col₀ pos hp0, rfl, rfl, fun _ => rfl⟩
  · iintro %out ⟨%hinv_exit, %hdup_out, %hback, %hback1⟩
    rw [hback1]; simp_binds; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
    imodintro; ipureintro; rw [hback _, hdup_out, removeRefillInv_exit hp0 hplt hinv_exit]

theorem wp_btree_find_pos (col : List (Int × Int)) (key : Int) :
    ⊢@{IProp GF} wpPure ⊤ (btree_find_pos (col, key)) (fun pos => iprop(⌜BTreeFindPosPostInt col key pos⌝)) := by
  unfold btree_find_pos; simp_ty; apply wpPure_later_intro; dsimp only [colVecLenFn]; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun r => iprop(⌜match r with
    | .inl v => BTreeFindPosPostInt col key v.1.2.2.2.2.2.1 ∧ ∃ l, v.2.2 [] = .ret l
    | .inr (.inl _) => False
    | .inr (.inr v) => BTreeFindPosPostInt col key v.1.2.2.2.2.1⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.1 = col ∧ a.1.2.1 = key ∧ a.1.2.2.1 = (col.length : Int) ∧ BTreeFindPosInvInt col key a.1.2.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hcol, %hkey, %hn, %hinv⟩
      by_cases hge : a.1.2.2.1 ≤ a.1.2.2.2.1
      · erw [ite_eq_left hge]; erw [wpPure_ret]; imodintro; ipureintro
        dsimp only; exact btreeFindPosInvInt_exit_end hinv (by omega)
      · erw [ite_eq_right hge]
        have hlt_int : a.1.2.2.2.1 < (col.length : Int) := by omega
        have hlt_nat : a.1.2.2.2.1.toNat < col.length := by have := hinv.1; omega
        have hlt_a : a.1.2.2.2.1.toNat < a.1.1.length := by rw [hcol]; exact hlt_nat
        apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_col_get_at hinv.1 hlt_a) _ ?_
        iintro %val %hval; (try dsimp only)
        have hval_col : val = col[a.1.2.2.2.1.toNat]'hlt_nat := by subst hcol; exact hval
        by_cases hle : a.1.2.1 ≤ val.1
        · erw [ite_eq_left hle]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
          refine ⟨btreeFindPosInvInt_exit_ge hinv hlt_int ?_, _, rfl⟩; rw [← hval_col, ← hkey]; omega
        · erw [ite_eq_right hle]; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro; dsimp only
          refine ⟨hcol, hkey, hn, btreeFindPosInvInt_step hinv hlt_int ?_⟩; rw [← hval_col, ← hkey]; omega
    · ipureintro; exact ⟨rfl, rfl, rfl, btreeFindPosInvInt_init col key⟩
  · iintro %r %hr; rcases r with v | (u | v)
    · rcases v with ⟨_, _, vb⟩; dsimp only at hr ⊢; rcases hr with ⟨hpost, l, hl⟩
      rw [hl]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact hpost
    · exact False.elim hr
    · dsimp only at hr ⊢; erw [wpPure_ret]; imodintro; ipureintro; exact hr

theorem wp_btree_entry_or_default {col : List (Int × Int)} (key : Int) (hsort : BTreeSorted col) :
    ⊢@{IProp GF} wpPure ⊤ (btree_entry_or_default (col, key))
      (fun res => iprop(∃ (col_mid : List (Int × Int)) (pos : Nat) (hlt : pos < col_mid.length),
        ⌜res = .inl ((col_mid[pos]'hlt).2, fun v' => .ret (col_mid.set pos (key, v'))) ∧ (col_mid[pos]'hlt).1 = key ∧
          (∀ delta : Int, BTreeAddDeltaPost col (col_mid.set pos (key, (col_mid[pos]'hlt).2 + delta)) key delta)⌝)) := by
  unfold btree_entry_or_default; simp_ty
  apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_btree_find_pos col key) _ ?_
  iintro %pos %hfind; (try dsimp only)
  apply wpPure_later_intro; (try dsimp only [colVecLenFn]); simp_binds
  have hnn : 0 ≤ pos := hfind.1
  have hple : pos.toNat ≤ col.length := hfind.2.1
  by_cases hge : (col.length : Int) ≤ pos
  · erw [ite_eq_left hge]
    have hmiss : pos.toNat = col.length ∨ ∃ hlt : pos.toNat < col.length, key < (col[pos.toNat]'hlt).1 := Or.inl (by omega)
    apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_col_drain_rev col) ?_
    iintro %p1 ⟨%hrev1, %hb1⟩; rcases p1 with ⟨rev1, back1⟩; dsimp only at hrev1 hb1 ⊢; rw [hb1, hrev1]; simp_binds
    apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_btree_insert_refill col key pos hnn hple) ?_
    iintro %p2 %hb2; rcases p2 with ⟨_, back2⟩; dsimp only at hb2 ⊢; rw [hb2]; simp_binds
    let col_mid := col.take pos.toNat ++ (key, 0) :: col.drop pos.toNat
    have hspec := fun delta => btreeAddDeltaPost_of_miss (delta := delta) hsort hfind.2 hmiss (col_mid := col_mid) rfl
    obtain ⟨hlt_mid, hkv_mid, _, _⟩ := hspec 0
    apply wpPure_later_intro; erw [colVecIndexMutFn_ok hnn hlt_mid]; simp_binds; erw [wpPure_ret]
    imodintro; iexists col_mid, pos.toNat, hlt_mid; ipureintro
    have hkey_mid : (col_mid[pos.toNat]'hlt_mid).1 = key := by rw [hkv_mid]
    refine ⟨by congr 1; congr 1; funext y; rw [hkey_mid], hkey_mid, fun delta => ?_⟩
    obtain ⟨_, hkv_d, _, hpost_0d⟩ := hspec delta; rw [show (col_mid[pos.toNat]'hlt_mid).2 = 0 by rw [hkv_d]]; exact hpost_0d
  · erw [ite_eq_right hge]; have hlt : pos.toNat < col.length := by omega
    apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_col_get_at hnn hlt) _ ?_
    iintro %entry %hentry; (try dsimp only)
    by_cases hkey_eq : entry.1 = key
    · erw [ite_eq_left hkey_eq]; have hkey_col : (col[pos.toNat]'hlt).1 = key := by rw [← hentry]; exact hkey_eq
      apply wpPure_later_intro; erw [colVecIndexMutFn_ok hnn hlt]; simp_binds; erw [wpPure_ret]
      imodintro; iexists col, pos.toNat, hlt; ipureintro
      refine ⟨by congr 1; congr 1; funext y; rw [hkey_col], hkey_col, fun delta => btreeAddDeltaPost_of_hit hsort hlt hkey_col⟩
    · erw [ite_eq_right hkey_eq]
      have hmiss : pos.toNat = col.length ∨ ∃ hlt : pos.toNat < col.length, key < (col[pos.toNat]'hlt).1 :=
        Or.inr ⟨hlt, by have := hfind.2.2.2 hlt; rw [hentry] at hkey_eq; omega⟩
      apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_col_drain_rev col) ?_
      iintro %p1 ⟨%hrev1, %hb1⟩; rcases p1 with ⟨rev1, back1⟩; dsimp only at hrev1 hb1 ⊢; rw [hb1, hrev1]; simp_binds
      apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_btree_insert_refill col key pos hnn hple) ?_
      iintro %p2 %hb2; rcases p2 with ⟨_, back2⟩; dsimp only at hb2 ⊢; rw [hb2]; simp_binds
      let col_mid := col.take pos.toNat ++ (key, 0) :: col.drop pos.toNat
      have hspec := fun delta => btreeAddDeltaPost_of_miss (delta := delta) hsort hfind.2 hmiss (col_mid := col_mid) rfl
      obtain ⟨hlt_mid, hkv_mid, _, _⟩ := hspec 0
      apply wpPure_later_intro; erw [colVecIndexMutFn_ok hnn hlt_mid]; simp_binds; erw [wpPure_ret]
      imodintro; iexists col_mid, pos.toNat, hlt_mid; ipureintro
      have hkey_mid : (col_mid[pos.toNat]'hlt_mid).1 = key := by rw [hkv_mid]
      refine ⟨by congr 1; congr 1; funext y; rw [hkey_mid], hkey_mid, fun delta => ?_⟩
      obtain ⟨_, hkv_d, _, hpost_0d⟩ := hspec delta; rw [show (col_mid[pos.toNat]'hlt_mid).2 = 0 by rw [hkv_d]]; exact hpost_0d

theorem wp_btree_remove {col : List (Int × Int)} {pos₀ : Nat} (key : Int)
    (hsort : BTreeSorted col) (hlt₀ : pos₀ < col.length) (hkv₀ : col[pos₀]'hlt₀ = (key, 0)) :
    ⊢@{IProp GF} wpPure ⊤ (btree_remove (col, key))
      (fun res => iprop(∃ back : PUnit → ITree (BaseE ⊕ₑ EmptyE) (List (Int × Int)),
        ⌜res = .inl ((), back) ∧ back () = .ret (col.take pos₀ ++ col.drop (pos₀ + 1))⌝)) := by
  unfold btree_remove; simp_ty; apply wpPure_later_intro; wp_bind
  refine wpPure_catchUnwind_apply _ _ (wp_btree_find_pos col key) _ ?_
  iintro %pos %hfind; (try dsimp only)
  have hpos_eq : pos.toNat = pos₀ := btreeFindPosPost_eq_of_key_eq hsort hfind.2 hlt₀ (by rw [hkv₀])
  have hlt : pos.toNat < col.length := by rw [hpos_eq]; exact hlt₀
  apply wpPure_later_intro; (try dsimp only [colVecLenFn]); simp_binds
  erw [ite_eq_right (show ¬ ((col.length : Int) ≤ pos) by have := hfind.1; omega)]
  apply wpPure_later_intro; wp_bind; refine wpPure_catchUnwind_apply _ _ (wp_col_get_at hfind.1 hlt) _ ?_
  iintro %entry %hentry; (try dsimp only)
  erw [ite_eq_left (show entry.1 = key by rw [hentry]; simp [hpos_eq, hkv₀])]
  apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_col_drain_rev col) ?_
  iintro %p1 ⟨%hrev1, %hb1⟩; rcases p1 with ⟨rev1, back1⟩; dsimp only at hrev1 hb1 ⊢; rw [hb1, hrev1]; simp_binds
  apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_btree_remove_refill col pos hfind.1 hlt) ?_
  iintro %p2 %hb2; rcases p2 with ⟨_, back2⟩; dsimp only at hb2 ⊢; rw [hb2, hpos_eq]; simp_binds; erw [wpPure_ret]
  imodintro; iexists (fun _ => pure (col.take pos₀ ++ col.drop (pos₀ + 1))); ipureintro; exact ⟨rfl, rfl⟩

theorem wp_btree_update_delta_val {col : List (Int × Int)} (key delta : Int) (remZero : Bool) (hsort : BTreeSorted col) :
    ⊢@{IProp GF} wpPure ⊤ (btree_update_delta_val (col, key, delta, remZero))
      (fun col' => iprop(⌜BTreeAddDeltaPost col col' key delta⌝)) := by
  unfold btree_update_delta_val; simp_ty; apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_btree_entry_or_default key hsort) ?_
  iintro %res ⟨%col_mid, %pos, %hlt, %hres, %hkey, %hpost⟩; rw [hres]; dsimp only; simp_binds
  let col₁ := col_mid.set pos (key, (col_mid[pos]'hlt).2 + delta)
  have h1 : BTreeAddDeltaPost col col₁ key delta := hpost delta
  cases remZero with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; exact h1
  | true =>
    simp only [↓reduceIte]
    by_cases hzero : (col_mid[pos]'hlt).2 + delta = 0
    · simp only [hzero, ↓reduceIte]
      let col₁' := col_mid.set pos (key, 0)
      have h1' : BTreeAddDeltaPost col col₁' key delta := by simpa only [col₁, col₁', hzero] using h1
      have hlt₁ : pos < col₁'.length := by simp [col₁', hlt]
      have hkv₁ : col₁'[pos]'hlt₁ = (key, 0) := by dsimp only [col₁']; rw [List.getElem_set_self]
      apply wpPure_later_intro; wp_bind; refine wpPure_wand (wp_btree_remove key h1'.1 hlt₁ hkv₁) ?_
      iintro %r2 ⟨%back2, %hr2, %hb2⟩; rw [hr2]; dsimp only; rw [hb2]; simp_binds; erw [wpPure_ret]
      imodintro; ipureintro; exact btreeAddDeltaPost_remove_zero h1' hlt₁ hkv₁ rfl
    · simp only [hzero, ↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; exact h1

theorem wp_part1_apply_event_val {rects : List Rect} {events : List Event} {x y h i j : Int} {col : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1ColEventsInvInt rects events x i col j) (hj : j < (events.length : Int))
    (hj_nat : j.toNat < events.length) (hev : events[j.toNat]'hj_nat = (x, (y, h))) :
    ⊢@{IProp GF} wpPure ⊤ (part1_apply_event_val (col, y, h))
      (fun col' => iprop(⌜Part1ColEventsInvInt rects events x i col' (j + 1)⌝)) := by
  have hsort : BTreeSorted col := hinv.2.2.2.2.1
  unfold part1_apply_event_val; simp_ty
  by_cases hle : h ≤ 0
  · simp only [hle, ↓reduceIte]; apply wpPure_later_intro; wp_bind
    refine wpPure_wand (wp_btree_update_delta_val y (-1) true hsort) ?_
    iintro %col₁ %h1; (try dsimp only); apply wpPure_later_intro
    refine wpPure_wand (wp_btree_update_delta_val (y - h) 1 false h1.1) ?_
    iintro %col₂ %h2; ipureintro; exact part1ColEventsInvInt_step_neg hvalid hperm hinv hj hj_nat hev (by omega) h1 h2
  · simp only [hle, ↓reduceIte]; apply wpPure_later_intro; wp_bind
    refine wpPure_wand (wp_btree_update_delta_val y 1 false hsort) ?_
    iintro %col₁ %h1; (try dsimp only); apply wpPure_later_intro
    refine wpPure_wand (wp_btree_update_delta_val (y + h) (-1) true h1.1) ?_
    iintro %col₂ %h2; ipureintro; exact part1ColEventsInvInt_step_pos hvalid hperm hinv hj hj_nat hev (by omega) h1 h2
end WPSpecs

end LeanDev.LLBC.Aoc2018Day03.Part1.BTree
