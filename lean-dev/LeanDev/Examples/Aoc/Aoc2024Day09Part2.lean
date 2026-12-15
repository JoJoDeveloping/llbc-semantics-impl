import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2024Day09Part2Spec

/-!
# Advent of Code 2024 Day 09 Part 2 (`part2`) in Safe Borrow-Checked `LLBC`

End-to-end verified `LLBC` implementation of AoC 2024 Day 09 Part 2 (`2024/day09/src/main.rs:40-103`)
using three simultaneous `Vec<τ>` instantiations (`Vec<Item>`, `Vec<Int>`, and nested `Vec<Vec<Int>>`)
under a single `VecLib.vecAdtEnv`:
1. **Three Type-Parametric `Vec<τ>` Instantiations**: `Vec<Item>` (`"item_vec_*"`),
   `Vec<Int>` (`"pq_vec_*"`, descending min-priority queues), and nested `Vec<Vec<Int>>`
   (`"bkt_vec_*"`, 10 length-indexed gap buckets).
2. **Modular Safe Borrow-Checked `LLBC` Functions**: `pq_push`, `space_pop_at`, `space_push_at`,
   `free_space_index`, `build_space_index`, `part2`, `push_run`, and `main`.
3. **Universal `wpPure` Correctness & Panic-Freedom (`wp_build_space_index`, `wp_part2`)**:
   Proves zero OOB/assertion panics and exact agreement with the declarative flat-block whole-file
   compaction checksum `flatChecksum 0 (compactWholeFiles (expandDisk disk))` (no `usize::MAX` cap).
4. **Closed End-to-End `PL.Iris` `.NotStuck` Adequacy (`main_aoc2024_day09_part2_adequate`)**:
   Constructs `exampleDisk2024Day09` (`"2333133121414131402"`), builds the 10-bucket space index,
   runs `part2` (freeing `disk` and all 10 inner heap buffers + outer bucket vector), and asserts
   the checksum equals `2858`.
-/

namespace LeanDev.LLBC.Aoc2024Day09.Part2

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBC.Aoc2024Day09
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Three `Vec<τ>` Instantiations (`Vec<Item>`, `Vec<Int>`, `Vec<Vec<Int>>`) -/

section ContainerSetup

abbrev itemTy : LLBC.Ty := .pair .int .int
abbrev vecItemTy : LLBC.Ty := .adt (VecLib.vecSpec itemTy)
abbrev intVecTy : LLBC.Ty := .adt (VecLib.vecSpec .int)
abbrev bucketsTy : LLBC.Ty := .adt (VecLib.vecSpec intVecTy)

theorem eraseTy_vecItemTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecItemTy) = List Item := rfl
theorem eraseTy_intVecTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy intVecTy) = List Int := rfl
theorem eraseTy_bucketsTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy bucketsTy) = List (List Int) := rfl

theorem validVecElem_itemTy : VecLib.ValidVecElem itemTy = Bool.true := rfl
theorem validVecElem_int : VecLib.ValidVecElem .int = Bool.true := rfl
theorem validVecElem_intVecTy : VecLib.ValidVecElem intVecTy = Bool.true := rfl

def itemExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf itemTy
    "item_vec_new" "item_vec_len" "item_vec_push" "item_vec_pop"
    "item_vec_index" "item_vec_index_mut" "item_vec_free"
def pqExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf .int
    "pq_vec_new" "pq_vec_len" "pq_vec_push" "pq_vec_pop"
    "pq_vec_index" "pq_vec_index_mut" "pq_vec_free"
def bktExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf intVecTy
    "bkt_vec_new" "bkt_vec_len" "bkt_vec_push" "bkt_vec_pop"
    "bkt_vec_index" "bkt_vec_index_mut" "bkt_vec_free"

def externFuns : List (ExternFun EmptyE) := itemExternFuns ++ pqExternFuns ++ bktExternFuns

@[simp] theorem elemToModel_itemTy (x : Item) : VecLib.elemToModel itemTy x = x := rfl
@[simp] theorem modelToElem_itemTy (x : Item) : VecLib.modelToElem itemTy x = x := rfl
@[simp] theorem elemToModel_int (x : Int) : VecLib.elemToModel .int x = x := rfl
@[simp] theorem modelToElem_int (x : Int) : VecLib.modelToElem .int x = x := rfl
@[simp] theorem elemToModel_intVecTy (x : List Int) : VecLib.elemToModel intVecTy x = x := rfl
@[simp] theorem modelToElem_intVecTy (x : List Int) : VecLib.modelToElem intVecTy x = x := rfl

def itemVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item) := fun _ => .ret []
def itemVecLenFn : List Item → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def itemVecPushFn : List Item × Item →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def itemVecPopFn : List Item →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Item) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def itemVecIndexFn : List Item × Int → ITree (BaseE ⊕ₑ EmptyE) Item :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def itemVecIndexMutFn : List Item × Int →
    ITree (BaseE ⊕ₑ EmptyE)
      ((Item × (Item → ITree (BaseE ⊕ₑ EmptyE) (List Item))) ⊕ (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1)))
      (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def itemVecFreeFn : List Item → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

@[simp] theorem vecNewFnOf_itemTy (u : Unit) :
    VecLib.vecNewFnOf itemTy "item_vec_new" u = .ret ([] : List Item) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_itemTy_eq : VecLib.vecNewFnOf itemTy "item_vec_new" = itemVecNewFn := funext vecNewFnOf_itemTy
@[simp] theorem vecLenFnOf_itemTy (xs : List Item) :
    VecLib.vecLenFnOf itemTy "item_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_itemTy]; exact cast_eq _ _
theorem vecLenFnOf_itemTy_eq : VecLib.vecLenFnOf itemTy "item_vec_len" = itemVecLenFn := funext vecLenFnOf_itemTy
@[simp] theorem vecPushFnOf_itemTy (xs : List Item) (x : Item) :
    VecLib.vecPushFnOf itemTy "item_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_itemTy]; exact cast_eq _ _
theorem vecPushFnOf_itemTy_eq : VecLib.vecPushFnOf itemTy "item_vec_push" = itemVecPushFn :=
  funext fun ⟨xs, x⟩ => vecPushFnOf_itemTy xs x
@[simp] theorem vecPopFnOf_itemTy (xs : List Item) :
    VecLib.vecPopFnOf itemTy "item_vec_pop" xs = itemVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, itemVecPopFn]
  rw [dite_eq_left validVecElem_itemTy]; exact cast_eq _ _
theorem vecPopFnOf_itemTy_eq : VecLib.vecPopFnOf itemTy "item_vec_pop" = itemVecPopFn := funext vecPopFnOf_itemTy
@[simp] theorem vecIndexFnOf_itemTy (xs : List Item) (idx : Int) :
    VecLib.vecIndexFnOf itemTy "item_vec_index" (xs, idx) = itemVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, itemVecIndexFn]
  rw [dite_eq_left validVecElem_itemTy]; exact cast_eq _ _
theorem vecIndexFnOf_itemTy_eq : VecLib.vecIndexFnOf itemTy "item_vec_index" = itemVecIndexFn :=
  funext fun ⟨xs, idx⟩ => vecIndexFnOf_itemTy xs idx
@[simp] theorem vecIndexMutFnOf_itemTy (xs : List Item) (idx : Int) :
    VecLib.vecIndexMutFnOf itemTy "item_vec_index_mut" (xs, idx) = itemVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, itemVecIndexMutFn]
  rw [dite_eq_left validVecElem_itemTy]; exact cast_eq _ _
theorem vecIndexMutFnOf_itemTy_eq : VecLib.vecIndexMutFnOf itemTy "item_vec_index_mut" = itemVecIndexMutFn :=
  funext fun ⟨xs, idx⟩ => vecIndexMutFnOf_itemTy xs idx
@[simp] theorem vecFreeFnOf_itemTy (xs : List Item) :
    VecLib.vecFreeFnOf itemTy "item_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_itemTy_eq : VecLib.vecFreeFnOf itemTy "item_vec_free" = itemVecFreeFn := funext vecFreeFnOf_itemTy

def pqVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int) := fun _ => .ret []
def pqVecLenFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def pqVecPushFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def pqVecPopFn : List Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def pqVecIndexFn : List Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def pqVecIndexMutFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE)
      ((Int × (Int → ITree (BaseE ⊕ₑ EmptyE) (List Int))) ⊕ (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1)))
      (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def pqVecFreeFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

@[simp] theorem vecNewFnOf_int (u : Unit) :
    VecLib.vecNewFnOf .int "pq_vec_new" u = .ret ([] : List Int) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_int_eq : VecLib.vecNewFnOf .int "pq_vec_new" = pqVecNewFn := funext vecNewFnOf_int
@[simp] theorem vecLenFnOf_int (xs : List Int) :
    VecLib.vecLenFnOf .int "pq_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem vecLenFnOf_int_eq : VecLib.vecLenFnOf .int "pq_vec_len" = pqVecLenFn := funext vecLenFnOf_int
@[simp] theorem vecPushFnOf_int (xs : List Int) (x : Int) :
    VecLib.vecPushFnOf .int "pq_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem vecPushFnOf_int_eq : VecLib.vecPushFnOf .int "pq_vec_push" = pqVecPushFn :=
  funext fun ⟨xs, x⟩ => vecPushFnOf_int xs x
@[simp] theorem vecPopFnOf_int (xs : List Int) :
    VecLib.vecPopFnOf .int "pq_vec_pop" xs = pqVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, pqVecPopFn]
  rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem vecPopFnOf_int_eq : VecLib.vecPopFnOf .int "pq_vec_pop" = pqVecPopFn := funext vecPopFnOf_int
@[simp] theorem vecIndexFnOf_int (xs : List Int) (idx : Int) :
    VecLib.vecIndexFnOf .int "pq_vec_index" (xs, idx) = pqVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, pqVecIndexFn]
  rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem vecIndexFnOf_int_eq : VecLib.vecIndexFnOf .int "pq_vec_index" = pqVecIndexFn :=
  funext fun ⟨xs, idx⟩ => vecIndexFnOf_int xs idx
@[simp] theorem vecIndexMutFnOf_int (xs : List Int) (idx : Int) :
    VecLib.vecIndexMutFnOf .int "pq_vec_index_mut" (xs, idx) = pqVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, pqVecIndexMutFn]
  rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem vecIndexMutFnOf_int_eq : VecLib.vecIndexMutFnOf .int "pq_vec_index_mut" = pqVecIndexMutFn :=
  funext fun ⟨xs, idx⟩ => vecIndexMutFnOf_int xs idx
@[simp] theorem vecFreeFnOf_int (xs : List Int) :
    VecLib.vecFreeFnOf .int "pq_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_int_eq : VecLib.vecFreeFnOf .int "pq_vec_free" = pqVecFreeFn := funext vecFreeFnOf_int

def bktVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Int)) := fun _ => .ret []
def bktVecLenFn : List (List Int) → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def bktVecPushFn : List (List Int) × List Int →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Int)))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def bktVecPopFn : List (List Int) →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ List Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Int)))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def bktVecIndexFn : List (List Int) × Int → ITree (BaseE ⊕ₑ EmptyE) (List Int) :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def bktVecIndexMutFn : List (List Int) × Int →
    ITree (BaseE ⊕ₑ EmptyE)
      ((List Int × (List Int → ITree (BaseE ⊕ₑ EmptyE) (List (List Int)))) ⊕
       (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Int)))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1)))
      (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def bktVecFreeFn : List (List Int) → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

@[simp] theorem vecNewFnOf_intVecTy (u : Unit) :
    VecLib.vecNewFnOf intVecTy "bkt_vec_new" u = .ret ([] : List (List Int)) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_intVecTy_eq : VecLib.vecNewFnOf intVecTy "bkt_vec_new" = bktVecNewFn := funext vecNewFnOf_intVecTy
@[simp] theorem vecLenFnOf_intVecTy (xs : List (List Int)) :
    VecLib.vecLenFnOf intVecTy "bkt_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_intVecTy]; exact cast_eq _ _
theorem vecLenFnOf_intVecTy_eq : VecLib.vecLenFnOf intVecTy "bkt_vec_len" = bktVecLenFn := funext vecLenFnOf_intVecTy
@[simp] theorem vecPushFnOf_intVecTy (xs : List (List Int)) (x : List Int) :
    VecLib.vecPushFnOf intVecTy "bkt_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_intVecTy]; exact cast_eq _ _
theorem vecPushFnOf_intVecTy_eq : VecLib.vecPushFnOf intVecTy "bkt_vec_push" = bktVecPushFn :=
  funext fun ⟨xs, x⟩ => vecPushFnOf_intVecTy xs x
@[simp] theorem vecPopFnOf_intVecTy (xs : List (List Int)) :
    VecLib.vecPopFnOf intVecTy "bkt_vec_pop" xs = bktVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, bktVecPopFn]
  rw [dite_eq_left validVecElem_intVecTy]; exact cast_eq _ _
theorem vecPopFnOf_intVecTy_eq : VecLib.vecPopFnOf intVecTy "bkt_vec_pop" = bktVecPopFn := funext vecPopFnOf_intVecTy
@[simp] theorem vecIndexFnOf_intVecTy (xs : List (List Int)) (idx : Int) :
    VecLib.vecIndexFnOf intVecTy "bkt_vec_index" (xs, idx) = bktVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, bktVecIndexFn]
  rw [dite_eq_left validVecElem_intVecTy]; exact cast_eq _ _
theorem vecIndexFnOf_intVecTy_eq : VecLib.vecIndexFnOf intVecTy "bkt_vec_index" = bktVecIndexFn :=
  funext fun ⟨xs, idx⟩ => vecIndexFnOf_intVecTy xs idx
@[simp] theorem vecIndexMutFnOf_intVecTy (xs : List (List Int)) (idx : Int) :
    VecLib.vecIndexMutFnOf intVecTy "bkt_vec_index_mut" (xs, idx) = bktVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, bktVecIndexMutFn]
  rw [dite_eq_left validVecElem_intVecTy]; exact cast_eq _ _
theorem vecIndexMutFnOf_intVecTy_eq :
    VecLib.vecIndexMutFnOf intVecTy "bkt_vec_index_mut" = bktVecIndexMutFn :=
  funext fun ⟨xs, idx⟩ => vecIndexMutFnOf_intVecTy xs idx
@[simp] theorem vecFreeFnOf_intVecTy (xs : List (List Int)) :
    VecLib.vecFreeFnOf intVecTy "bkt_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_intVecTy_eq : VecLib.vecFreeFnOf intVecTy "bkt_vec_free" = bktVecFreeFn := funext vecFreeFnOf_intVecTy

end ContainerSetup

/-! ## Section 2: Modular Safe Borrow-Checked `LLBC` Declarations & Compilation -/

section Declarations

set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

private def C_VAR : TypedVar := Var.of "c" .bool
private def U_VAR : TypedVar := Var.of "u_tmp" .unit
private def RET_UNIT : TypedVar := Var.of "ret" .unit
private def RET_INT : TypedVar := Var.of "ret" .int
private def RET_BOOL : TypedVar := Var.of "ret" .bool
private def RET_INTVEC : TypedVar := Var.of "ret" intVecTy
private def RET_BSI : TypedVar := Var.of "ret" bucketsTy
private def RET_ITEM : TypedVar := Var.of "ret" itemTy

private def H_PQ : TypedVar := Var.of "h" (.refMut 0 intVecTy)
private def X_PQ : TypedVar := Var.of "x" .int
private def TMP_PQ : TypedVar := Var.of "tmp" intVecTy
private def TMP2_PQ : TypedVar := Var.of "tmp2" intVecTy
private def M_H_PQ : TypedVar := Var.of "m_h" (.refMut 0 intVecTy)
private def M_TMP_PQ : TypedVar := Var.of "m_tmp" (.refMut 0 intVecTy)
private def POP_PQ : TypedVar := Var.of "pop_res" (.sum .unit .int)
private def Y_PQ : TypedVar := Var.of "y" .int
private def INS_PQ : TypedVar := Var.of "inserted" .bool

def pqDrainAllDecl : LLBC.FunDecl := {
  name := "pq_drain_all", regions := [0], params := [H_PQ.decl],
  locals := [TMP_PQ.decl, TMP2_PQ.decl, M_H_PQ.decl, M_TMP_PQ.decl, POP_PQ.decl, Y_PQ.decl, U_VAR.decl],
  retVar := RET_INTVEC, retTy := intVecTy,
  body := seq [
    call TMP_PQ "pq_vec_new" [],
    looping (seq [
      M_H_PQ.assign_to (H_PQ.deref.borrowed Mut), call POP_PQ "pq_vec_pop" [M_H_PQ.moved],
      matchon POP_PQ.toPlace
        (seq [ U_VAR.assign_to ((POP_PQ.field Left).moved), break_n 0 ])
        (seq [
          Y_PQ.assign_to ((POP_PQ.field Right).copied), M_TMP_PQ.assign_to (TMP_PQ.borrowed Mut),
          call U_VAR "pq_vec_push" [M_TMP_PQ.moved, Y_PQ.copied],
          TMP2_PQ.assign_to TMP_PQ.moved, TMP_PQ.assign_to TMP2_PQ.moved,
          M_H_PQ.assign_to (H_PQ.deref.borrowed Mut), continue_n 0 ]) ]),
    RET_INTVEC.assign_to TMP_PQ.moved, ret ]
}

def pqRefillStepDecl : LLBC.FunDecl := {
  name := "pq_refill_step", regions := [0],
  params := [H_PQ.decl, X_PQ.decl, Y_PQ.decl, INS_PQ.decl],
  locals := [M_H_PQ.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_BOOL, retTy := .bool,
  body := seq [
    RET_BOOL.assign_to INS_PQ.copied,
    ifthen RET_BOOL.copied skip
      (seq [
        C_VAR.assign_to (X_PQ.copied.le Y_PQ.copied),
        ifthen C_VAR.copied skip
          (seq [
            M_H_PQ.assign_to (H_PQ.deref.borrowed Mut),
            call U_VAR "pq_vec_push" [M_H_PQ.moved, X_PQ.copied],
            RET_BOOL.assign_to (b Bool.true) ]) ]),
    M_H_PQ.assign_to (H_PQ.deref.borrowed Mut),
    call U_VAR "pq_vec_push" [M_H_PQ.moved, Y_PQ.copied], ret ]
}

def pqInsertRefillDecl : LLBC.FunDecl := {
  name := "pq_insert_refill", regions := [0],
  params := [H_PQ.decl, TMP_PQ.decl, X_PQ.decl],
  locals := [TMP2_PQ.decl, M_H_PQ.decl, M_TMP_PQ.decl, POP_PQ.decl, Y_PQ.decl, INS_PQ.decl, U_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    INS_PQ.assign_to (b Bool.false),
    looping (seq [
      M_TMP_PQ.assign_to (TMP_PQ.borrowed Mut), call POP_PQ "pq_vec_pop" [M_TMP_PQ.moved],
      matchon POP_PQ.toPlace
        (seq [ U_VAR.assign_to ((POP_PQ.field Left).moved), break_n 0 ])
        (seq [
          Y_PQ.assign_to ((POP_PQ.field Right).copied),
          TMP2_PQ.assign_to TMP_PQ.moved, TMP_PQ.assign_to TMP2_PQ.moved,
          M_H_PQ.assign_to (H_PQ.deref.borrowed Mut),
          call INS_PQ "pq_refill_step" [M_H_PQ.moved, X_PQ.copied, Y_PQ.copied, INS_PQ.copied],
          M_H_PQ.assign_to (H_PQ.deref.borrowed Mut), continue_n 0 ]) ]),
    ifthen INS_PQ.copied skip
      (seq [ M_H_PQ.assign_to (H_PQ.deref.borrowed Mut), call U_VAR "pq_vec_push" [M_H_PQ.moved, X_PQ.copied] ]),
    call U_VAR "pq_vec_free" [TMP_PQ.moved], RET_UNIT.assign_to u, ret ]
}

/-- Pushes `x` onto descending min-PQ `h`, maintaining descending sorted order (`DescHeapRel`). -/
def pqPushDecl : LLBC.FunDecl := {
  name := "pq_push", regions := [0], params := [H_PQ.decl, X_PQ.decl],
  locals := [TMP_PQ.decl, M_H_PQ.decl, U_VAR.decl], retVar := RET_UNIT, retTy := .unit,
  body := seq [
    M_H_PQ.assign_to (H_PQ.deref.borrowed Mut), call TMP_PQ "pq_drain_all" [M_H_PQ.moved],
    M_H_PQ.assign_to (H_PQ.deref.borrowed Mut),
    call U_VAR "pq_insert_refill" [M_H_PQ.moved, TMP_PQ.moved, X_PQ.copied],
    RET_UNIT.assign_to u, ret ]
}

private def SI_MUT : TypedVar := Var.of "space_index" (.refMut 0 bucketsTy)
private def SII_POP : TypedVar := Var.of "sii" .int
private def B_PUSH : TypedVar := Var.of "b" .int
private def M_SI : TypedVar := Var.of "m_si" (.refMut 0 bucketsTy)
private def H_REF : TypedVar := Var.of "h_ref" (.refMut 0 intVecTy)

/-- Pops the minimum (tail) element from bucket `space_index[sii]`. -/
def spacePopAtDecl : LLBC.FunDecl := {
  name := "space_pop_at", regions := [0], params := [SI_MUT.decl, SII_POP.decl],
  locals := [M_SI.decl, H_REF.decl, POP_PQ.decl], retVar := RET_UNIT, retTy := .unit,
  body := seq [
    M_SI.assign_to (SI_MUT.deref.borrowed Mut),
    call H_REF "bkt_vec_index_mut" [M_SI.moved, SII_POP.copied],
    call POP_PQ "pq_vec_pop" [H_REF.moved], RET_UNIT.assign_to u, ret ]
}

/-- Pushes gap position `x` into bucket `space_index[b]` via `pq_push`. -/
def spacePushAtDecl : LLBC.FunDecl := {
  name := "space_push_at", regions := [0], params := [SI_MUT.decl, B_PUSH.decl, X_PQ.decl],
  locals := [M_SI.decl, H_REF.decl, U_VAR.decl], retVar := RET_UNIT, retTy := .unit,
  body := seq [
    M_SI.assign_to (SI_MUT.deref.borrowed Mut),
    call H_REF "bkt_vec_index_mut" [M_SI.moved, B_PUSH.copied],
    call U_VAR "pq_push" [H_REF.moved, X_PQ.copied], RET_UNIT.assign_to u, ret ]
}

private def SI_OWN : TypedVar := Var.of "space_index" bucketsTy
private def TMP_SI : TypedVar := Var.of "tmp_si" bucketsTy
private def POP_FREE : TypedVar := Var.of "pop_res" (.sum .unit intVecTy)
private def INNER_FREE : TypedVar := Var.of "inner" intVecTy

/-- Pops and frees every inner `Vec<Int>` buffer, then frees the outer `Vec<Vec<Int>>` buffer. -/
def freeSpaceIndexDecl : LLBC.FunDecl := {
  name := "free_space_index", regions := [], params := [SI_OWN.decl],
  locals := [M_SI.decl, POP_FREE.decl, INNER_FREE.decl, U_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    looping (seq [
      M_SI.assign_to (SI_OWN.borrowed Mut), call POP_FREE "bkt_vec_pop" [M_SI.moved],
      matchon POP_FREE.toPlace
        (seq [ U_VAR.assign_to ((POP_FREE.field Left).moved), break_n 0 ])
        (seq [
          INNER_FREE.assign_to ((POP_FREE.field Right).moved),
          call U_VAR "pq_vec_free" [INNER_FREE.moved], continue_n 0 ]) ]),
    call U_VAR "bkt_vec_free" [SI_OWN.moved], RET_UNIT.assign_to u, ret ]
}

private def EMPTY_H : TypedVar := Var.of "empty_h" intVecTy
private def B_AEB : TypedVar := Var.of "b" .int

def allocEmptyBucketsDecl : LLBC.FunDecl := {
  name := "alloc_empty_buckets", regions := [], params := [],
  locals := [SI_OWN.decl, TMP_SI.decl, M_SI.decl, EMPTY_H.decl, B_AEB.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_BSI, retTy := bucketsTy,
  body := seq [
    call SI_OWN "bkt_vec_new" [], B_AEB.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to ((i 10).le B_AEB.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          call EMPTY_H "pq_vec_new" [], M_SI.assign_to (SI_OWN.borrowed Mut),
          call U_VAR "bkt_vec_push" [M_SI.moved, EMPTY_H.moved],
          TMP_SI.assign_to SI_OWN.moved, SI_OWN.assign_to TMP_SI.moved,
          B_AEB.assign_to (B_AEB.copied.add (i 1)), continue_n 0 ]) ]),
    RET_BSI.assign_to SI_OWN.moved, ret ]
}

private def DISK_SHR : TypedVar := Var.of "disk" (.ref 0 vecItemTy)
private def REF_IG : TypedVar := Var.of "it_ref" (.ref 0 itemTy)
private def DLEN_BSI : TypedVar := Var.of "dlen" .int
private def IDX_BSI : TypedVar := Var.of "idx" .int
private def REM_BSI : TypedVar := Var.of "rem" .int
private def IT_BSI : TypedVar := Var.of "it" itemTy

def buildSpaceStepDecl : LLBC.FunDecl := {
  name := "build_space_step", regions := [0],
  params := [DISK_SHR.decl, SI_OWN.decl, IDX_BSI.decl],
  locals := [TMP_SI.decl, M_SI.decl, REF_IG.decl, REM_BSI.decl, IT_BSI.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_BSI, retTy := bucketsTy,
  body := seq [
    call REF_IG "item_vec_index" [DISK_SHR.moved, IDX_BSI.copied],
    IT_BSI.assign_to (REF_IG.deref.copied),
    call REM_BSI "mod2" [IDX_BSI.copied],
    C_VAR.assign_to (REM_BSI.copied.eq (i 1)),
    ifthen C_VAR.copied
      (seq [
        C_VAR.assign_to (((IT_BSI.field Snd).copied).le (i 0)),
        ifthen C_VAR.copied skip
          (seq [
            M_SI.assign_to (SI_OWN.borrowed Mut),
            call U_VAR "space_push_at" [M_SI.moved, (IT_BSI.field Snd).copied, (IT_BSI.field Fst).copied],
            TMP_SI.assign_to SI_OWN.moved, SI_OWN.assign_to TMP_SI.moved ]) ])
      skip,
    RET_BSI.assign_to SI_OWN.moved, ret ]
}

/-- Allocates 10 empty priority-queue buckets `0..10` and inserts every positive-length
    free-space run (`idx % 2 == 1 && disk[idx].snd > 0`) at bucket `disk[idx].snd`. -/
def buildSpaceIndexDecl : LLBC.FunDecl := {
  name := "build_space_index", regions := [0], params := [DISK_SHR.decl],
  locals := [SI_OWN.decl, DLEN_BSI.decl, IDX_BSI.decl, C_VAR.decl],
  retVar := RET_BSI, retTy := bucketsTy,
  body := seq [
    call DLEN_BSI "item_vec_len" [DISK_SHR.copied],
    call SI_OWN "alloc_empty_buckets" [], IDX_BSI.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to (DLEN_BSI.copied.le IDX_BSI.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          call SI_OWN "build_space_step" [DISK_SHR.copied, SI_OWN.moved, IDX_BSI.copied],
          IDX_BSI.assign_to (IDX_BSI.copied.add (i 1)), continue_n 0 ]) ]),
    RET_BSI.assign_to SI_OWN.moved, ret ]
}

private def SI_FBG : TypedVar := Var.of "space_index" (.ref 0 bucketsTy)
private def BK_SH : TypedVar := Var.of "bk_ref" (.ref 0 intVecTy)
private def NP_SH : TypedVar := Var.of "np_ref" (.ref 0 .int)
private def FLEN_FBG : TypedVar := Var.of "f_len" .int
private def SII_FBG : TypedVar := Var.of "sii" .int
private def BEST_I_FBG : TypedVar := Var.of "best_i" .int
private def K_FBG : TypedVar := Var.of "k" .int
private def BLEN_FBG : TypedVar := Var.of "blen" .int
private def LIDX_FBG : TypedVar := Var.of "last_idx" .int
private def NP_FBG : TypedVar := Var.of "np" .int

def bktLenAtDecl : LLBC.FunDecl := {
  name := "bkt_len_at", regions := [0], params := [SI_FBG.decl, K_FBG.decl],
  locals := [BK_SH.decl], retVar := RET_INT, retTy := .int,
  body := seq [
    call BK_SH "bkt_vec_index" [SI_FBG.moved, K_FBG.copied],
    call RET_INT "pq_vec_len" [BK_SH.moved], ret ]
}

def bktMinAtDecl : LLBC.FunDecl := {
  name := "bkt_min_at", regions := [0], params := [SI_FBG.decl, K_FBG.decl, LIDX_FBG.decl],
  locals := [BK_SH.decl, NP_SH.decl], retVar := RET_INT, retTy := .int,
  body := seq [
    call BK_SH "bkt_vec_index" [SI_FBG.moved, K_FBG.copied],
    call NP_SH "pq_vec_index" [BK_SH.moved, LIDX_FBG.copied],
    RET_INT.assign_to (NP_SH.deref.copied), ret ]
}

def findBestGapDecl : LLBC.FunDecl := {
  name := "find_best_gap", regions := [0], params := [SI_FBG.decl, FLEN_FBG.decl],
  locals := [SII_FBG.decl, BEST_I_FBG.decl, K_FBG.decl, BLEN_FBG.decl, NP_FBG.decl, C_VAR.decl],
  retVar := RET_ITEM, retTy := itemTy,
  body := seq [
    SII_FBG.assign_to (i (-1)), BEST_I_FBG.assign_to (i 0),
    BLEN_FBG.assign_to (i 0), NP_FBG.assign_to (i 0), K_FBG.assign_to FLEN_FBG.moved,
    looping (seq [
      C_VAR.assign_to ((i 10).le K_FBG.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          call BLEN_FBG "bkt_len_at" [SI_FBG.copied, K_FBG.copied],
          C_VAR.assign_to (BLEN_FBG.copied.le (i 0)),
          ifthen C_VAR.copied skip
            (seq [
              BLEN_FBG.assign_to (BLEN_FBG.copied.sub (i 1)),
              call NP_FBG "bkt_min_at" [SI_FBG.copied, K_FBG.copied, BLEN_FBG.copied],
              C_VAR.assign_to (SII_FBG.copied.eq (i (-1))),
              ifthen C_VAR.copied
                (seq [ BEST_I_FBG.assign_to NP_FBG.copied, SII_FBG.assign_to K_FBG.copied ])
                (seq [
                  C_VAR.assign_to (BEST_I_FBG.copied.le NP_FBG.copied),
                  ifthen C_VAR.copied skip
                    (seq [ BEST_I_FBG.assign_to NP_FBG.copied, SII_FBG.assign_to K_FBG.copied ]) ]) ]),
          K_FBG.assign_to (K_FBG.copied.add (i 1)), continue_n 0 ]) ]),
    RET_ITEM.assign_to (p SII_FBG.copied BEST_I_FBG.copied), ret ]
}

private def POS_P2 : TypedVar := Var.of "pos" .int
private def J_P2 : TypedVar := Var.of "j" .int
private def RES_IN_FRC : TypedVar := Var.of "result_in" .int
private def RESULT_P2 : TypedVar := Var.of "result" .int
private def OFF_FRC : TypedVar := Var.of "off" .int
private def TERM_FRC : TypedVar := Var.of "term" .int

def fileRangeChecksumDecl : LLBC.FunDecl := {
  name := "file_range_checksum", regions := [],
  params := [POS_P2.decl, FLEN_FBG.decl, J_P2.decl, RES_IN_FRC.decl],
  locals := [RESULT_P2.decl, OFF_FRC.decl, TERM_FRC.decl, C_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    RESULT_P2.assign_to RES_IN_FRC.copied, OFF_FRC.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to (FLEN_FBG.copied.le OFF_FRC.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          TERM_FRC.assign_to (POS_P2.copied.add OFF_FRC.copied),
          TERM_FRC.assign_to (TERM_FRC.copied.mul J_P2.copied),
          call TERM_FRC "div2" [TERM_FRC.moved],
          RESULT_P2.assign_to (RESULT_P2.copied.add TERM_FRC.moved),
          OFF_FRC.assign_to (OFF_FRC.copied.add (i 1)), continue_n 0 ]) ]),
    RET_INT.assign_to RESULT_P2.copied, ret ]
}

private def stepOutTy : LLBC.Ty := .pair bucketsTy itemTy
private def R_SI_P2 : TypedVar := Var.of "r_si" (.ref 0 bucketsTy)
private def F_P2 : TypedVar := Var.of "f" itemTy
private def GAP_P2 : TypedVar := Var.of "gap" itemTy
private def NEW_LEN_P2 : TypedVar := Var.of "new_len" .int
private def NEW_POS_P2 : TypedVar := Var.of "new_pos" .int
private def RET_STEP_PS : TypedVar := Var.of "ret" stepOutTy

def part2StepDecl : LLBC.FunDecl := {
  name := "part2_step", regions := [0], params := [DISK_SHR.decl, SI_OWN.decl, J_P2.decl],
  locals := [TMP_SI.decl, M_SI.decl, R_SI_P2.decl, REF_IG.decl, F_P2.decl, GAP_P2.decl,
             NEW_LEN_P2.decl, NEW_POS_P2.decl, POS_P2.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_STEP_PS, retTy := stepOutTy,
  body := seq [
    call REF_IG "item_vec_index" [DISK_SHR.moved, J_P2.copied],
    F_P2.assign_to (REF_IG.deref.copied),
    R_SI_P2.assign_to (SI_OWN.borrowed Shr),
    call GAP_P2 "find_best_gap" [R_SI_P2.moved, (F_P2.field Snd).copied],
    TMP_SI.assign_to SI_OWN.moved, SI_OWN.assign_to TMP_SI.moved,
    C_VAR.assign_to (((GAP_P2.field Fst).copied).eq (i (-1))),
    ifthen C_VAR.copied
      (POS_P2.assign_to ((F_P2.field Fst).copied))
      (seq [
        C_VAR.assign_to (((F_P2.field Fst).copied).le ((GAP_P2.field Snd).copied)),
        ifthen C_VAR.copied
          (POS_P2.assign_to ((F_P2.field Fst).copied))
          (seq [
            M_SI.assign_to (SI_OWN.borrowed Mut),
            call U_VAR "space_pop_at" [M_SI.moved, (GAP_P2.field Fst).copied],
            TMP_SI.assign_to SI_OWN.moved, SI_OWN.assign_to TMP_SI.moved,
            NEW_LEN_P2.assign_to (((GAP_P2.field Fst).copied).sub ((F_P2.field Snd).copied)),
            POS_P2.assign_to ((GAP_P2.field Snd).copied),
            C_VAR.assign_to (NEW_LEN_P2.copied.le (i 0)),
            ifthen C_VAR.copied skip
              (seq [
                NEW_POS_P2.assign_to (POS_P2.copied.add ((F_P2.field Snd).copied)),
                M_SI.assign_to (SI_OWN.borrowed Mut),
                call U_VAR "space_push_at" [M_SI.moved, NEW_LEN_P2.copied, NEW_POS_P2.copied],
                TMP_SI.assign_to SI_OWN.moved, SI_OWN.assign_to TMP_SI.moved ]) ]) ]),
    F_P2.assign_to (p POS_P2.copied ((F_P2.field Snd).copied)),
    RET_STEP_PS.assign_to (p SI_OWN.moved F_P2.moved), ret ]
}

private def DISK_OWN : TypedVar := Var.of "disk" vecItemTy
private def TMP_DISK : TypedVar := Var.of "tmp_disk" vecItemTy
private def R_DISK : TypedVar := Var.of "r_disk" (.ref 0 vecItemTy)
private def STEP_P2 : TypedVar := Var.of "step_res" stepOutTy

/-- Imperative translation of `fn part2(disk: Vec<Item>, mut space_index: ...) -> usize`
    from `adventofcode-rust/2024/day09/src/main.rs:40-83`, freeing `disk` and `space_index`. -/
def part2Decl : LLBC.FunDecl := {
  name := "part2", regions := [], params := [DISK_OWN.decl, SI_OWN.decl],
  locals := [TMP_DISK.decl, R_DISK.decl, STEP_P2.decl, F_P2.decl, RESULT_P2.decl,
             J_P2.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    RESULT_P2.assign_to (i 0),
    R_DISK.assign_to (DISK_OWN.borrowed Shr), call J_P2 "item_vec_len" [R_DISK.moved],
    J_P2.assign_to (J_P2.copied.sub (i 1)),
    TMP_DISK.assign_to DISK_OWN.moved, DISK_OWN.assign_to TMP_DISK.moved,
    looping (seq [
      C_VAR.assign_to (J_P2.copied.le (i 0)),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          R_DISK.assign_to (DISK_OWN.borrowed Shr),
          call STEP_P2 "part2_step" [R_DISK.moved, SI_OWN.moved, J_P2.copied],
          TMP_DISK.assign_to DISK_OWN.moved, DISK_OWN.assign_to TMP_DISK.moved,
          SI_OWN.assign_to ((STEP_P2.field Fst).moved), F_P2.assign_to ((STEP_P2.field Snd).copied),
          call RESULT_P2 "file_range_checksum"
            [(F_P2.field Fst).copied, (F_P2.field Snd).copied, J_P2.copied, RESULT_P2.copied],
          J_P2.assign_to (J_P2.copied.sub (i 2)), continue_n 0 ]) ]),
    call U_VAR "item_vec_free" [DISK_OWN.moved], call U_VAR "free_space_index" [SI_OWN.moved],
    RET_INT.assign_to RESULT_P2.copied, ret ]
}

private def DISK_PR : TypedVar := Var.of "disk" (.refMut 0 vecItemTy)
private def M_DISK : TypedVar := Var.of "m_disk" (.refMut 0 vecItemTy)
private def D1_PR : TypedVar := Var.of "d1" .int
private def D2_PR : TypedVar := Var.of "d2" .int
private def D3_PR : TypedVar := Var.of "d3" .int
private def D4_PR : TypedVar := Var.of "d4" .int

def pushRunDecl : LLBC.FunDecl := {
  name := "push_run", regions := [0], params := [DISK_PR.decl, POS_P2.decl, D1_PR.decl],
  locals := [M_DISK.decl, IT_BSI.decl, U_VAR.decl], retVar := RET_INT, retTy := .int,
  body := seq [
    M_DISK.assign_to (DISK_PR.deref.borrowed Mut), IT_BSI.assign_to (p POS_P2.copied D1_PR.copied),
    call U_VAR "item_vec_push" [M_DISK.moved, IT_BSI.moved],
    RET_INT.assign_to (POS_P2.copied.add D1_PR.copied), ret ]
}

def pushRun4Decl : LLBC.FunDecl := {
  name := "push_run4", regions := [0],
  params := [DISK_PR.decl, POS_P2.decl, D1_PR.decl, D2_PR.decl, D3_PR.decl, D4_PR.decl],
  locals := [M_DISK.decl], retVar := RET_INT, retTy := .int,
  body := seq [
    M_DISK.assign_to (DISK_PR.deref.borrowed Mut), call RET_INT "push_run" [M_DISK.moved, POS_P2.copied, D1_PR.copied],
    M_DISK.assign_to (DISK_PR.deref.borrowed Mut), call RET_INT "push_run" [M_DISK.moved, RET_INT.copied, D2_PR.copied],
    M_DISK.assign_to (DISK_PR.deref.borrowed Mut), call RET_INT "push_run" [M_DISK.moved, RET_INT.copied, D3_PR.copied],
    M_DISK.assign_to (DISK_PR.deref.borrowed Mut), call RET_INT "push_run" [M_DISK.moved, RET_INT.copied, D4_PR.copied],
    ret ]
}

private def SI_M : TypedVar := Var.of "si" bucketsTy
private def ANS_M : TypedVar := Var.of "ans" .int

/-- Entry point constructing `exampleDisk2024Day09` (`"2333133121414131402"`, 19 runs),
    building the 10-bucket min-PQ space index, running `part2` (freeing all heap buffers),
    and asserting `ans == 2858`. -/
def mainDecl : LLBC.FunDecl := {
  name := "main", regions := [], params := [],
  locals := [DISK_OWN.decl, TMP_DISK.decl, M_DISK.decl, R_DISK.decl,
             POS_P2.decl, SI_M.decl, ANS_M.decl, C_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    call DISK_OWN "item_vec_new" [],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run4" [M_DISK.moved, i 0, i 2, i 3, i 3, i 3],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run4" [M_DISK.moved, POS_P2.copied, i 1, i 3, i 3, i 1],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run4" [M_DISK.moved, POS_P2.copied, i 2, i 1, i 4, i 1],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run4" [M_DISK.moved, POS_P2.copied, i 4, i 1, i 3, i 1],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run" [M_DISK.moved, POS_P2.copied, i 4],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run" [M_DISK.moved, POS_P2.copied, i 0],
    M_DISK.assign_to (DISK_OWN.borrowed Mut), call POS_P2 "push_run" [M_DISK.moved, POS_P2.copied, i 2],
    TMP_DISK.assign_to DISK_OWN.moved, DISK_OWN.assign_to TMP_DISK.moved,
    R_DISK.assign_to (DISK_OWN.borrowed Shr), call SI_M "build_space_index" [R_DISK.moved],
    TMP_DISK.assign_to DISK_OWN.moved, DISK_OWN.assign_to TMP_DISK.moved,
    call ANS_M "part2" [DISK_OWN.moved, SI_M.moved],
    C_VAR.assign_to (ANS_M.copied.eq (i 2858)),
    assert_ C_VAR.copied, RET_UNIT.assign_to u, ret ]
}

def safeFuns : LLBC.Prog :=
  Aoc.IntArith.intArithDecls ++
    [pqDrainAllDecl, pqRefillStepDecl, pqInsertRefillDecl, pqPushDecl,
     spacePopAtDecl, spacePushAtDecl, freeSpaceIndexDecl,
     allocEmptyBucketsDecl, buildSpaceStepDecl, buildSpaceIndexDecl,
     bktLenAtDecl, bktMinAtDecl, findBestGapDecl, fileRangeChecksumDecl,
     part2StepDecl, part2Decl, pushRunDecl, pushRun4Decl, mainDecl]

def symExternStubs : LLBCSharp.Prog :=
  [ (VecLib.vecNewSigOf itemTy "item_vec_new").toSymbolicStub, (VecLib.vecLenSigOf itemTy "item_vec_len").toSymbolicStub,
    (VecLib.vecPushSigOf itemTy "item_vec_push").toSymbolicStub, (VecLib.vecPopSigOf itemTy "item_vec_pop").toSymbolicStub,
    (VecLib.vecIndexSigOf itemTy "item_vec_index").toSymbolicStub, (VecLib.vecIndexMutSigOf itemTy "item_vec_index_mut").toSymbolicStub,
    (VecLib.vecFreeSigOf itemTy "item_vec_free").toSymbolicStub, (VecLib.vecNewSigOf .int "pq_vec_new").toSymbolicStub,
    (VecLib.vecLenSigOf .int "pq_vec_len").toSymbolicStub, (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub,
    (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub, (VecLib.vecIndexSigOf .int "pq_vec_index").toSymbolicStub,
    (VecLib.vecIndexMutSigOf .int "pq_vec_index_mut").toSymbolicStub, (VecLib.vecFreeSigOf .int "pq_vec_free").toSymbolicStub,
    (VecLib.vecNewSigOf intVecTy "bkt_vec_new").toSymbolicStub, (VecLib.vecLenSigOf intVecTy "bkt_vec_len").toSymbolicStub,
    (VecLib.vecPushSigOf intVecTy "bkt_vec_push").toSymbolicStub, (VecLib.vecPopSigOf intVecTy "bkt_vec_pop").toSymbolicStub,
    (VecLib.vecIndexSigOf intVecTy "bkt_vec_index").toSymbolicStub, (VecLib.vecIndexMutSigOf intVecTy "bkt_vec_index_mut").toSymbolicStub,
    (VecLib.vecFreeSigOf intVecTy "bkt_vec_free").toSymbolicStub ]

def symProg : LLBCSharp.Prog := LLBCSharp.toSymbolicProg safeFuns ++ symExternStubs

@[reducible] private def noExtUnw : LLBCSharp.FunName → Bool := fun _ => Bool.false
@[reducible] private def extMayUnw : LLBCSharp.FunName → Bool := fun nm =>
  nm == "item_vec_index" || nm == "pq_vec_index" || nm == "bkt_vec_index" || nm == "bkt_vec_index_mut" ||
  nm == "int_div_mod" || nm == "div2" || nm == "mod2" || nm == "space_pop_at" || nm == "space_push_at" ||
  nm == "bkt_len_at" || nm == "bkt_min_at" || nm == "build_space_step" || nm == "build_space_index" ||
  nm == "find_best_gap" || nm == "file_range_checksum" || nm == "part2_step" || nm == "part2"

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("pq_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .int "pq_vec_new").toSymbolicStub pqVecNewFn),
      ("pq_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub pqVecPushFn),
      ("pq_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub pqVecPopFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl pqDrainAllDecl, (VecLib.vecNewSigOf .int "pq_vec_new").toSymbolicStub,
    (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub, (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl pqDrainAllDecl)

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("pq_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub pqVecPushFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl pqRefillStepDecl, (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl pqRefillStepDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("pq_refill_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqRefillStepDecl) pq_refill_step),
      ("pq_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub pqVecPushFn),
      ("pq_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub pqVecPopFn),
      ("pq_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .int "pq_vec_free").toSymbolicStub pqVecFreeFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl pqInsertRefillDecl, LLBCSharp.toSymbolicFunDecl pqRefillStepDecl,
    (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub, (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub,
    (VecLib.vecFreeSigOf .int "pq_vec_free").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl pqInsertRefillDecl)

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("pq_drain_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqDrainAllDecl) pq_drain_all),
      ("pq_insert_refill", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqInsertRefillDecl) pq_insert_refill) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl pqPushDecl, LLBCSharp.toSymbolicFunDecl pqDrainAllDecl, LLBCSharp.toSymbolicFunDecl pqInsertRefillDecl ]
  (LLBCSharp.toSymbolicFunDecl pqPushDecl)

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf intVecTy "bkt_vec_index_mut").toSymbolicStub bktVecIndexMutFn),
      ("pq_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub pqVecPopFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl spacePopAtDecl, (VecLib.vecIndexMutSigOf intVecTy "bkt_vec_index_mut").toSymbolicStub,
    (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl spacePopAtDecl)

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf intVecTy "bkt_vec_index_mut").toSymbolicStub bktVecIndexMutFn),
      ("pq_push", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqPushDecl) pq_push) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl spacePushAtDecl, (VecLib.vecIndexMutSigOf intVecTy "bkt_vec_index_mut").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl pqPushDecl ]
  (LLBCSharp.toSymbolicFunDecl spacePushAtDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf intVecTy "bkt_vec_pop").toSymbolicStub bktVecPopFn),
      ("pq_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .int "pq_vec_free").toSymbolicStub pqVecFreeFn),
      ("bkt_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf intVecTy "bkt_vec_free").toSymbolicStub bktVecFreeFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl freeSpaceIndexDecl, (VecLib.vecPopSigOf intVecTy "bkt_vec_pop").toSymbolicStub,
    (VecLib.vecFreeSigOf .int "pq_vec_free").toSymbolicStub, (VecLib.vecFreeSigOf intVecTy "bkt_vec_free").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl freeSpaceIndexDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf intVecTy "bkt_vec_new").toSymbolicStub bktVecNewFn),
      ("pq_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .int "pq_vec_new").toSymbolicStub pqVecNewFn),
      ("bkt_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf intVecTy "bkt_vec_push").toSymbolicStub bktVecPushFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl allocEmptyBucketsDecl, (VecLib.vecNewSigOf intVecTy "bkt_vec_new").toSymbolicStub,
    (VecLib.vecNewSigOf .int "pq_vec_new").toSymbolicStub, (VecLib.vecPushSigOf intVecTy "bkt_vec_push").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl allocEmptyBucketsDecl)

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("item_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf itemTy "item_vec_index").toSymbolicStub itemVecIndexFn),
      ("mod2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.mod2Decl) Aoc.IntArith.mod2),
      ("space_push_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl spacePushAtDecl) space_push_at) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl buildSpaceStepDecl, (VecLib.vecIndexSigOf itemTy "item_vec_index").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.mod2Decl, LLBCSharp.toSymbolicFunDecl spacePushAtDecl ]
  (LLBCSharp.toSymbolicFunDecl buildSpaceStepDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("alloc_empty_buckets", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl allocEmptyBucketsDecl) alloc_empty_buckets),
      ("item_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf itemTy "item_vec_len").toSymbolicStub itemVecLenFn),
      ("build_space_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl buildSpaceStepDecl) build_space_step) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl buildSpaceIndexDecl, LLBCSharp.toSymbolicFunDecl allocEmptyBucketsDecl,
    (VecLib.vecLenSigOf itemTy "item_vec_len").toSymbolicStub, LLBCSharp.toSymbolicFunDecl buildSpaceStepDecl ]
  (LLBCSharp.toSymbolicFunDecl buildSpaceIndexDecl)

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf intVecTy "bkt_vec_index").toSymbolicStub bktVecIndexFn),
      ("pq_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf .int "pq_vec_len").toSymbolicStub pqVecLenFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl bktLenAtDecl, (VecLib.vecIndexSigOf intVecTy "bkt_vec_index").toSymbolicStub,
    (VecLib.vecLenSigOf .int "pq_vec_len").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl bktLenAtDecl)

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf intVecTy "bkt_vec_index").toSymbolicStub bktVecIndexFn),
      ("pq_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf .int "pq_vec_index").toSymbolicStub pqVecIndexFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl bktMinAtDecl, (VecLib.vecIndexSigOf intVecTy "bkt_vec_index").toSymbolicStub,
    (VecLib.vecIndexSigOf .int "pq_vec_index").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl bktMinAtDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_len_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktLenAtDecl) bkt_len_at),
      ("bkt_min_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktMinAtDecl) bkt_min_at) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl findBestGapDecl, LLBCSharp.toSymbolicFunDecl bktLenAtDecl, LLBCSharp.toSymbolicFunDecl bktMinAtDecl ]
  (LLBCSharp.toSymbolicFunDecl findBestGapDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("div2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl) Aoc.IntArith.div2) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl fileRangeChecksumDecl, LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl ]
  (LLBCSharp.toSymbolicFunDecl fileRangeChecksumDecl)

#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("item_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf itemTy "item_vec_index").toSymbolicStub itemVecIndexFn),
      ("find_best_gap", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl findBestGapDecl) find_best_gap),
      ("space_pop_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl spacePopAtDecl) space_pop_at),
      ("space_push_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl spacePushAtDecl) space_push_at) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl part2StepDecl, (VecLib.vecIndexSigOf itemTy "item_vec_index").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl findBestGapDecl, LLBCSharp.toSymbolicFunDecl spacePopAtDecl, LLBCSharp.toSymbolicFunDecl spacePushAtDecl ]
  (LLBCSharp.toSymbolicFunDecl part2StepDecl)

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("item_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf itemTy "item_vec_len").toSymbolicStub itemVecLenFn),
      ("item_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf itemTy "item_vec_free").toSymbolicStub itemVecFreeFn),
      ("part2_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2StepDecl) part2_step),
      ("file_range_checksum", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fileRangeChecksumDecl) file_range_checksum),
      ("free_space_index", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl freeSpaceIndexDecl) free_space_index) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl part2Decl, (VecLib.vecLenSigOf itemTy "item_vec_len").toSymbolicStub,
    (VecLib.vecFreeSigOf itemTy "item_vec_free").toSymbolicStub, LLBCSharp.toSymbolicFunDecl part2StepDecl,
    LLBCSharp.toSymbolicFunDecl fileRangeChecksumDecl, LLBCSharp.toSymbolicFunDecl freeSpaceIndexDecl ]
  (LLBCSharp.toSymbolicFunDecl part2Decl)

#compile_llbc (eff := EmptyE) (fuel := 30) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("item_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf itemTy "item_vec_push").toSymbolicStub itemVecPushFn) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl pushRunDecl, (VecLib.vecPushSigOf itemTy "item_vec_push").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl pushRunDecl)

#compile_llbc (eff := EmptyE) (fuel := 40) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("push_run", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRunDecl) push_run) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl pushRun4Decl, LLBCSharp.toSymbolicFunDecl pushRunDecl ]
  (LLBCSharp.toSymbolicFunDecl pushRun4Decl)

#compile_llbc (eff := EmptyE) (fuel := 50) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("item_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf itemTy "item_vec_new").toSymbolicStub itemVecNewFn),
      ("push_run", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRunDecl) push_run),
      ("push_run4", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRun4Decl) push_run4),
      ("build_space_index", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl buildSpaceIndexDecl) build_space_index),
      ("part2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2Decl) part2) ] fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl mainDecl, (VecLib.vecNewSigOf itemTy "item_vec_new").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl pushRunDecl, LLBCSharp.toSymbolicFunDecl pushRun4Decl,
    LLBCSharp.toSymbolicFunDecl buildSpaceIndexDecl, LLBCSharp.toSymbolicFunDecl part2Decl ]
  (LLBCSharp.toSymbolicFunDecl mainDecl)

end Declarations

/-! ## Section 3: Universal `wpPure` Correctness & Panic-Freedom (`wp_build_space_index` & `wp_part2`) -/

section WPSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private theorem wpPure_later_intro {R : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]; imodintro; inext; exact h

private theorem wpPure_wand {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R}
    {Φ₁ Φ₂ : R → IProp GF} (ht : ⊢ wpPure ⊤ t Φ₁) (hΦ : ⊢ ∀ x, Φ₁ x -∗ Φ₂ x) :
    ⊢ wpPure ⊤ t Φ₂ := by
  dsimp only [wpPure, ITree.Iris.wp] at ht ⊢
  iapply (wpWith_wand (Φ₁ := Φ₁))
  · exact hΦ
  · exact ht

private theorem wpPure_catchUnwind_apply {α : Type}
    (t : ITree (BaseE ⊕ₑ EmptyE) α) (Q : α → Prop)
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (Φ : α ⊕ PUnit → IProp GF) (hΦ : ⊢ ∀ x, ⌜Q x⌝ -∗ Φ (.inl x)) :
    ⊢ wpPure ⊤ t.catchUnwind Φ := by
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

theorem itemVecIndexFn_ok {xs : List Item} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    itemVecIndexFn (xs, idx) = .ret ((xs[idx.toNat]'hlt).1, (xs[idx.toNat]'hlt).2) := by
  simp [itemVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem pqVecIndexFn_ok {xs : List Int} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    pqVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [pqVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem bktVecIndexFn_ok {xs : List (List Int)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    bktVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [bktVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem bktVecIndexMutFn_ok {xs : List (List Int)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    bktVecIndexMutFn (xs, idx) =
      .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [bktVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

/-! ### Priority-Queue `pq_push`, `space_pop_at`, `space_push_at`, & `free_space_index` Specs -/

private theorem pq_split_ge_lt_unique {X : Int} :
    ∀ (u₁ v₁ u₂ v₂ : List Int), u₁ ++ v₁ = u₂ ++ v₂ →
      (∀ z ∈ u₁, X ≤ z) → (∀ z ∈ v₁, z < X) → (∀ z ∈ u₂, X ≤ z) → (∀ z ∈ v₂, z < X) →
      u₁ = u₂ ∧ v₁ = v₂
  | [], v₁, [], v₂, heq, _, _, _, _ => ⟨rfl, heq⟩
  | [], v₁, b :: u₂, v₂, heq, _, hv1, hu2, _ => by
    simp only [List.nil_append, List.cons_append] at heq; subst heq
    exact absurd (hv1 b List.mem_cons_self) (Int.not_lt.mpr (hu2 b List.mem_cons_self))
  | a :: u₁, v₁, [], v₂, heq, hu1, _, _, hv2 => by
    simp only [List.cons_append, List.nil_append] at heq; subst heq
    exact absurd (hv2 a List.mem_cons_self) (Int.not_lt.mpr (hu1 a List.mem_cons_self))
  | a :: u₁, v₁, b :: u₂, v₂, heq, hu1, hv1, hu2, hv2 => by
    simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htl⟩
    have ih := pq_split_ge_lt_unique u₁ v₁ u₂ v₂ htl
      (fun z hz => hu1 z (List.mem_cons_of_mem a hz)) hv1
      (fun z hz => hu2 z (List.mem_cons_of_mem a hz)) hv2
    exact ⟨congrArg (a :: ·) ih.1, ih.2⟩

private theorem pq_insertAscNat_rev_map_split (x : Nat) (asc : List Nat)
    (hpw : List.Pairwise (· ≤ ·) asc) :
    ∃ u v : List Int, (insertAscNat x asc).reverse.map Int.ofNat = u ++ [Int.ofNat x] ++ v ∧
      u ++ v = asc.reverse.map Int.ofNat ∧
      (∀ z ∈ u, Int.ofNat x ≤ z) ∧ (∀ z ∈ v, z < Int.ofNat x) := by
  induction asc with
  | nil => refine ⟨[], [], rfl, rfl, ?_, ?_⟩ <;> (intro _ h; cases h)
  | cons y ys ih =>
    have hpw_cons := List.pairwise_cons.mp hpw; simp only [insertAscNat]
    by_cases hlt : y < x
    · simp only [hlt, ↓reduceIte, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rcases ih hpw_cons.2 with ⟨u, v, hins, huv, hu_ge, hv_lt⟩
      refine ⟨u, v ++ [Int.ofNat y], by rw [hins]; simp [List.append_assoc],
        by rw [← List.append_assoc, huv], hu_ge, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hzv | hzy
      · exact hv_lt z hzv
      · simp only [List.mem_singleton] at hzy; subst z; simp only [Int.ofNat_eq_natCast]; omega
    · simp only [hlt, ↓reduceIte]
      refine ⟨(y :: ys).reverse.map Int.ofNat, [],
        by rw [List.reverse_cons, List.map_append]; simp, List.append_nil _, ?_, by intro _ h; cases h⟩
      intro z hz; rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩; rw [List.mem_reverse] at hw
      rcases List.mem_cons.mp hw with rfl | hw_ys
      · simp only [Int.ofNat_eq_natCast]; omega
      · have := hpw_cons.1 w hw_ys; simp only [Int.ofNat_eq_natCast]; omega

private theorem pq_descHeapRel_of_split {x : Nat} {asc : List Nat} {u v : List Int}
    (hpw : List.Pairwise (· ≤ ·) asc) (huv : u ++ v = asc.reverse.map Int.ofNat)
    (hu : ∀ z ∈ u, Int.ofNat x ≤ z) (hv : ∀ z ∈ v, z < Int.ofNat x) :
    DescHeapRel (u ++ [Int.ofNat x] ++ v) (insertAscNat x asc) := by
  rcases pq_insertAscNat_rev_map_split x asc hpw with ⟨u₂, v₂, hins, huv₂, hu₂, hv₂⟩
  have huniq := pq_split_ge_lt_unique u v u₂ v₂ (huv.trans huv₂.symm) hu hv hu₂ hv₂
  exact ⟨by rw [hins, ← huniq.1, ← huniq.2], insertAscNat_pairwise_le x asc hpw⟩

theorem wp_pq_drain_all (h₀ : List Int) :
    ⊢@{IProp GF} wpPure ⊤ (pq_drain_all h₀)
      (fun (tmp, back) => iprop(⌜tmp = h₀.reverse ∧ back () = .ret []⌝)) := by
  unfold pq_drain_all
  dsimp only [pqVecNewFn, pqVecPushFn, VecLib.tyModel, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; erw [ITree.bind_ret]; wp_bind
  refine wpPure_wand (Φ₁ := fun out =>
    iprop(⌜out.1.2.2.1 = h₀.reverse ∧ (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.2.1 ++ a.1.1.reverse = h₀.reverse ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hrev, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.1 = []
      · simp only [pqVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil, List.reverse_nil, List.append_nil] at hrev
        exact ⟨hrev, fun z => by try dsimp only; rw [hback z], rfl⟩
      · simp only [pqVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
        imodintro; inext; ipureintro
        refine ⟨?_, fun z => by try dsimp only; rw [hback z]⟩
        have hdecomp : a.1.1 = a.1.1.dropLast ++ [a.1.1.getLast hnil] :=
          (List.dropLast_concat_getLast hnil).symm
        have hrev_cur : a.1.1.reverse = [a.1.1.getLast hnil] ++ a.1.1.dropLast.reverse := by
          have h := congrArg List.reverse hdecomp; simpa using h
        rw [List.append_assoc, ← hrev_cur]; exact hrev
    · ipureintro; exact ⟨List.nil_append h₀.reverse, fun _ => rfl⟩
  · iintro %out ⟨%htmp, %hback, %hback1⟩
    rcases out with ⟨⟨_, _, bClean, _⟩, back, back_1⟩; dsimp only at htmp hback hback1 ⊢
    rw [hback1]; simp_binds; erw [wpPure_ret]
    imodintro; ipureintro; refine ⟨htmp, ?_⟩; rw [hback []]

private def RefillLoopInv (asc : List Nat) (x : Nat) (h : List Int) (ins : Bool) (tmp : List Int) : Prop :=
  List.Pairwise (· ≤ ·) asc ∧ List.Pairwise (· ≤ ·) tmp ∧
  if ins = true then
    ∃ u v₁ : List Int,
      h = u ++ [Int.ofNat x] ++ v₁ ∧ u ++ v₁ ++ tmp.reverse = asc.reverse.map Int.ofNat ∧
      (∀ z ∈ u, Int.ofNat x ≤ z) ∧ (∀ z ∈ v₁, z < Int.ofNat x) ∧ (∀ z ∈ tmp, z < Int.ofNat x)
  else
    h ++ tmp.reverse = asc.reverse.map Int.ofNat ∧ (∀ z ∈ h, Int.ofNat x ≤ z)

private theorem refillLoopInv_init {h₀ : List Int} {asc : List Nat}
    (hr : DescHeapRel h₀ asc) (x : Nat) : RefillLoopInv asc x [] false h₀.reverse := by
  have htmp_eq : h₀.reverse = asc.map Int.ofNat := by rw [hr.1, ← List.map_reverse, List.reverse_reverse]
  have htmp_pw : List.Pairwise (· ≤ ·) h₀.reverse := by
    rw [htmp_eq, List.pairwise_map]; exact hr.2.imp fun hle => Int.ofNat_le.mpr hle
  refine ⟨hr.2, htmp_pw, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨by rw [List.nil_append, List.reverse_reverse, hr.1], by intro _ hm; cases hm⟩

private theorem wp_pq_refill_step (h : List Int) (x y : Int) (ins : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (pq_refill_step (h, x, y, ins))
      (fun (res, back) => iprop(⌜
        if ins = true then res = true ∧ back () = .ret (h ++ [y])
        else if x ≤ y then res = false ∧ back () = .ret (h ++ [y])
        else res = true ∧ back () = .ret (h ++ [x] ++ [y])⌝)) := by
  unfold pq_refill_step
  dsimp only [pqVecPushFn, VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  cases ins with
  | true =>
    simp only [↓reduceIte]; apply wpPure_later_intro
    simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hle : x ≤ y
    · simp only [hle, ↓reduceIte]; apply wpPure_later_intro
      simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨rfl, rfl⟩
    · simp only [hle, ↓reduceIte]; apply wpPure_later_intro; simp_binds
      apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
      imodintro; ipureintro; exact ⟨rfl, rfl⟩

theorem wp_pq_insert_refill {h₀ : List Int} {asc : List Nat} {x : Int}
    (hr : DescHeapRel h₀ asc) (hx : 0 ≤ x) :
    ⊢@{IProp GF} wpPure ⊤ (pq_insert_refill ([], h₀.reverse, x))
      (fun (_, back) => iprop(∃ h', ⌜back () = .ret h' ∧ DescHeapRel h' (insertAscNat x.toNat asc)⌝)) := by
  have hx_eq : x = Int.ofNat x.toNat := by simp [Int.toNat_of_nonneg hx]
  unfold pq_insert_refill
  dsimp only [pqVecPushFn, pqVecFreeFn, VecLib.tyModel, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_bind
  refine wpPure_wand (Φ₁ := fun out =>
    iprop(⌜RefillLoopInv asc x.toNat out.1.1 out.1.2.1 [] ∧
      out.1.2.2.2.2.2.1 = x ∧ out.1.2.2.2.2.2.2.1 = out.1.1 ∧
      (∀ z, out.2.1 z = .ret z) ∧ out.2.2 () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜RefillLoopInv asc x.toNat a.1.1 a.1.2.1 a.1.2.2.1 ∧
        a.1.2.2.2.1 = x ∧ a.1.2.2.2.2.1 = a.1.1 ∧ ∀ z, a.2 z = .ret z⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hinv, %hxa, %hdupa, %hback⟩; apply wpPure_later_intro
      by_cases hnil : a.1.2.2.1 = []
      · simp only [pqVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rw [hnil] at hinv
        exact ⟨hinv, hxa, hdupa, fun z => by try dsimp only; rw [hback z], rfl⟩
      · simp only [pqVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro
        let y := a.1.2.2.1.getLast hnil
        let tmp' := a.1.2.2.1.dropLast
        have htmp_decomp : a.1.2.2.1 = tmp' ++ [y] := (List.dropLast_concat_getLast hnil).symm
        have htmp_rev : a.1.2.2.1.reverse = y :: tmp'.reverse := by rw [htmp_decomp, List.reverse_append]; rfl
        rcases hinv with ⟨hpw, htmp_pw, hcases⟩
        rw [htmp_decomp, List.pairwise_append] at htmp_pw; rcases htmp_pw with ⟨htmp'_pw, _, hy_max⟩
        wp_bind
        refine wpPure_wand (wp_pq_refill_step a.1.1 a.1.2.2.2.1 y a.1.2.1) ?_
        iintro %step %hstep; rcases step with ⟨res, back_s⟩; dsimp only at hstep ⊢
        cases hins : a.1.2.1 with
        | true =>
          rw [hins] at hcases hstep; simp only [↓reduceIte] at hcases hstep
          rcases hcases with ⟨u, v₁, hh_eq, huv, hu_ge, hv₁_lt, htmp_lt⟩
          rcases hstep with ⟨rfl, hb_s⟩
          rw [hb_s]; simp_binds; erw [wpPure_ret]
          imodintro; inext; ipureintro
          have hy_lt : y < Int.ofNat x.toNat := htmp_lt y (by rw [htmp_decomp]; simp)
          refine ⟨⟨hpw, htmp'_pw, ?_⟩, hxa, rfl, fun z => by rw [hback z]⟩
          simp only [↓reduceIte]
          refine ⟨u, v₁ ++ [y], by rw [hh_eq]; simp [List.append_assoc],
            by rw [htmp_rev] at huv; simpa [List.append_assoc] using huv, hu_ge, ?_,
            fun z hz => htmp_lt z (by rw [htmp_decomp]; exact List.mem_append_left _ hz)⟩
          intro z hz; rcases List.mem_append.mp hz with hzv | hzy
          · exact hv₁_lt z hzv
          · simp only [List.mem_singleton] at hzy; subst z; exact hy_lt
        | false =>
          rw [hins] at hcases hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hcases hstep
          rcases hcases with ⟨huv, hu_ge⟩
          by_cases hle : a.1.2.2.2.1 ≤ y
          · simp only [hle, ↓reduceIte] at hstep; rcases hstep with ⟨rfl, hb_s⟩
            rw [hb_s]; simp_binds; erw [wpPure_ret]
            imodintro; inext; ipureintro
            refine ⟨⟨hpw, htmp'_pw, ?_⟩, hxa, rfl, fun z => by rw [hback z]⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [htmp_rev] at huv; simpa [List.append_assoc] using huv, fun z hz => ?_⟩
            rcases List.mem_append.mp hz with hzh | hzy
            · exact hu_ge z hzh
            · simp only [List.mem_singleton] at hzy; subst z; rw [← hx_eq, ← hxa]; exact hle
          · simp only [hle, ↓reduceIte] at hstep; rcases hstep with ⟨rfl, hb_s⟩
            rw [hb_s]; simp_binds; erw [wpPure_ret]
            imodintro; inext; ipureintro
            have hy_lt : y < Int.ofNat x.toNat := by rw [← hx_eq, ← hxa]; omega
            refine ⟨⟨hpw, htmp'_pw, ?_⟩, hxa, rfl, fun z => by rw [hback z]⟩
            simp only [↓reduceIte]
            refine ⟨a.1.1, [y], by rw [hxa, ← hx_eq],
              by rw [htmp_rev] at huv; simpa [List.append_assoc] using huv, hu_ge,
              fun z hz => by simp only [List.mem_singleton] at hz; subst z; exact hy_lt,
              fun z hz => by have hzy := hy_max z hz y List.mem_cons_self; omega⟩
    · ipureintro; exact ⟨refillLoopInv_init hr x.toNat, rfl, rfl, fun _ => rfl⟩
  · iintro %out ⟨%hinv, %hx_out, %hdup_out, %hback, %hback1⟩
    rcases out with ⟨⟨bClean, bClean_1, _, _, _, bClean_2, bClean_3, _⟩, back, back_1⟩
    dsimp only at hinv hx_out hdup_out hback hback1 ⊢; rcases hinv with ⟨hpw, _, hcases⟩
    cases bClean_1 with
    | true =>
      simp only [↓reduceIte] at hcases ⊢
      rcases hcases with ⟨u, v₁, hh_eq, huv, hu_ge, hv₁_lt, _⟩
      rw [List.reverse_nil, List.append_nil] at huv; rw [hback1]; simp_binds
      apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
      imodintro; iexists bClean; ipureintro
      exact ⟨by rw [hdup_out, hback bClean],
        by rw [hh_eq]; exact pq_descHeapRel_of_split hpw huv hu_ge hv₁_lt⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcases ⊢; rcases hcases with ⟨huv, hu_ge⟩
      rw [List.reverse_nil, List.append_nil] at huv; apply wpPure_later_intro
      simp_binds; rw [hback1]; simp_binds
      apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
      imodintro; iexists (bClean ++ [bClean_2]); ipureintro
      refine ⟨by rw [hback (bClean ++ [bClean_2])], ?_⟩
      rw [hx_out, hx_eq, ← List.append_nil (bClean ++ [Int.ofNat x.toNat])]
      exact pq_descHeapRel_of_split hpw ((List.append_nil bClean).trans huv) hu_ge
        (by intro _ hm; cases hm)

theorem wp_pq_push {h₀ : List Int} {asc : List Nat} {x : Int}
    (hr : DescHeapRel h₀ asc) (hx : 0 ≤ x) :
    ⊢@{IProp GF} wpPure ⊤ (pq_push (h₀, x))
      (fun (_, back) => iprop(∃ h', ⌜back () = .ret h' ∧ DescHeapRel h' (insertAscNat x.toNat asc)⌝)) := by
  unfold pq_push
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_pq_drain_all h₀) ?_
  iintro %p ⟨%htmp, %hback⟩; rcases p with ⟨tmp, back⟩; dsimp only at htmp hback ⊢
  rw [hback, htmp]; simp_binds; apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_pq_insert_refill hr hx) ?_
  iintro %p₂ ⟨%h', %hb₂, %hrel'⟩; rcases p₂ with ⟨_, back₂⟩; dsimp only at hb₂ ⊢
  rw [hb₂]; simp_binds; erw [wpPure_ret]
  imodintro; iexists h'; ipureintro; exact ⟨rfl, hrel'⟩

theorem wp_space_pop_at {llbcBuckets : List (List Int)} {sii : Int}
    (hs0 : 0 ≤ sii) (hslt : sii.toNat < llbcBuckets.length) :
    ⊢@{IProp GF} wpPure ⊤ (space_pop_at (llbcBuckets, sii))
      (fun res => iprop(∃ back,
        ⌜res = .inl ((), back) ∧
          back () = .ret (llbcBuckets.set sii.toNat (llbcBuckets[sii.toNat]'hslt).dropLast)⌝)) := by
  unfold space_pop_at
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [bktVecIndexMutFn_ok hs0 hslt]; simp_binds; apply wpPure_later_intro
  by_cases hnil : (llbcBuckets[sii.toNat]'hslt) = []
  · simp only [pqVecPopFn, hnil, ↓reduceDIte, List.dropLast_nil]
    simp_binds; erw [wpPure_ret]; imodintro; iexists _; ipureintro; exact ⟨rfl, rfl⟩
  · simp only [pqVecPopFn, hnil, ↓reduceDIte]
    simp_binds; erw [wpPure_ret]; imodintro; iexists _; ipureintro; exact ⟨rfl, rfl⟩

theorem wp_space_push_at {llbcBuckets : List (List Int)} {buckets : GapBuckets} {b x : Int}
    (hrel : DescSpaceIndexRel llbcBuckets buckets) (hb0 : 0 ≤ b) (hb10 : b < 10) (hx0 : 0 ≤ x) :
    ⊢@{IProp GF} wpPure ⊤ (space_push_at (llbcBuckets, b, x))
      (fun res => iprop(∃ back h',
        ⌜res = .inl ((), back) ∧ back () = .ret (llbcBuckets.set b.toNat h') ∧
          DescHeapRel h' (insertAscNat x.toNat (buckets[b.toNat]'(by have := hrel.2.1; omega)))⌝)) := by
  have hblt : b.toNat < llbcBuckets.length := by have := hrel.1; omega
  have hr_b : DescHeapRel (llbcBuckets[b.toNat]'hblt)
      (buckets[b.toNat]'(by have := hrel.2.1; omega)) := hrel.bucket b.toNat (by omega)
  unfold space_push_at
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [bktVecIndexMutFn_ok hb0 hblt]; simp_binds
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_pq_push hr_b hx0) ?_
  iintro %p ⟨%h', %hb, %hpush⟩; rcases p with ⟨_, back⟩; dsimp only at hb ⊢
  rw [hb]; simp_binds; erw [wpPure_ret]
  imodintro; iexists _, h'; ipureintro; exact ⟨rfl, rfl, hpush⟩

theorem wp_free_space_index (llbcBuckets : List (List Int)) :
    ⊢@{IProp GF} wpPure ⊤ (free_space_index llbcBuckets) (fun r => iprop(⌜r = ()⌝)) := by
  unfold free_space_index
  dsimp only [pqVecFreeFn, bktVecFreeFn, VecLib.tyModel, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_bind
  refine wpPure_wand (Φ₁ := fun (_, back) => iprop(⌜back () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun _ => iprop(⌜True⌝)) _ _ _ ?_ ?_
    · iintro %a %_; apply wpPure_later_intro
      by_cases hnil : a.1 = []
      · simp only [bktVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rfl
      · simp only [bktVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]; imodintro; inext; ipureintro; trivial
    · ipureintro; trivial
  · iintro %p %hback; rcases p with ⟨_, back⟩; dsimp only at hback ⊢
    rw [hback]; simp_binds; apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
    imodintro; ipureintro; trivial

/-! ### `wp_alloc_empty_buckets`, `wp_build_space_step`, & `wp_build_space_index` -/

theorem wp_alloc_empty_buckets :
    ⊢@{IProp GF} wpPure ⊤ (alloc_empty_buckets ())
      (fun si => iprop(⌜DescSpaceIndexRel si (List.replicate 10 [])⌝)) := by
  unfold alloc_empty_buckets
  dsimp only [bktVecNewFn, pqVecNewFn, bktVecPushFn, VecLib.tyModel, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun out => iprop(⌜DescSpaceIndexRel out.2.2.1 (List.replicate 10 [])⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun a => iprop(⌜InitEmptyBucketsInv a.2.1 a.1⌝)) _ _ _ ?_ ?_
    · iintro %a %hinv
      by_cases hge : 10 ≤ a.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; exact (initEmptyBucketsInv_exit hinv (by omega)).2
      · simp only [hge, ↓reduceIte]; apply wpPure_later_intro; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
        imodintro; inext; ipureintro; exact initEmptyBucketsInv_step hinv (by omega)
    · ipureintro; exact initEmptyBucketsInv_init
  · iintro %out %hrel; rcases out with ⟨_, _, si, _⟩; dsimp only at hrel ⊢
    erw [wpPure_ret]; imodintro; ipureintro; exact hrel

theorem wp_build_space_step (disk : List Item) (si : List (List Int)) (idx : Int)
    (hv : ValidDisk disk) (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hinv : BuildSpaceIndexLoopInv disk si idx) (hlt : idx < (disk.length : Int)) :
    ⊢@{IProp GF} wpPure ⊤ (build_space_step (disk, si, idx))
      (fun si' => iprop(⌜BuildSpaceIndexLoopInv disk si' (idx + 1)⌝)) := by
  rcases buildSpaceIndexLoopInv_bounds hinv hv hlen10 hlt with ⟨hidx0, hi_lt, hpos0, hlen0, hlt10⟩
  unfold build_space_step
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [itemVecIndexFn_ok hidx0 hi_lt]; simp_binds
  apply wpPure_later_intro; wp_bind
  refine wpPure_catchUnwind_apply _ _ (Aoc.IntArith.wp_mod2 idx hidx0) _ ?_
  iintro %rem %hrem; dsimp only
  by_cases hodd : rem = 1
  · simp only [hodd, ↓reduceIte]
    have hidx_odd : idx % 2 = 1 := by omega
    by_cases hle0 : (disk[idx.toNat]'hi_lt).2 ≤ 0
    · simp only [hle0, ↓reduceIte]; erw [wpPure_ret]
      imodintro; ipureintro; exact buildSpaceIndexLoopInv_step_skip hinv hlt (by omega)
    · simp only [hle0, ↓reduceIte]; apply wpPure_later_intro; wp_bind
      refine wpPure_wand (wp_space_push_at hinv.2.2 hlen0 hlt10 hpos0) ?_
      iintro %res ⟨%back, %h', %hres, %hback, %hpush⟩
      rw [hres]; dsimp only; rw [hback]; simp_binds; erw [wpPure_ret]
      imodintro; ipureintro
      exact buildSpaceIndexLoopInv_step_push hinv hlt hidx_odd (by omega) hlt10 hpush
  · simp only [hodd, ↓reduceIte]; erw [wpPure_ret]
    imodintro; ipureintro; exact buildSpaceIndexLoopInv_step_skip hinv hlt (by omega)

/-- Universal `wpPure` specification for `build_space_index`: allocates 10 priority-queue
    buckets and populates them without panicking, establishing `DescSpaceIndexRel` against
    the functional `buildSpaceIndex disk`. -/
theorem wp_build_space_index (disk : List Item) (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (build_space_index disk)
      (fun llbcBuckets => iprop(⌜DescSpaceIndexRel llbcBuckets (buildSpaceIndex disk)⌝)) := by
  unfold build_space_index
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  dsimp only [itemVecLenFn]; simp_binds; apply wpPure_later_intro; wp_bind
  refine wpPure_wand wp_alloc_empty_buckets ?_
  iintro %si₀ %hrel₀; wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl _ => iprop(False)
    | .inr b => iprop(⌜DescSpaceIndexRel b.1.2.2.2.2.1 (buildSpaceIndex disk)⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.1 = disk ∧ a.1.2.1 = (disk.length : Int) ∧
        BuildSpaceIndexLoopInv disk a.1.2.2.2.1 a.1.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hdisk, %hlen, %hinv⟩
      by_cases hge : a.1.2.1 ≤ a.1.2.2.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; exact buildSpaceIndexLoopInv_exit hinv (by omega)
      · simp only [hge, ↓reduceIte]; apply wpPure_later_intro; wp_bind; rw [hdisk]
        refine wpPure_catchUnwind_apply _ _
          (wp_build_space_step disk a.1.2.2.2.1 a.1.2.2.1 hv hlen10 hinv (by omega)) _ ?_
        iintro %si' %hinv'; dsimp only; erw [wpPure_ret]
        imodintro; inext; ipureintro; exact ⟨rfl, hlen, hinv'⟩
    · ipureintro; exact ⟨rfl, rfl, buildSpaceIndexLoopInv_init disk hrel₀⟩
  · iintro %res Hres
    rcases res with _ | b
    · iexfalso; iexact Hres
    · dsimp only; irevert Hres; iintro %hrel; erw [wpPure_ret]; imodintro; ipureintro; exact hrel

/-! ### `wp_bkt_len_at`, `wp_bkt_min_at`, `wp_find_best_gap`, `wp_file_range_checksum`, `wp_part2_step`, & `wp_part2` -/

theorem wp_bkt_len_at {si : List (List Int)} {k : Int}
    (hk0 : 0 ≤ k) (hk_lt : k.toNat < si.length) :
    ⊢@{IProp GF} wpPure ⊤ (bkt_len_at (si, k))
      (fun n => iprop(⌜n = ((si[k.toNat]'hk_lt).length : Int)⌝)) := by
  unfold bkt_len_at
  dsimp only [pqVecLenFn, VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [bktVecIndexFn_ok hk0 hk_lt]; simp_binds; apply wpPure_later_intro
  simp_binds; erw [wpPure_ret]; imodintro; ipureintro; rfl

theorem wp_bkt_min_at {si : List (List Int)} {k idx : Int}
    (hk0 : 0 ≤ k) (hk_lt : k.toNat < si.length)
    (hi0 : 0 ≤ idx) (hi_lt : idx.toNat < (si[k.toNat]'hk_lt).length) :
    ⊢@{IProp GF} wpPure ⊤ (bkt_min_at (si, k, idx))
      (fun v => iprop(⌜v = (si[k.toNat]'hk_lt)[idx.toNat]'hi_lt⌝)) := by
  unfold bkt_min_at
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [bktVecIndexFn_ok hk0 hk_lt]; simp_binds; apply wpPure_later_intro
  erw [pqVecIndexFn_ok hi0 hi_lt]; erw [wpPure_ret]; imodintro; ipureintro; rfl

theorem wp_find_best_gap {si : List (List Int)} {buckets : GapBuckets} {fLen : Int}
    (hrel : DescSpaceIndexRel si buckets) (hf0 : 0 ≤ fLen) (hf10 : fLen ≤ 10) :
    ⊢@{IProp GF} wpPure ⊤ (find_best_gap (si, fLen))
      (fun (sii, bestPos) =>
        iprop(⌜FindBestGapRel (findBestGap buckets fLen.toNat) sii bestPos⌝)) := by
  unfold find_best_gap
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl _ => iprop(False)
    | .inr (.inl _) => iprop(False)
    | .inr (.inr val) => iprop(⌜FindBestGapRel (findBestGap buckets fLen.toNat)
        val.1.2.2.2.2.2.1 val.1.1⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.2.2.2.2.2.1 = si ∧
        FindBestGapLoopInv buckets fLen.toNat si a.1.2.2.1 a.1.2.2.2.2.1 a.1.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hsi, %hinv⟩
      by_cases hge : 10 ≤ a.1.2.2.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; exact findBestGapLoopInv_exit hinv (by omega)
      · simp only [hge, ↓reduceIte]
        have hk10 : a.1.2.2.1 < 10 := by omega
        rcases findBestGapLoopInv_bounds hinv hk10 with ⟨hk0, _, hk_lt, _⟩
        apply wpPure_later_intro; wp_bind; rw [hsi]
        refine wpPure_catchUnwind_apply _ _ (wp_bkt_len_at hk0 hk_lt) _ ?_
        iintro %blen %hblen; dsimp only
        by_cases hle0 : blen ≤ 0
        · simp only [hle0, ↓reduceIte]; erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          exact ⟨rfl, findBestGapLoopInv_step_empty hinv hk10 (by omega)⟩
        · simp only [hle0, ↓reduceIte]
          have hne : 0 < ((si[a.1.2.2.1.toNat]'hk_lt).length : Int) := by omega
          have hl0 : 0 ≤ blen - 1 := by omega
          have hl_eq : (blen - 1).toNat = (si[a.1.2.2.1.toNat]'hk_lt).length - 1 := by omega
          have hl_lt : (blen - 1).toNat < (si[a.1.2.2.1.toNat]'hk_lt).length := by omega
          apply wpPure_later_intro; wp_bind
          refine wpPure_catchUnwind_apply _ _ (wp_bkt_min_at hk0 hk_lt hl0 hl_lt) _ ?_
          iintro %np %hnp; dsimp only
          have hnp_eq : np = (si[a.1.2.2.1.toNat]'hk_lt)[(si[a.1.2.2.1.toNat]'hk_lt).length - 1]'(by omega) := by
            simpa [hl_eq] using hnp
          by_cases hsii : a.1.2.2.2.2.1 = -1
          · simp only [hsii, ↓reduceIte]; erw [wpPure_ret]
            imodintro; inext; ipureintro; dsimp only; rw [hnp_eq]
            exact ⟨rfl, findBestGapLoopInv_step_update hinv hk10 hne (Or.inl hsii)⟩
          · simp only [hsii, ↓reduceIte]
            by_cases hkeep : a.1.1 ≤ np
            · simp only [hkeep, ↓reduceIte]; erw [wpPure_ret]
              imodintro; inext; ipureintro; dsimp only
              exact ⟨rfl, findBestGapLoopInv_step_keep hinv hk10 hne ⟨hsii, by rw [← hnp_eq]; omega⟩⟩
            · simp only [hkeep, ↓reduceIte]; erw [wpPure_ret]
              imodintro; inext; ipureintro; dsimp only; rw [hnp_eq]
              exact ⟨rfl, findBestGapLoopInv_step_update hinv hk10 hne (Or.inr (by rw [← hnp_eq]; omega))⟩
    · ipureintro; exact ⟨rfl, findBestGapLoopInv_init hrel hf0 hf10⟩
  · iintro %res Hres
    rcases res with _ | (_ | val)
    · iexfalso; iexact Hres
    · iexfalso; iexact Hres
    · dsimp only; irevert Hres; iintro %hgap; erw [wpPure_ret]; imodintro; ipureintro; exact hgap

theorem wp_file_range_checksum {pos fLen j res₀ : Int}
    (hpos : 0 ≤ pos) (hflen : 0 ≤ fLen) (hj0 : 0 ≤ j) (hjeven : j % 2 = 0) :
    ⊢@{IProp GF} wpPure ⊤ (file_range_checksum (pos, fLen, j, res₀))
      (fun r => iprop(⌜r = res₀ + (rangeChecksum pos.toNat fLen.toNat (j.toNat / 2) : Int)⌝)) := by
  unfold file_range_checksum
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_bind
  refine wpPure_wand (Φ₁ := fun out =>
    iprop(⌜out.2.2.2.2.2.1 = res₀ + (rangeChecksum pos.toNat fLen.toNat (j.toNat / 2) : Int)⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1 = fLen ∧ a.2.1 = j ∧ a.2.2.2.1 = pos ∧
        Part2ChecksumLoopInv pos j fLen a.2.2.1 res₀ a.2.2.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hfl, %hj, %hp, %hinv⟩
      by_cases hge : a.1 ≤ a.2.2.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; exact part2ChecksumLoopInv_exit hinv (by omega)
      · simp only [hge, ↓reduceIte]
        have hprod_nn : 0 ≤ (a.2.2.2.1 + a.2.2.1) * a.2.1 := by
          rw [hp, hj]; exact Int.mul_nonneg (by have := hinv.2.2.2.2.1; omega) hj0
        apply wpPure_later_intro; wp_bind
        refine wpPure_catchUnwind_apply _ _ (Aoc.IntArith.wp_div2 _ hprod_nn) _ ?_
        iintro %term %hterm; dsimp only; erw [wpPure_ret]
        imodintro; inext; ipureintro; refine ⟨hfl, hj, hp, ?_⟩
        rw [hterm, hp, hj]; exact part2ChecksumLoopInv_step hinv (by omega)
    · ipureintro; exact ⟨rfl, rfl, rfl, part2ChecksumLoopInv_init hpos hj0 hjeven hflen⟩
  · iintro %out %hout; rcases out with ⟨_, _, _, _, _, r, _⟩; dsimp only at hout ⊢
    erw [wpPure_ret]; imodintro; ipureintro; exact hout

theorem wp_part2_step (disk : List Item) (initBuckets : GapBuckets)
    (si : List (List Int)) (j result : Int)
    (hinv : Part2OuterLoopInv disk initBuckets si j result) (hj_pos : 0 < j) :
    ⊢@{IProp GF} wpPure ⊤ (part2_step (disk, si, j))
      (fun (si', pos, fLen) =>
        iprop(⌜0 ≤ pos ∧ 0 ≤ fLen ∧
          Part2OuterLoopInv disk initBuckets si' (j - 2)
            (result + (rangeChecksum pos.toNat fLen.toNat (j.toNat / 2) : Int))⌝)) := by
  have hb := part2OuterLoopInv_bounds hinv hj_pos
  rcases hinv with ⟨hv, hlen10, hj0, hj_lt, hj_even, buckets, hrel, hsum⟩
  rcases hb with ⟨_, _, _, hfpos0, hflen_pos, hflen10⟩
  unfold part2_step
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [itemVecIndexFn_ok hj0 hj_lt]; simp_binds
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_find_best_gap hrel (by omega) (by omega)) ?_
  iintro %gap %hgap; rcases gap with ⟨sii, bestPos⟩; dsimp only at hgap ⊢
  by_cases hsii : sii = -1
  · simp only [hsii, ↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
    exact ⟨hfpos0, by omega,
      part2OuterLoopInv_step_stay hv hlen10 hj_pos hj_lt hj_even hrel hsum hgap
        (fun ⟨hne, _⟩ => hne hsii)⟩
  · simp only [hsii, ↓reduceIte]
    by_cases hstay_pos : (disk[j.toNat]'hj_lt).1 ≤ bestPos
    · simp only [hstay_pos, ↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
      exact ⟨hfpos0, by omega,
        part2OuterLoopInv_step_stay hv hlen10 hj_pos hj_lt hj_even hrel hsum hgap
          (fun ⟨_, hlt_p⟩ => by omega)⟩
    · simp only [hstay_pos, ↓reduceIte]
      have hlt_pos : bestPos < (disk[j.toNat]'hj_lt).1 := by omega
      rcases part2Move_bounds hrel (by omega) hgap hsii hlt_pos with
        ⟨_, _, hslt, _, _, _, hs0, hs10, hne_s, hbp0, _, hnl0, hnl10⟩
      apply wpPure_later_intro; wp_bind
      refine wpPure_wand (wp_space_pop_at hs0 hslt) ?_
      iintro %res ⟨%back, %hres, %hback⟩
      rw [hres]; dsimp only; rw [hback]; simp_binds
      let si₀ := si.set sii.toNat (si[sii.toNat]'hslt).dropLast
      let b₀ := buckets.set sii.toNat (buckets.getD sii.toNat []).tail
      have hrel₀ : DescSpaceIndexRel si₀ b₀ := descSpaceIndexRel_pop_at hrel hs0 hs10 hne_s
      by_cases hrem : sii - (disk[j.toNat]'hj_lt).2 ≤ 0
      · simp only [hrem, ↓reduceIte]; erw [wpPure_ret]; imodintro; ipureintro; dsimp only
        exact ⟨hbp0, by omega,
          part2OuterLoopInv_step_move_pop_only hv hlen10 hj_pos hj_lt hj_even
            hrel hsum hgap hsii hlt_pos (by omega)⟩
      · simp only [hrem, ↓reduceIte]; apply wpPure_later_intro; wp_bind
        refine wpPure_wand (wp_space_push_at hrel₀ hnl0 hnl10 (by omega)) ?_
        iintro %res₂ ⟨%back₂, %hNew, %hres₂, %hback₂, %hpush⟩
        rw [hres₂]; dsimp only; rw [hback₂]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        exact ⟨hbp0, by omega,
          part2OuterLoopInv_step_move_pop_push hv hlen10 hj_pos hj_lt hj_even
            hrel hsum hgap hsii hlt_pos (by omega) hpush⟩

/-- Universal `wpPure` correctness and OOB/panic-freedom theorem for `part2`:
    for any valid run-length disk `disk` whose run lengths are `< 10` and any valid initial
    10-bucket priority-queue space index `llbcBuckets`, `part2` never panics, frees both `disk`
    and all 10 inner heap buffers plus the outer bucket vector, and returns
    `(flatChecksum 0 (compactWholeFiles (expandDisk disk)) : Int)`. -/
theorem wp_part2 (disk : List Item) (llbcBuckets : List (List Int)) (buckets : GapBuckets)
    (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hsi : SpaceIndexValid disk buckets)
    (hrel : DescSpaceIndexRel llbcBuckets buckets) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (part2 (disk, llbcBuckets))
      (fun r => iprop(⌜r = (flatChecksum 0 (compactWholeFiles (expandDisk disk)) : Int)⌝)) := by
  unfold part2
  dsimp only [VecLib.tyModel, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; dsimp only [itemVecLenFn]; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl _ => iprop(False)
    | .inr b => iprop(⌜b.2.2.2.1 = (flatChecksum 0 (compactWholeFiles (expandDisk disk)) : Int)⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1 = disk ∧ Part2OuterLoopInv disk buckets a.2.2.2.1 a.2.1 a.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hdisk, %hinv⟩
      by_cases hle0 : a.2.1 ≤ 0
      · simp only [hle0, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; exact part2OuterLoopInv_exit_flatChecksum hinv hsi (by omega)
      · simp only [hle0, ↓reduceIte]
        have hj0 : 0 ≤ a.2.1 := hinv.2.2.1
        have hj_even : a.2.1 % 2 = 0 := hinv.2.2.2.2.1
        apply wpPure_later_intro; wp_bind; rw [hdisk]
        refine wpPure_catchUnwind_apply _ _
          (wp_part2_step disk buckets a.2.2.2.1 a.2.1 a.2.2.1 hinv (by omega)) _ ?_
        iintro %step ⟨%hpos0, %hflen0, %hinv'⟩
        rcases step with ⟨si', pos, fLen⟩; dsimp only at hpos0 hflen0 hinv' ⊢
        apply wpPure_later_intro; wp_bind
        refine wpPure_wand (wp_file_range_checksum hpos0 hflen0 hj0 hj_even) ?_
        iintro %x %hx; erw [wpPure_ret]; imodintro; inext; ipureintro; rw [hx]; exact ⟨rfl, hinv'⟩
    · ipureintro; exact ⟨rfl, part2OuterLoopInv_init hv hlen10 hrel⟩
  · iintro %res Hres
    rcases res with _ | b
    · iexfalso; iexact Hres
    · dsimp only; irevert Hres; iintro %hans
      apply wpPure_later_intro; dsimp only [itemVecFreeFn]; simp_binds
      apply wpPure_later_intro; wp_bind
      refine wpPure_wand (wp_free_space_index b.2.2.2.2.1) ?_
      iintro %_ _; erw [wpPure_ret]; imodintro; ipureintro; exact hans

theorem wp_main :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, push_run4, push_run, itemVecNewFn, itemVecPushFn, VecLib.tyModel,
    LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  itree_steps; wp_bind
  change ⊢ ITree.Iris.wpPure ⊤ (build_space_index exampleDisk2024Day09) _
  refine wpPure_wand
    (wp_build_space_index exampleDisk2024Day09 exampleDisk2024Day09_valid exampleDisk2024Day09_len_lt_10) ?_
  iintro %si %hrel
  itree_steps; wp_bind
  change ⊢ ITree.Iris.wpPure ⊤ (part2 (exampleDisk2024Day09, si)) _
  refine wpPure_wand (wp_part2 exampleDisk2024Day09 si (buildSpaceIndex exampleDisk2024Day09)
      exampleDisk2024Day09_valid exampleDisk2024Day09_len_lt_10
      (buildSpaceIndex_spaceIndexValid exampleDisk2024Day09
        exampleDisk2024Day09_valid exampleDisk2024Day09_len_lt_10) hrel) ?_
  iintro %ans %hans
  rw [exampleDisk2024Day09_part2_flatChecksum] at hans; subst hans
  simp only [↓reduceIte]; itree_steps

end WPSpecs

/-! ## Section 4: Linking & Closed End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("pq_drain_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqDrainAllDecl) pq_drain_all),
      ("pq_refill_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqRefillStepDecl) pq_refill_step),
      ("pq_insert_refill", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqInsertRefillDecl) pq_insert_refill),
      ("pq_push", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pqPushDecl) pq_push),
      ("space_pop_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl spacePopAtDecl) space_pop_at),
      ("space_push_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl spacePushAtDecl) space_push_at),
      ("free_space_index", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl freeSpaceIndexDecl) free_space_index),
      ("alloc_empty_buckets", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl allocEmptyBucketsDecl) alloc_empty_buckets),
      ("build_space_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl buildSpaceStepDecl) build_space_step),
      ("build_space_index", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl buildSpaceIndexDecl) build_space_index),
      ("bkt_len_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktLenAtDecl) bkt_len_at),
      ("bkt_min_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktMinAtDecl) bkt_min_at),
      ("find_best_gap", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl findBestGapDecl) find_best_gap),
      ("file_range_checksum", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fileRangeChecksumDecl) file_range_checksum),
      ("part2_step", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2StepDecl) part2_step),
      ("part2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2Decl) part2),
      ("push_run", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRunDecl) push_run),
      ("push_run4", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRun4Decl) push_run4),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    Aoc.IntArith.intArithDecls_fnEnv

def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns, safeFuns := safeFuns, safeFnEnv := safeFnEnv,
    adtEnv := fun {_ _ _} => VecLib.vecAdtEnv, adtEnv_wf := fun {_ _ _} => VecLib.vecAdtEnv_wf }

private theorem linkedProg_toSymbolicProg_eq : linkedProg.toSymbolicProg = symProg := rfl

private theorem fnEnv_item_vec_new : linkedProg.fnEnv "item_vec_new" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf itemTy "item_vec_new").toSymbolicStub itemVecNewFn) := by
  change some (VecLib.vecNewExternOf itemTy "item_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_itemTy_eq]
private theorem fnEnv_item_vec_len : linkedProg.fnEnv "item_vec_len" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf itemTy "item_vec_len").toSymbolicStub itemVecLenFn) := by
  change some (VecLib.vecLenExternOf itemTy "item_vec_len").fSem = _; dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [vecLenFnOf_itemTy_eq]
private theorem fnEnv_item_vec_push : linkedProg.fnEnv "item_vec_push" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf itemTy "item_vec_push").toSymbolicStub itemVecPushFn) := by
  change some (VecLib.vecPushExternOf itemTy "item_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_itemTy_eq]
private theorem fnEnv_item_vec_index : linkedProg.fnEnv "item_vec_index" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf itemTy "item_vec_index").toSymbolicStub itemVecIndexFn) := by
  change some (VecLib.vecIndexExternOf itemTy "item_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [vecIndexFnOf_itemTy_eq]
private theorem fnEnv_item_vec_free : linkedProg.fnEnv "item_vec_free" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf itemTy "item_vec_free").toSymbolicStub itemVecFreeFn) := by
  change some (VecLib.vecFreeExternOf itemTy "item_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_itemTy_eq]
private theorem fnEnv_pq_vec_new : linkedProg.fnEnv "pq_vec_new" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .int "pq_vec_new").toSymbolicStub pqVecNewFn) := by
  change some (VecLib.vecNewExternOf .int "pq_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_int_eq]
private theorem fnEnv_pq_vec_len : linkedProg.fnEnv "pq_vec_len" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf .int "pq_vec_len").toSymbolicStub pqVecLenFn) := by
  change some (VecLib.vecLenExternOf .int "pq_vec_len").fSem = _; dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [vecLenFnOf_int_eq]
private theorem fnEnv_pq_vec_push : linkedProg.fnEnv "pq_vec_push" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "pq_vec_push").toSymbolicStub pqVecPushFn) := by
  change some (VecLib.vecPushExternOf .int "pq_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_int_eq]
private theorem fnEnv_pq_vec_pop : linkedProg.fnEnv "pq_vec_pop" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf .int "pq_vec_pop").toSymbolicStub pqVecPopFn) := by
  change some (VecLib.vecPopExternOf .int "pq_vec_pop").fSem = _; dsimp only [VecLib.vecPopExternOf, ExternFun.ofFnLean]; rw [vecPopFnOf_int_eq]
private theorem fnEnv_pq_vec_index : linkedProg.fnEnv "pq_vec_index" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf .int "pq_vec_index").toSymbolicStub pqVecIndexFn) := by
  change some (VecLib.vecIndexExternOf .int "pq_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [vecIndexFnOf_int_eq]
private theorem fnEnv_pq_vec_free : linkedProg.fnEnv "pq_vec_free" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .int "pq_vec_free").toSymbolicStub pqVecFreeFn) := by
  change some (VecLib.vecFreeExternOf .int "pq_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_int_eq]
private theorem fnEnv_bkt_vec_new : linkedProg.fnEnv "bkt_vec_new" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf intVecTy "bkt_vec_new").toSymbolicStub bktVecNewFn) := by
  change some (VecLib.vecNewExternOf intVecTy "bkt_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_intVecTy_eq]
private theorem fnEnv_bkt_vec_push : linkedProg.fnEnv "bkt_vec_push" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf intVecTy "bkt_vec_push").toSymbolicStub bktVecPushFn) := by
  change some (VecLib.vecPushExternOf intVecTy "bkt_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_intVecTy_eq]
private theorem fnEnv_bkt_vec_pop : linkedProg.fnEnv "bkt_vec_pop" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf intVecTy "bkt_vec_pop").toSymbolicStub bktVecPopFn) := by
  change some (VecLib.vecPopExternOf intVecTy "bkt_vec_pop").fSem = _; dsimp only [VecLib.vecPopExternOf, ExternFun.ofFnLean]; rw [vecPopFnOf_intVecTy_eq]
private theorem fnEnv_bkt_vec_index : linkedProg.fnEnv "bkt_vec_index" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf intVecTy "bkt_vec_index").toSymbolicStub bktVecIndexFn) := by
  change some (VecLib.vecIndexExternOf intVecTy "bkt_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [vecIndexFnOf_intVecTy_eq]
private theorem fnEnv_bkt_vec_index_mut : linkedProg.fnEnv "bkt_vec_index_mut" =
    some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf intVecTy "bkt_vec_index_mut").toSymbolicStub bktVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf intVecTy "bkt_vec_index_mut").fSem = _; dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]; rw [vecIndexMutFnOf_intVecTy_eq]
private theorem fnEnv_bkt_vec_free : linkedProg.fnEnv "bkt_vec_free" =
    some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf intVecTy "bkt_vec_free").toSymbolicStub bktVecFreeFn) := by
  change some (VecLib.vecFreeExternOf intVecTy "bkt_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_intVecTy_eq]

private theorem lift_bc {prog₀ : LLBCSharp.Prog} {fnEnv₀ : LLBCSharp.FnEnv EmptyE}
    {fd : LLBCSharp.FunDecl} {fSem : LLBCSharp.FnSem EmptyE}
    (hbc : LLBCSharp.BorrowChecksSem prog₀ fnEnv₀ fd fSem)
    (h : ∀ fn ∈ fd.body.calledFuns,
      symProg.findFun? fn = prog₀.findFun? fn ∧ linkedProg.fnEnv fn = fnEnv₀ fn) :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv fd fSem := by
  rw [linkedProg_toSymbolicProg_eq]
  exact Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hfn => (h fn hfn).1) (fun fn hfn => (h fn hfn).2) hbc

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns,
      ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
        LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
          (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, List.mem_append, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with hlib | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aoc.IntArith.intArithDecls_borrowChecksSem_of_extends
      (by intro fn hfn; simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
            _root_.or_false] at hfn; rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro fn hfn; simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
            _root_.or_false] at hfn; rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (LLBCSharp.toSymbolicFunDecl fd) (List.mem_map_of_mem hlib)
  · refine ⟨_, rfl, lift_bc pq_drain_all_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pqDrainAllDecl).body.calledFuns,
        f = "pq_vec_new" ∨ f = "pq_vec_pop" ∨ f = "pq_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_pq_vec_new⟩ | exact ⟨rfl, fnEnv_pq_vec_pop⟩ | exact ⟨rfl, fnEnv_pq_vec_push⟩
  · refine ⟨_, rfl, lift_bc pq_refill_step_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pqRefillStepDecl).body.calledFuns, f = "pq_vec_push" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_pq_vec_push⟩
  · refine ⟨_, rfl, lift_bc pq_insert_refill_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pqInsertRefillDecl).body.calledFuns,
        f = "pq_vec_pop" ∨ f = "pq_refill_step" ∨ f = "pq_vec_push" ∨ f = "pq_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_pq_vec_pop⟩ | exact ⟨rfl, fnEnv_pq_vec_push⟩ | exact ⟨rfl, fnEnv_pq_vec_free⟩
  · refine ⟨_, rfl, lift_bc pq_push_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pqPushDecl).body.calledFuns,
        f = "pq_drain_all" ∨ f = "pq_insert_refill" := by decide
    rcases hc fn hfn with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc space_pop_at_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl spacePopAtDecl).body.calledFuns,
        f = "bkt_vec_index_mut" ∨ f = "pq_vec_pop" := by decide
    rcases hc fn hfn with rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_bkt_vec_index_mut⟩ | exact ⟨rfl, fnEnv_pq_vec_pop⟩
  · refine ⟨_, rfl, lift_bc space_push_at_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl spacePushAtDecl).body.calledFuns,
        f = "bkt_vec_index_mut" ∨ f = "pq_push" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_bkt_vec_index_mut⟩
  · refine ⟨_, rfl, lift_bc free_space_index_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl freeSpaceIndexDecl).body.calledFuns,
        f = "bkt_vec_pop" ∨ f = "pq_vec_free" ∨ f = "bkt_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_bkt_vec_pop⟩ | exact ⟨rfl, fnEnv_pq_vec_free⟩ | exact ⟨rfl, fnEnv_bkt_vec_free⟩
  · refine ⟨_, rfl, lift_bc alloc_empty_buckets_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl allocEmptyBucketsDecl).body.calledFuns,
        f = "bkt_vec_new" ∨ f = "pq_vec_new" ∨ f = "bkt_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_bkt_vec_new⟩ | exact ⟨rfl, fnEnv_pq_vec_new⟩ | exact ⟨rfl, fnEnv_bkt_vec_push⟩
  · refine ⟨_, rfl, lift_bc build_space_step_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl buildSpaceStepDecl).body.calledFuns,
        f = "item_vec_index" ∨ f = "mod2" ∨ f = "space_push_at" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_item_vec_index⟩
  · refine ⟨_, rfl, lift_bc build_space_index_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl buildSpaceIndexDecl).body.calledFuns,
        f = "item_vec_len" ∨ f = "alloc_empty_buckets" ∨ f = "build_space_step" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_item_vec_len⟩
  · refine ⟨_, rfl, lift_bc bkt_len_at_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bktLenAtDecl).body.calledFuns,
        f = "bkt_vec_index" ∨ f = "pq_vec_len" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, fnEnv_bkt_vec_index⟩ | exact ⟨rfl, fnEnv_pq_vec_len⟩
  · refine ⟨_, rfl, lift_bc bkt_min_at_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bktMinAtDecl).body.calledFuns,
        f = "bkt_vec_index" ∨ f = "pq_vec_index" := by decide
    rcases hc fn hfn with rfl | rfl <;> first | exact ⟨rfl, fnEnv_bkt_vec_index⟩ | exact ⟨rfl, fnEnv_pq_vec_index⟩
  · refine ⟨_, rfl, lift_bc find_best_gap_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl findBestGapDecl).body.calledFuns,
        f = "bkt_len_at" ∨ f = "bkt_min_at" := by decide
    rcases hc fn hfn with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc file_range_checksum_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fileRangeChecksumDecl).body.calledFuns, f = "div2" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc part2_step_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part2StepDecl).body.calledFuns,
        f = "item_vec_index" ∨ f = "find_best_gap" ∨ f = "space_pop_at" ∨ f = "space_push_at" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_item_vec_index⟩
  · refine ⟨_, rfl, lift_bc part2_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part2Decl).body.calledFuns,
        f = "item_vec_len" ∨ f = "part2_step" ∨ f = "file_range_checksum" ∨
        f = "item_vec_free" ∨ f = "free_space_index" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_item_vec_len⟩ | exact ⟨rfl, fnEnv_item_vec_free⟩
  · refine ⟨_, rfl, lift_bc push_run_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pushRunDecl).body.calledFuns, f = "item_vec_push" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, fnEnv_item_vec_push⟩
  · refine ⟨_, rfl, lift_bc push_run4_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl pushRun4Decl).body.calledFuns, f = "push_run" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc main_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
        f = "item_vec_new" ∨ f = "push_run4" ∨ f = "push_run" ∨ f = "build_space_index" ∨ f = "part2" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_item_vec_new⟩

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

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2024 Day 09 Part 2:
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` never panics, never gets stuck
    or accesses out-of-bounds memory, allocates and frees `Vec<Item>` plus all 10 inner `Vec<Int>`
    min-priority-queue buffers and the outer `Vec<Vec<Int>>` bucket array, verifies checksum `2858`
    on `"2333133121414131402"`, and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2024_day09_part2_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp (lp := linkedProg)
    (by decide) ?_ safe_borrowChecksSem ?_
    (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl)
      (f_main := main) rfl rfl rfl HEq.rfl)
    wp_main
  · intro ef hef; simp only [linkedProg, externFuns, List.mem_append] at hef
    rcases hef with (h1 | h2) | h3
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef h1
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef h2
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef h3
  · intro _ ef hef; simp only [linkedProg, externFuns, List.mem_append] at hef
    rcases hef with (h1 | h2) | h3
    · simp only [itemExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound itemTy validVecElem_itemTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · simp only [pqExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound .int validVecElem_int VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · simp only [bktExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound intVecTy validVecElem_intVecTy VecLib.vecAdtEnv_hasVecAdtEnv rfl

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def aoc2024Day09Part2Decls : LLBC.Prog :=
  [pqDrainAllDecl, pqRefillStepDecl, pqInsertRefillDecl, pqPushDecl,
   spacePopAtDecl, spacePushAtDecl, freeSpaceIndexDecl,
   allocEmptyBucketsDecl, buildSpaceStepDecl, buildSpaceIndexDecl,
   bktLenAtDecl, bktMinAtDecl, findBestGapDecl, fileRangeChecksumDecl,
   part2StepDecl, part2Decl, pushRunDecl, pushRun4Decl, mainDecl]

def example_aoc2024_day09_part2 : IO Unit := do
  IO.println "=== aoc_2024_day09_part2 ==="
  let externStr := "\n".intercalate (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{aoc2024Day09Part2Decls.toStr}\n"
  IO.println s!"Worked example checksum: {flatChecksum 0 (compactWholeFiles (expandDisk exampleDisk2024Day09))}"

end LeanDev.LLBC.Aoc2024Day09.Part2
