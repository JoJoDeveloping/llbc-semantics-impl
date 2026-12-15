import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2024Day11Spec

/-!
# Advent of Code 2024 Day 11 (`blink`) in Safe Borrow-Checked `LLBC`

End-to-end verified self-recursive memoized `LLBC` implementation of AoC 2024 Day 11
(`2024/day11/src/main.rs`) over three type-parametric `Vec<τ>` instantiations under a single
`VecLib.vecAdtEnv`:
1. **Three Type-Parametric `Vec<τ>` Instantiations**:
   - `intVecTy := .adt (VecLib.vecSpec .int)` (`List Int`, `"fc_vec_*"`) for `fast_cache`
     (`750,000` entries) and `stones`.
   - `bucketTy := .adt (VecLib.vecSpec entryTy)` (`List Entry`, `"ent_vec_*"`) for hash buckets
     of `Entry = (Int × Int) × Int`.
   - `hmTy := .adt (VecLib.vecSpec bucketTy)` (`List (List Entry)`, `"hm_vec_*"`) for the
     nested `Vec<Vec<Entry>>` 16-bucket `HashMap<(Int, Int), Int>`.
2. **Modular Safe Borrow-Checked `LLBC` Helpers & Self-Recursive `blink`**:
   - `hm_new`, `hm_free`, `hm_get`, `hm_insert`, `fc_new`, `fc_get`, `fc_set`,
   - `blink` (compiled via `ITree.mrec` + `CallE`), `blink_list`, and `main`.
3. **Universal `wpPure` Correctness & Panic-Freedom (`wp_blink` & `wp_blink_list`)**:
   Proves `blink` never panics/unwinds, computes `(blinkSpec n.toNat i.toNat : Int)` for all
   `0 ≤ n` and `0 ≤ i`, and preserves `HashMapValid` and `FastCacheValid`.
4. **Closed End-to-End `PL.Iris` `.NotStuck` Adequacy (`main_aoc2024_day11_adequate`)**:
   Allocates the 16-bucket `HashMap` and `750,000`-entry `fast_cache`, runs `blink_list` on
   `[125, 17]` for `6` blinks (`= 22`), frees all dynamic allocations, and proves `.NotStuck`
   adequacy.
-/

namespace LeanDev.LLBC.Aoc2024Day11

set_option Elab.async false

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Three Type-Parametric `Vec<τ>` Instantiations Under `VecLib.vecAdtEnv` -/

section ContainerSetup

/-- `LLBC` type for `Vec<Int>` (`fast_cache` of size `750,000` and `stones`). -/
abbrev intVecTy : LLBC.Ty := .adt (VecLib.vecSpec .int)

/-- `LLBC` type for `Entry = ((Int × Int) × Int)`. -/
abbrev entryTy : LLBC.Ty := .pair (.pair .int .int) .int

/-- `LLBC` type for a single hash bucket `Vec<Entry>`. -/
abbrev bucketTy : LLBC.Ty := .adt (VecLib.vecSpec entryTy)

/-- `LLBC` type for the 16-bucket hash map `Vec<Vec<Entry>>`. -/
abbrev hmTy : LLBC.Ty := .adt (VecLib.vecSpec bucketTy)

theorem eraseTy_intVecTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy intVecTy) = List Int := rfl

theorem eraseTy_entryTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy entryTy) = Entry := rfl

theorem eraseTy_bucketTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy bucketTy) = List Entry := rfl

theorem eraseTy_hmTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy hmTy) = List (List Entry) := rfl

theorem validVecElem_intTy : VecLib.ValidVecElem .int = Bool.true := rfl
theorem validVecElem_entryTy : VecLib.ValidVecElem entryTy = Bool.true := rfl
theorem validVecElem_bucketTy : VecLib.ValidVecElem bucketTy = Bool.true := rfl

@[simp] theorem elemToModel_intTy (x : Int) : VecLib.elemToModel .int x = x := rfl
@[simp] theorem modelToElem_intTy (x : Int) : VecLib.modelToElem .int x = x := rfl
@[simp] theorem elemToModel_entryTy (x : Entry) : VecLib.elemToModel entryTy x = x := rfl
@[simp] theorem modelToElem_entryTy (x : Entry) : VecLib.modelToElem entryTy x = x := rfl
@[simp] theorem elemToModel_bucketTy (x : List Entry) : VecLib.elemToModel bucketTy x = x := rfl
@[simp] theorem modelToElem_bucketTy (x : List Entry) : VecLib.modelToElem bucketTy x = x := rfl

def fcVecExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf .int
    "fc_vec_new" "fc_vec_len" "fc_vec_push" "fc_vec_pop"
    "fc_vec_index" "fc_vec_index_mut" "fc_vec_free"

def entVecExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf entryTy
    "ent_vec_new" "ent_vec_len" "ent_vec_push" "ent_vec_pop"
    "ent_vec_index" "ent_vec_index_mut" "ent_vec_free"

def hmVecExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf bucketTy
    "hm_vec_new" "hm_vec_len" "hm_vec_push" "hm_vec_pop"
    "hm_vec_index" "hm_vec_index_mut" "hm_vec_free"

def externFuns : List (ExternFun EmptyE) :=
  fcVecExternFuns ++ entVecExternFuns ++ hmVecExternFuns

/-! ### 1a. Concrete `ITree` Models & Unfolding Helpers for `Vec<Int>` (`"fc_vec_*"`) -/

def fcVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int) :=
  fun _ => .ret []

def fcVecLenFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def fcVecPushFn :
    List Int × Int →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def fcVecPopFn :
    List Int →
      ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs =>
    if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)

def fcVecIndexFn : List Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def fcVecIndexMutFn :
    List Int × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Int × (Int → ITree (BaseE ⊕ₑ EmptyE) (List Int))) ⊕
         (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (x, fun x' => .ret (p.1.set i x'))))

def fcVecFreeFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem fcVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind fcVecNewFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem fcVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind fcVecLenFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem fcVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind fcVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem fcVecPopFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind fcVecPopFn := by
  intro xs
  dsimp only [fcVecPopFn]
  split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem fcVecIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind fcVecIndexMutFn := by
  intro ⟨xs, idx⟩
  dsimp only [fcVecIndexMutFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem fcVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind fcVecFreeFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp] theorem vecNewFnOf_intTy (u : Unit) :
    VecLib.vecNewFnOf .int "fc_vec_new" u = .ret ([] : List Int) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _

theorem vecNewFnOf_intTy_eq : VecLib.vecNewFnOf .int "fc_vec_new" = fcVecNewFn := by
  funext u; exact vecNewFnOf_intTy u

@[simp] theorem vecLenFnOf_intTy (xs : List Int) :
    VecLib.vecLenFnOf .int "fc_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  rw [dite_eq_left validVecElem_intTy]; exact cast_eq _ _

theorem vecLenFnOf_intTy_eq : VecLib.vecLenFnOf .int "fc_vec_len" = fcVecLenFn := by
  funext xs; exact vecLenFnOf_intTy xs

@[simp] theorem vecPushFnOf_intTy (xs : List Int) (x : Int) :
    VecLib.vecPushFnOf .int "fc_vec_push" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  rw [dite_eq_left validVecElem_intTy]; exact cast_eq _ _

theorem vecPushFnOf_intTy_eq : VecLib.vecPushFnOf .int "fc_vec_push" = fcVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_intTy xs x

@[simp] theorem vecPopFnOf_intTy (xs : List Int) :
    VecLib.vecPopFnOf .int "fc_vec_pop" xs =
      if h : xs = [] then .ret (.inl (), fun _ => .ret [])
      else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast) := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore]
  rw [dite_eq_left validVecElem_intTy]; exact cast_eq _ _

theorem vecPopFnOf_intTy_eq : VecLib.vecPopFnOf .int "fc_vec_pop" = fcVecPopFn := by
  funext xs; exact vecPopFnOf_intTy xs

@[simp] theorem vecIndexFnOf_intTy (xs : List Int) (idx : Int) :
    VecLib.vecIndexFnOf .int "fc_vec_index" (xs, idx) =
      if idx < 0 then ITree.unwind
      else Option.casesOn xs[idx.toNat]? ITree.unwind (fun x => .ret x) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  rw [dite_eq_left validVecElem_intTy]; exact cast_eq _ _

theorem vecIndexFnOf_intTy_eq : VecLib.vecIndexFnOf .int "fc_vec_index" = fcVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_intTy xs idx

@[simp] theorem vecIndexMutFnOf_intTy (xs : List Int) (idx : Int) :
    VecLib.vecIndexMutFnOf .int "fc_vec_index_mut" (xs, idx) =
      if idx < 0 then .ret (.inr (fun _ => .ret xs))
      else
        Option.casesOn xs[idx.toNat]?
          (.ret (.inr (fun _ => .ret xs)))
          (fun x => .ret (.inl (x, fun x' => .ret (xs.set idx.toNat x')))) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore]
  rw [dite_eq_left validVecElem_intTy]; exact cast_eq _ _

theorem vecIndexMutFnOf_intTy_eq :
    VecLib.vecIndexMutFnOf .int "fc_vec_index_mut" = fcVecIndexMutFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_intTy xs idx

@[simp] theorem vecFreeFnOf_intTy (xs : List Int) :
    VecLib.vecFreeFnOf .int "fc_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _

theorem vecFreeFnOf_intTy_eq : VecLib.vecFreeFnOf .int "fc_vec_free" = fcVecFreeFn := by
  funext xs; exact vecFreeFnOf_intTy xs

/-! ### 1b. Concrete `ITree` Models & Unfolding Helpers for `Vec<Entry>` (`"ent_vec_*"`) -/

def entVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Entry) :=
  fun _ => .ret []

def entVecLenFn : List Entry → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def entVecPushFn :
    List Entry × Entry →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Entry))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def entVecPopFn :
    List Entry →
      ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Entry) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Entry))) :=
  fun xs =>
    if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)

def entVecIndexFn : List Entry × Int → ITree (BaseE ⊕ₑ EmptyE) Entry :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def entVecIndexMutFn :
    List Entry × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Entry × (Entry → ITree (BaseE ⊕ₑ EmptyE) (List Entry))) ⊕
         (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Entry))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (x, fun x' => .ret (p.1.set i x'))))

def entVecFreeFn : List Entry → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem entVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind entVecNewFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem entVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind entVecLenFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem entVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind entVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem entVecPopFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind entVecPopFn := by
  intro xs
  dsimp only [entVecPopFn]
  split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem entVecIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind entVecIndexMutFn := by
  intro ⟨xs, idx⟩
  dsimp only [entVecIndexMutFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ =>
      exact LLBCSharp.noUnwindWith_ret
        ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem entVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind entVecFreeFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp] theorem vecNewFnOf_entryTy (u : Unit) :
    VecLib.vecNewFnOf entryTy "ent_vec_new" u = .ret ([] : List Entry) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _

theorem vecNewFnOf_entryTy_eq : VecLib.vecNewFnOf entryTy "ent_vec_new" = entVecNewFn := by
  funext u; exact vecNewFnOf_entryTy u

@[simp] theorem vecLenFnOf_entryTy (xs : List Entry) :
    VecLib.vecLenFnOf entryTy "ent_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  rw [dite_eq_left validVecElem_entryTy]; exact cast_eq _ _

theorem vecLenFnOf_entryTy_eq : VecLib.vecLenFnOf entryTy "ent_vec_len" = entVecLenFn := by
  funext xs; exact vecLenFnOf_entryTy xs

@[simp] theorem vecPushFnOf_entryTy (xs : List Entry) (x : Entry) :
    VecLib.vecPushFnOf entryTy "ent_vec_push" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  rw [dite_eq_left validVecElem_entryTy]; exact cast_eq _ _

theorem vecPushFnOf_entryTy_eq : VecLib.vecPushFnOf entryTy "ent_vec_push" = entVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_entryTy xs x

@[simp] theorem vecPopFnOf_entryTy (xs : List Entry) :
    VecLib.vecPopFnOf entryTy "ent_vec_pop" xs =
      if h : xs = [] then .ret (.inl (), fun _ => .ret [])
      else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast) := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore]
  rw [dite_eq_left validVecElem_entryTy]; exact cast_eq _ _

theorem vecPopFnOf_entryTy_eq : VecLib.vecPopFnOf entryTy "ent_vec_pop" = entVecPopFn := by
  funext xs; exact vecPopFnOf_entryTy xs

@[simp] theorem vecIndexFnOf_entryTy (xs : List Entry) (idx : Int) :
    VecLib.vecIndexFnOf entryTy "ent_vec_index" (xs, idx) =
      if idx < 0 then ITree.unwind
      else Option.casesOn xs[idx.toNat]? ITree.unwind (fun x => .ret x) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  rw [dite_eq_left validVecElem_entryTy]; exact cast_eq _ _

theorem vecIndexFnOf_entryTy_eq : VecLib.vecIndexFnOf entryTy "ent_vec_index" = entVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_entryTy xs idx

@[simp] theorem vecIndexMutFnOf_entryTy (xs : List Entry) (idx : Int) :
    VecLib.vecIndexMutFnOf entryTy "ent_vec_index_mut" (xs, idx) =
      if idx < 0 then .ret (.inr (fun _ => .ret xs))
      else
        Option.casesOn xs[idx.toNat]?
          (.ret (.inr (fun _ => .ret xs)))
          (fun x => .ret (.inl (x, fun x' => .ret (xs.set idx.toNat x')))) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore]
  rw [dite_eq_left validVecElem_entryTy]; exact cast_eq _ _

theorem vecIndexMutFnOf_entryTy_eq :
    VecLib.vecIndexMutFnOf entryTy "ent_vec_index_mut" = entVecIndexMutFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_entryTy xs idx

@[simp] theorem vecFreeFnOf_entryTy (xs : List Entry) :
    VecLib.vecFreeFnOf entryTy "ent_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _

theorem vecFreeFnOf_entryTy_eq : VecLib.vecFreeFnOf entryTy "ent_vec_free" = entVecFreeFn := by
  funext xs; exact vecFreeFnOf_entryTy xs

/-! ### 1c. Concrete `ITree` Models & Unfolding Helpers for `Vec<Vec<Entry>>` (`"hm_vec_*"`) -/

def hmVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Entry)) :=
  fun _ => .ret []

def hmVecLenFn : List (List Entry) → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def hmVecPushFn :
    List (List Entry) × List Entry →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Entry)))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def hmVecPopFn :
    List (List Entry) →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Unit ⊕ List Entry) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Entry)))) :=
  fun xs =>
    if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)

def hmVecIndexFn : List (List Entry) × Int → ITree (BaseE ⊕ₑ EmptyE) (List Entry) :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def hmVecIndexMutFn :
    List (List Entry) × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((List Entry × (List Entry → ITree (BaseE ⊕ₑ EmptyE) (List (List Entry)))) ⊕
         (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List Entry)))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (x, fun x' => .ret (p.1.set i x'))))

def hmVecFreeFn : List (List Entry) → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem hmVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind hmVecNewFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem hmVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind hmVecLenFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem hmVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind hmVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem hmVecPopFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind hmVecPopFn := by
  intro xs
  dsimp only [hmVecPopFn]
  split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem hmVecIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind hmVecIndexMutFn := by
  intro ⟨xs, idx⟩
  dsimp only [hmVecIndexMutFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem hmVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind hmVecFreeFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp] theorem vecNewFnOf_bucketTy (u : Unit) :
    VecLib.vecNewFnOf bucketTy "hm_vec_new" u = .ret ([] : List (List Entry)) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _

theorem vecNewFnOf_bucketTy_eq : VecLib.vecNewFnOf bucketTy "hm_vec_new" = hmVecNewFn := by
  funext u; exact vecNewFnOf_bucketTy u

@[simp] theorem vecLenFnOf_bucketTy (xs : List (List Entry)) :
    VecLib.vecLenFnOf bucketTy "hm_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _

theorem vecLenFnOf_bucketTy_eq : VecLib.vecLenFnOf bucketTy "hm_vec_len" = hmVecLenFn := by
  funext xs; exact vecLenFnOf_bucketTy xs

@[simp] theorem vecPushFnOf_bucketTy (xs : List (List Entry)) (x : List Entry) :
    VecLib.vecPushFnOf bucketTy "hm_vec_push" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _

theorem vecPushFnOf_bucketTy_eq : VecLib.vecPushFnOf bucketTy "hm_vec_push" = hmVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_bucketTy xs x

@[simp] theorem vecPopFnOf_bucketTy (xs : List (List Entry)) :
    VecLib.vecPopFnOf bucketTy "hm_vec_pop" xs =
      if h : xs = [] then .ret (.inl (), fun _ => .ret [])
      else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast) := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore]
  rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _

theorem vecPopFnOf_bucketTy_eq : VecLib.vecPopFnOf bucketTy "hm_vec_pop" = hmVecPopFn := by
  funext xs; exact vecPopFnOf_bucketTy xs

@[simp] theorem vecIndexFnOf_bucketTy (xs : List (List Entry)) (idx : Int) :
    VecLib.vecIndexFnOf bucketTy "hm_vec_index" (xs, idx) =
      if idx < 0 then ITree.unwind
      else Option.casesOn xs[idx.toNat]? ITree.unwind (fun x => .ret x) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _

theorem vecIndexFnOf_bucketTy_eq : VecLib.vecIndexFnOf bucketTy "hm_vec_index" = hmVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_bucketTy xs idx

@[simp] theorem vecIndexMutFnOf_bucketTy (xs : List (List Entry)) (idx : Int) :
    VecLib.vecIndexMutFnOf bucketTy "hm_vec_index_mut" (xs, idx) =
      if idx < 0 then .ret (.inr (fun _ => .ret xs))
      else
        Option.casesOn xs[idx.toNat]?
          (.ret (.inr (fun _ => .ret xs)))
          (fun x => .ret (.inl (x, fun x' => .ret (xs.set idx.toNat x')))) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore]
  rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _

theorem vecIndexMutFnOf_bucketTy_eq :
    VecLib.vecIndexMutFnOf bucketTy "hm_vec_index_mut" = hmVecIndexMutFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_bucketTy xs idx

@[simp] theorem vecFreeFnOf_bucketTy (xs : List (List Entry)) :
    VecLib.vecFreeFnOf bucketTy "hm_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _

theorem vecFreeFnOf_bucketTy_eq : VecLib.vecFreeFnOf bucketTy "hm_vec_free" = hmVecFreeFn := by
  funext xs; exact vecFreeFnOf_bucketTy xs

end ContainerSetup

/-! ## Section 2: Safe Borrow-Checked `LLBC` Helpers & Self-Recursive `blink` -/

section Declarations

-- 1. `hm_new() -> Vec<Vec<Entry>>`
private def CACHE_HN : TypedVar := Var.of "cache" hmTy
private def CACHE_TMP_HN : TypedVar := Var.of "cache_tmp" hmTy
private def M_CACHE_HN : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def BKT_HN : TypedVar := Var.of "bkt" bucketTy
private def B_HN : TypedVar := Var.of "b" .int
private def C_HN : TypedVar := Var.of "c" .bool
private def U_HN : TypedVar := Var.of "u_tmp" .unit
private def RET_HN : TypedVar := Var.of "ret" hmTy

/-- Allocates an empty 16-bucket `HashMap<(Int, Int), Int>` (`Vec<Vec<Entry>>`). -/
def hmNewDecl : LLBC.FunDecl := {
  name := "hm_new"
  regions := []
  params := []
  locals := [CACHE_HN.decl, CACHE_TMP_HN.decl, M_CACHE_HN.decl,
             BKT_HN.decl, B_HN.decl, C_HN.decl, U_HN.decl]
  retVar := RET_HN
  retTy := hmTy
  body := seq [
    call CACHE_HN "hm_vec_new" [],
    B_HN.assign_to (i 0),
    looping (seq [
      C_HN.assign_to ((i 16).le B_HN.copied),
      ifthen C_HN.copied
        (break_n 0)
        (seq [
          call BKT_HN "ent_vec_new" [],
          M_CACHE_HN.assign_to (CACHE_HN.borrowed Mut),
          call U_HN "hm_vec_push" [M_CACHE_HN.moved, BKT_HN.moved],
          CACHE_TMP_HN.assign_to CACHE_HN.moved,
          CACHE_HN.assign_to CACHE_TMP_HN.moved,
          B_HN.assign_to (B_HN.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_HN.assign_to CACHE_HN.moved,
    ret
  ]
}

-- 2. `hm_free(mut cache: Vec<Vec<Entry>>) -> Unit`
private def CACHE_HF : TypedVar := Var.of "cache" hmTy
private def CACHE_TMP_HF : TypedVar := Var.of "cache_tmp" hmTy
private def M_CACHE_HF : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def OPT_BKT_HF : TypedVar := Var.of "opt_bkt" (.sum .unit bucketTy)
private def BKT_HF : TypedVar := Var.of "bkt" bucketTy
private def U_HF : TypedVar := Var.of "u_tmp" .unit
private def RET_HF : TypedVar := Var.of "ret" .unit

/-- Frees every inner bucket `Vec<Entry>` via `hm_vec_pop` + `ent_vec_free`,
    then frees the outer `Vec<Vec<Entry>>` via `hm_vec_free`. -/
def hmFreeDecl : LLBC.FunDecl := {
  name := "hm_free"
  regions := []
  params := [CACHE_HF.decl]
  locals := [CACHE_TMP_HF.decl, M_CACHE_HF.decl, OPT_BKT_HF.decl, BKT_HF.decl, U_HF.decl]
  retVar := RET_HF
  retTy := .unit
  body := seq [
    looping (seq [
      M_CACHE_HF.assign_to (CACHE_HF.borrowed Mut),
      call OPT_BKT_HF "hm_vec_pop" [M_CACHE_HF.moved],
      CACHE_TMP_HF.assign_to CACHE_HF.moved,
      CACHE_HF.assign_to CACHE_TMP_HF.moved,
      matchon OPT_BKT_HF
        (break_n 0)
        (seq [
          BKT_HF.assign_to ((OPT_BKT_HF.field Right).moved),
          call U_HF "ent_vec_free" [BKT_HF.moved],
          continue_n 0
        ])
    ]),
    call U_HF "hm_vec_free" [CACHE_HF.moved],
    RET_HF.assign_to u,
    ret
  ]
}

-- 2b. `bucket_get<'0>(bkt: &'0 Vec<Entry>, n: Int, i: Int) -> Unit + Int`
private def BKT_BG : TypedVar := Var.of "bkt" (.ref 0 bucketTy)
private def N_BG : TypedVar := Var.of "n" .int
private def I_BG : TypedVar := Var.of "i" .int
private def R_BKT_BG : TypedVar := Var.of "r_bkt" (.ref 0 bucketTy)
private def LEN_BG : TypedVar := Var.of "len" .int
private def IDX_BG : TypedVar := Var.of "idx" .int
private def ENT_REF_BG : TypedVar := Var.of "ent_ref" (.ref 0 entryTy)
private def ENT_BG : TypedVar := Var.of "ent" entryTy
private def C_BG : TypedVar := Var.of "c" .bool
private def RET_BG : TypedVar := Var.of "ret" (.sum .unit .int)

/-- Scans a single hash bucket `bkt : &'0 Vec<Entry>` for key `(n, i)`,
    returning `Right val` if found or `Left ()` otherwise. -/
def bucketGetDecl : LLBC.FunDecl := {
  name := "bucket_get"
  regions := [0]
  params := [BKT_BG.decl, N_BG.decl, I_BG.decl]
  locals := [R_BKT_BG.decl, LEN_BG.decl, IDX_BG.decl, ENT_REF_BG.decl, ENT_BG.decl, C_BG.decl]
  retVar := RET_BG
  retTy := .sum .unit .int
  body := seq [
    R_BKT_BG.assign_to (BKT_BG.deref.borrowed Shr),
    call LEN_BG "ent_vec_len" [R_BKT_BG.moved],
    IDX_BG.assign_to (i 0),
    looping (seq [
      C_BG.assign_to (LEN_BG.copied.le IDX_BG.copied),
      ifthen C_BG.copied
        (seq [
          RET_BG.assign_to (l u .int),
          break_n 0
        ])
        (seq [
          R_BKT_BG.assign_to (BKT_BG.deref.borrowed Shr),
          callUnwind ENT_REF_BG "ent_vec_index" [R_BKT_BG.moved, IDX_BG.copied] abort,
          ENT_BG.assign_to (ENT_REF_BG.deref.copied),
          C_BG.assign_to ((((ENT_BG.field Fst).field Fst).copied).eq N_BG.copied),
          ifthen C_BG.copied
            (seq [
              C_BG.assign_to ((((ENT_BG.field Fst).field Snd).copied).eq I_BG.copied),
              ifthen C_BG.copied
                (seq [
                  RET_BG.assign_to (r ((ENT_BG.field Snd).copied) .unit),
                  break_n 0
                ])
                (seq [
                  IDX_BG.assign_to (IDX_BG.copied.add (i 1)),
                  continue_n 0
                ])
            ])
            (seq [
              IDX_BG.assign_to (IDX_BG.copied.add (i 1)),
              continue_n 0
            ])
        ])
    ]),
    ret
  ]
}

-- 3. `hm_get<'0>(cache: &'0 Vec<Vec<Entry>>, n: Int, i: Int) -> Unit + Int`
private def CACHE_HG : TypedVar := Var.of "cache" (.ref 0 hmTy)
private def N_HG : TypedVar := Var.of "n" .int
private def I_HG : TypedVar := Var.of "i" .int
private def H_HG : TypedVar := Var.of "h" .int
private def B_HG : TypedVar := Var.of "b" .int
private def R_CACHE_HG : TypedVar := Var.of "r_cache" (.ref 0 hmTy)
private def BKT_HG : TypedVar := Var.of "bkt" (.ref 0 bucketTy)
private def RET_HG : TypedVar := Var.of "ret" (.sum .unit .int)

/-- Looks up `(n, i)` in bucket `int_mod(n * 131 + i, 16)` of `cache`,
    returning `Right val` if found or `Left ()` otherwise. -/
def hmGetDecl : LLBC.FunDecl := {
  name := "hm_get"
  regions := [0]
  params := [CACHE_HG.decl, N_HG.decl, I_HG.decl]
  locals := [H_HG.decl, B_HG.decl, R_CACHE_HG.decl, BKT_HG.decl]
  retVar := RET_HG
  retTy := .sum .unit .int
  body := seq [
    H_HG.assign_to (N_HG.copied.mul (i 131)),
    H_HG.assign_to (H_HG.copied.add I_HG.copied),
    callUnwind B_HG "int_mod" [H_HG.moved, i 16] abort,
    R_CACHE_HG.assign_to (CACHE_HG.deref.borrowed Shr),
    callUnwind BKT_HG "hm_vec_index" [R_CACHE_HG.moved, B_HG.moved] abort,
    call RET_HG "bucket_get" [BKT_HG.moved, N_HG.copied, I_HG.copied],
    ret
  ]
}

-- 4. `hm_insert<'0>(cache: &'0 mut Vec<Vec<Entry>>, n: Int, i: Int, s: Int) -> Unit`
private def CACHE_HI : TypedVar := Var.of "cache" (.refMut 0 hmTy)
private def N_HI : TypedVar := Var.of "n" .int
private def I_HI : TypedVar := Var.of "i" .int
private def S_HI : TypedVar := Var.of "s" .int
private def H_HI : TypedVar := Var.of "h" .int
private def B_HI : TypedVar := Var.of "b" .int
private def M_CACHE_HI : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def BKT_HI : TypedVar := Var.of "bkt" (.refMut 0 bucketTy)
private def KEY_HI : TypedVar := Var.of "key" (.pair .int .int)
private def ENT_HI : TypedVar := Var.of "ent" entryTy
private def U_HI : TypedVar := Var.of "u_tmp" .unit
private def RET_HI : TypedVar := Var.of "ret" .unit

/-- Inserts `((n, i), s)` into bucket `int_mod(n * 131 + i, 16)` of `cache`. -/
def hmInsertDecl : LLBC.FunDecl := {
  name := "hm_insert"
  regions := [0]
  params := [CACHE_HI.decl, N_HI.decl, I_HI.decl, S_HI.decl]
  locals := [H_HI.decl, B_HI.decl, M_CACHE_HI.decl, BKT_HI.decl,
             KEY_HI.decl, ENT_HI.decl, U_HI.decl]
  retVar := RET_HI
  retTy := .unit
  body := seq [
    H_HI.assign_to (N_HI.copied.mul (i 131)),
    H_HI.assign_to (H_HI.copied.add I_HI.copied),
    callUnwind B_HI "int_mod" [H_HI.moved, i 16] abort,
    M_CACHE_HI.assign_to (CACHE_HI.deref.borrowed Mut),
    callUnwind BKT_HI "hm_vec_index_mut" [M_CACHE_HI.moved, B_HI.copied] abort,
    KEY_HI.assign_to (p N_HI.copied I_HI.copied),
    ENT_HI.assign_to (p KEY_HI.moved S_HI.copied),
    call U_HI "ent_vec_push" [BKT_HI.moved, ENT_HI.moved],
    RET_HI.assign_to u,
    ret
  ]
}

-- 5. `fc_new() -> Vec<Int>`
private def FC_FN : TypedVar := Var.of "fast_cache" intVecTy
private def FC_TMP_FN : TypedVar := Var.of "fc_tmp" intVecTy
private def M_FC_FN : TypedVar := Var.of "m_fc" (.refMut 0 intVecTy)
private def K_FN : TypedVar := Var.of "k" .int
private def C_FN : TypedVar := Var.of "c" .bool
private def U_FN : TypedVar := Var.of "u_tmp" .unit
private def RET_FN : TypedVar := Var.of "ret" intVecTy

/-- Allocates the `750,000`-entry `fast_cache` initialized with `-1`. -/
def fcNewDecl : LLBC.FunDecl := {
  name := "fc_new"
  regions := []
  params := []
  locals := [FC_FN.decl, FC_TMP_FN.decl, M_FC_FN.decl, K_FN.decl, C_FN.decl, U_FN.decl]
  retVar := RET_FN
  retTy := intVecTy
  body := seq [
    call FC_FN "fc_vec_new" [],
    K_FN.assign_to (i 0),
    looping (seq [
      C_FN.assign_to ((i 750000).le K_FN.copied),
      ifthen C_FN.copied
        (break_n 0)
        (seq [
          M_FC_FN.assign_to (FC_FN.borrowed Mut),
          call U_FN "fc_vec_push" [M_FC_FN.moved, i (-1)],
          FC_TMP_FN.assign_to FC_FN.moved,
          FC_FN.assign_to FC_TMP_FN.moved,
          K_FN.assign_to (K_FN.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_FN.assign_to FC_FN.moved,
    ret
  ]
}

-- 6. `fc_get<'0>(fast_cache: &'0 Vec<Int>, n: Int, i: Int) -> Int`
private def FC_FG : TypedVar := Var.of "fast_cache" (.ref 0 intVecTy)
private def N_FG : TypedVar := Var.of "n" .int
private def I_FG : TypedVar := Var.of "i" .int
private def IDX_FG : TypedVar := Var.of "idx" .int
private def R_FC_FG : TypedVar := Var.of "r_fc" (.ref 0 intVecTy)
private def SLOT_FG : TypedVar := Var.of "slot" (.ref 0 .int)
private def RET_FG : TypedVar := Var.of "ret" .int

/-- Reads `fast_cache[n * 75 + i - 1]`. -/
def fcGetDecl : LLBC.FunDecl := {
  name := "fc_get"
  regions := [0]
  params := [FC_FG.decl, N_FG.decl, I_FG.decl]
  locals := [IDX_FG.decl, R_FC_FG.decl, SLOT_FG.decl]
  retVar := RET_FG
  retTy := .int
  body := seq [
    IDX_FG.assign_to (N_FG.copied.mul (i 75)),
    IDX_FG.assign_to (IDX_FG.copied.add I_FG.copied),
    IDX_FG.assign_to (IDX_FG.copied.sub (i 1)),
    R_FC_FG.assign_to (FC_FG.deref.borrowed Shr),
    callUnwind SLOT_FG "fc_vec_index" [R_FC_FG.moved, IDX_FG.moved] abort,
    RET_FG.assign_to (SLOT_FG.deref.copied),
    ret
  ]
}

-- 7. `fc_set<'0>(fast_cache: &'0 mut Vec<Int>, n: Int, i: Int, s: Int) -> Unit`
private def FC_FS : TypedVar := Var.of "fast_cache" (.refMut 0 intVecTy)
private def N_FS : TypedVar := Var.of "n" .int
private def I_FS : TypedVar := Var.of "i" .int
private def S_FS : TypedVar := Var.of "s" .int
private def IDX_FS : TypedVar := Var.of "idx" .int
private def M_FC_FS : TypedVar := Var.of "m_fc" (.refMut 0 intVecTy)
private def SLOT_FS : TypedVar := Var.of "slot" (.refMut 0 .int)
private def RET_FS : TypedVar := Var.of "ret" .unit

/-- Stores `s` into `fast_cache[n * 75 + i - 1]`. -/
def fcSetDecl : LLBC.FunDecl := {
  name := "fc_set"
  regions := [0]
  params := [FC_FS.decl, N_FS.decl, I_FS.decl, S_FS.decl]
  locals := [IDX_FS.decl, M_FC_FS.decl, SLOT_FS.decl]
  retVar := RET_FS
  retTy := .unit
  body := seq [
    IDX_FS.assign_to (N_FS.copied.mul (i 75)),
    IDX_FS.assign_to (IDX_FS.copied.add I_FS.copied),
    IDX_FS.assign_to (IDX_FS.copied.sub (i 1)),
    M_FC_FS.assign_to (FC_FS.deref.borrowed Mut),
    callUnwind SLOT_FS "fc_vec_index_mut" [M_FC_FS.moved, IDX_FS.moved] abort,
    SLOT_FS.deref.assign_to S_FS.copied,
    RET_FS.assign_to u,
    ret
  ]
}

-- 7b. `digits_parity(n: Int) -> Int × Bool`
private def N_DP : TypedVar := Var.of "n" .int
private def NDIGITS_DP : TypedVar := Var.of "ndigits" .int
private def REM2_DP : TypedVar := Var.of "rem2" .int
private def EVEN_DP : TypedVar := Var.of "is_even" .bool
private def RET_DP : TypedVar := Var.of "ret" (.pair .int .bool)

/-- Computes `(num_digits10(n), mod2(num_digits10(n)) == 0)`, aborting on invalid `< 1` input. -/
def digitsParityDecl : LLBC.FunDecl := {
  name := "digits_parity"
  regions := []
  params := [N_DP.decl]
  locals := [NDIGITS_DP.decl, REM2_DP.decl, EVEN_DP.decl]
  retVar := RET_DP
  retTy := .pair .int .bool
  body := seq [
    callUnwind NDIGITS_DP "num_digits10" [N_DP.copied] abort,
    callUnwind REM2_DP "mod2" [NDIGITS_DP.copied] abort,
    EVEN_DP.assign_to (REM2_DP.moved.eq (i 0)),
    RET_DP.assign_to (p NDIGITS_DP.moved EVEN_DP.moved),
    ret
  ]
}

-- 7c. `try_cache_get<'0>(ndigits: Int, n: Int, i: Int, cache: &'0 Vec<Vec<Entry>>, fast_cache: &'0 Vec<Int>) -> Int`
private def NDIGITS_TCG : TypedVar := Var.of "ndigits" .int
private def N_TCG : TypedVar := Var.of "n" .int
private def I_TCG : TypedVar := Var.of "i" .int
private def CACHE_TCG : TypedVar := Var.of "cache" (.ref 0 hmTy)
private def FC_TCG : TypedVar := Var.of "fast_cache" (.ref 0 intVecTy)
private def R_CACHE_TCG : TypedVar := Var.of "r_cache" (.ref 0 hmTy)
private def R_FC_TCG : TypedVar := Var.of "r_fc" (.ref 0 intVecTy)
private def OPT_TCG : TypedVar := Var.of "opt_val" (.sum .unit .int)
private def C_TCG : TypedVar := Var.of "c" .bool
private def RET_TCG : TypedVar := Var.of "ret" .int

/-- Unified read-only cache lookup helper returning `-1` on miss and the cached stone count on hit:
    queries `fc_get` when `ndigits <= 4 && i <= 75`, or `hm_get` otherwise. -/
def tryCacheGetDecl : LLBC.FunDecl := {
  name := "try_cache_get"
  regions := [0]
  params := [NDIGITS_TCG.decl, N_TCG.decl, I_TCG.decl, CACHE_TCG.decl, FC_TCG.decl]
  locals := [R_CACHE_TCG.decl, R_FC_TCG.decl, OPT_TCG.decl, C_TCG.decl]
  retVar := RET_TCG
  retTy := .int
  body := seq [
    C_TCG.assign_to (NDIGITS_TCG.copied.le (i 4)),
    ifthen C_TCG.copied
      (C_TCG.assign_to (I_TCG.copied.le (i 75)))
      (C_TCG.assign_to (b false)),
    ifthen C_TCG.copied
      (seq [
        R_FC_TCG.assign_to (FC_TCG.deref.borrowed Shr),
        call RET_TCG "fc_get" [R_FC_TCG.moved, N_TCG.copied, I_TCG.copied],
        ret
      ])
      (seq [
        R_CACHE_TCG.assign_to (CACHE_TCG.deref.borrowed Shr),
        call OPT_TCG "hm_get" [R_CACHE_TCG.moved, N_TCG.copied, I_TCG.copied],
        matchon OPT_TCG
          (RET_TCG.assign_to (i (-1)))
          (RET_TCG.assign_to ((OPT_TCG.field Right).copied)),
        ret
      ])
  ]
}

-- 7d. `try_cache_set<'0>(ndigits: Int, n: Int, i: Int, s: Int, cache: &'0 mut Vec<Vec<Entry>>, fast_cache: &'0 mut Vec<Int>) -> Unit`
private def NDIGITS_TCS : TypedVar := Var.of "ndigits" .int
private def N_TCS : TypedVar := Var.of "n" .int
private def I_TCS : TypedVar := Var.of "i" .int
private def S_TCS : TypedVar := Var.of "s" .int
private def CACHE_TCS : TypedVar := Var.of "cache" (.refMut 0 hmTy)
private def FC_TCS : TypedVar := Var.of "fast_cache" (.refMut 0 intVecTy)
private def M_CACHE_TCS : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def M_FC_TCS : TypedVar := Var.of "m_fc" (.refMut 0 intVecTy)
private def C_TCS : TypedVar := Var.of "c" .bool
private def RET_TCS : TypedVar := Var.of "ret" .unit

/-- Unified cache store helper: writes `(n, i) ↦ s` via `fc_set` when `ndigits <= 4 && i <= 75`,
    or via `hm_insert` otherwise. -/
def tryCacheSetDecl : LLBC.FunDecl := {
  name := "try_cache_set"
  regions := [0]
  params := [NDIGITS_TCS.decl, N_TCS.decl, I_TCS.decl, S_TCS.decl, CACHE_TCS.decl, FC_TCS.decl]
  locals := [M_CACHE_TCS.decl, M_FC_TCS.decl, C_TCS.decl]
  retVar := RET_TCS
  retTy := .unit
  body := seq [
    C_TCS.assign_to (NDIGITS_TCS.copied.le (i 4)),
    ifthen C_TCS.copied
      (C_TCS.assign_to (I_TCS.copied.le (i 75)))
      (C_TCS.assign_to (b false)),
    ifthen C_TCS.moved
      (seq [
        M_FC_TCS.assign_to (FC_TCS.deref.borrowed Mut),
        call RET_TCS "fc_set" [M_FC_TCS.moved, N_TCS.copied, I_TCS.copied, S_TCS.copied],
        ret
      ])
      (seq [
        M_CACHE_TCS.assign_to (CACHE_TCS.deref.borrowed Mut),
        call RET_TCS "hm_insert" [M_CACHE_TCS.moved, N_TCS.copied, I_TCS.copied, S_TCS.copied],
        ret
      ])
  ]
}

-- 7e. `split_stone(n: Int, ndigits: Int) -> Int × Int`
private def N_SS : TypedVar := Var.of "n" .int
private def NDIGITS_SS : TypedVar := Var.of "ndigits" .int
private def HALF_SS : TypedVar := Var.of "half" .int
private def MASK_SS : TypedVar := Var.of "mask" .int
private def L_SS : TypedVar := Var.of "l" .int
private def R_SS : TypedVar := Var.of "r" .int
private def RET_SS : TypedVar := Var.of "ret" (.pair .int .int)

/-- Splits an even-digit stone `n` with `ndigits` base-10 digits into `(n / 10^(ndigits/2), n % 10^(ndigits/2))`. -/
def splitStoneDecl : LLBC.FunDecl := {
  name := "split_stone"
  regions := []
  params := [N_SS.decl, NDIGITS_SS.decl]
  locals := [HALF_SS.decl, MASK_SS.decl, L_SS.decl, R_SS.decl]
  retVar := RET_SS
  retTy := .pair .int .int
  body := seq [
    callUnwind HALF_SS "div2" [NDIGITS_SS.moved] abort,
    callUnwind MASK_SS "pow10" [HALF_SS.moved] abort,
    callUnwind L_SS "int_div" [N_SS.copied, MASK_SS.copied] abort,
    callUnwind R_SS "int_mod" [N_SS.copied, MASK_SS.moved] abort,
    RET_SS.assign_to (p L_SS.moved R_SS.moved),
    ret
  ]
}

def mayUnwindSub (nm : LLBCSharp.FunName) : Bool :=
  nm == "int_div_mod" || nm == "int_div" || nm == "int_mod" ||
  nm == "div2" || nm == "mod2" || nm == "pow10" || nm == "num_digits10" ||
  nm == "fc_vec_index" || nm == "ent_vec_index" || nm == "hm_vec_index" ||
  nm == "fc_vec_index_mut" || nm == "ent_vec_index_mut" || nm == "hm_vec_index_mut"

def hmNewLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl hmNewDecl,
    (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub,
    (VecLib.vecNewSigOf entryTy "ent_vec_new").toSymbolicStub,
    (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub hmVecNewFn),
      ("ent_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf entryTy "ent_vec_new").toSymbolicStub entVecNewFn),
      ("hm_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub hmVecPushFn) ]
    fun _ => none)
  hmNewLocalProg (LLBCSharp.toSymbolicFunDecl hmNewDecl)

def hmFreeLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl hmFreeDecl,
    (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub,
    (VecLib.vecFreeSigOf entryTy "ent_vec_free").toSymbolicStub,
    (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub hmVecPopFn),
      ("ent_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf entryTy "ent_vec_free").toSymbolicStub entVecFreeFn),
      ("hm_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub hmVecFreeFn) ]
    fun _ => none)
  hmFreeLocalProg (LLBCSharp.toSymbolicFunDecl hmFreeDecl)

def bucketGetLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl bucketGetDecl,
    (VecLib.vecLenSigOf entryTy "ent_vec_len").toSymbolicStub,
    (VecLib.vecIndexSigOf entryTy "ent_vec_index").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("ent_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf entryTy "ent_vec_len").toSymbolicStub entVecLenFn),
      ("ent_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf entryTy "ent_vec_index").toSymbolicStub entVecIndexFn) ]
    fun _ => none)
  bucketGetLocalProg (LLBCSharp.toSymbolicFunDecl bucketGetDecl)

def hmGetLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl hmGetDecl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl,
    (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl bucketGetDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl) Aoc.IntArith.int_mod),
      ("hm_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub hmVecIndexFn),
      ("bucket_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bucketGetDecl) bucket_get) ]
    fun _ => none)
  hmGetLocalProg (LLBCSharp.toSymbolicFunDecl hmGetDecl)

def hmInsertLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl hmInsertDecl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl,
    (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub,
    (VecLib.vecPushSigOf entryTy "ent_vec_push").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl) Aoc.IntArith.int_mod),
      ("hm_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub hmVecIndexMutFn),
      ("ent_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf entryTy "ent_vec_push").toSymbolicStub entVecPushFn) ]
    fun _ => none)
  hmInsertLocalProg (LLBCSharp.toSymbolicFunDecl hmInsertDecl)

def fcNewLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl fcNewDecl,
    (VecLib.vecNewSigOf .int "fc_vec_new").toSymbolicStub,
    (VecLib.vecPushSigOf .int "fc_vec_push").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fc_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .int "fc_vec_new").toSymbolicStub fcVecNewFn),
      ("fc_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "fc_vec_push").toSymbolicStub fcVecPushFn) ]
    fun _ => none)
  fcNewLocalProg (LLBCSharp.toSymbolicFunDecl fcNewDecl)

def fcGetLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl fcGetDecl,
    (VecLib.vecIndexSigOf .int "fc_vec_index").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fc_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf .int "fc_vec_index").toSymbolicStub fcVecIndexFn) ]
    fun _ => none)
  fcGetLocalProg (LLBCSharp.toSymbolicFunDecl fcGetDecl)

def fcSetLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl fcSetDecl,
    (VecLib.vecIndexMutSigOf .int "fc_vec_index_mut").toSymbolicStub ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fc_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf .int "fc_vec_index_mut").toSymbolicStub fcVecIndexMutFn) ]
    fun _ => none)
  fcSetLocalProg (LLBCSharp.toSymbolicFunDecl fcSetDecl)

def digitsParityLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl digitsParityDecl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.numDigits10Decl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.mod2Decl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("num_digits10", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.numDigits10Decl) Aoc.IntArith.num_digits10),
      ("mod2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.mod2Decl) Aoc.IntArith.mod2) ]
    fun _ => none)
  digitsParityLocalProg (LLBCSharp.toSymbolicFunDecl digitsParityDecl)

def tryCacheGetLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl tryCacheGetDecl,
    LLBCSharp.toSymbolicFunDecl fcGetDecl,
    LLBCSharp.toSymbolicFunDecl hmGetDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fc_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcGetDecl) fc_get),
      ("hm_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmGetDecl) hm_get) ]
    fun _ => none)
  tryCacheGetLocalProg (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl)

def tryCacheSetLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl tryCacheSetDecl,
    LLBCSharp.toSymbolicFunDecl fcSetDecl,
    LLBCSharp.toSymbolicFunDecl hmInsertDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fc_set", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcSetDecl) fc_set),
      ("hm_insert", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmInsertDecl) hm_insert) ]
    fun _ => none)
  tryCacheSetLocalProg (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl)

def splitStoneLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl splitStoneDecl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.pow10Decl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intDivDecl,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("div2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl) Aoc.IntArith.div2),
      ("pow10", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.pow10Decl) Aoc.IntArith.pow10),
      ("int_div", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intDivDecl) Aoc.IntArith.int_div),
      ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl) Aoc.IntArith.int_mod) ]
    fun _ => none)
  splitStoneLocalProg (LLBCSharp.toSymbolicFunDecl splitStoneDecl)

end Declarations

section BlinkCompilation

-- 7f. `is_zero<'0>(x: Int, cache: &'0 mut Vec<Vec<Entry>>) -> Bool`
private def X_IZ : TypedVar := Var.of "x" .int
private def CACHE_IZ : TypedVar := Var.of "cache" (.refMut 0 hmTy)
private def RET_IZ : TypedVar := Var.of "ret" .bool

/-- Tier-2 total zero-test helper `x == 0`. -/
def isZeroDecl : LLBC.FunDecl := {
  name := "is_zero"
  regions := [0]
  params := [X_IZ.decl, CACHE_IZ.decl]
  locals := []
  retVar := RET_IZ
  retTy := .bool
  body := seq [
    RET_IZ.assign_to (X_IZ.copied.eq (i 0)),
    ret
  ]
}

def isZeroLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl isZeroDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  isZeroLocalProg (LLBCSharp.toSymbolicFunDecl isZeroDecl)

-- 8. `blink<'0>(n: Int, i: Int, cache: &'0 mut Vec<Vec<Entry>>, fast_cache: &'0 mut Vec<Int>) -> Int`
private def N_BL : TypedVar := Var.of "n" .int
private def I_BL : TypedVar := Var.of "i" .int
private def CACHE_BL : TypedVar := Var.of "cache" (.refMut 0 hmTy)
private def FC_BL : TypedVar := Var.of "fast_cache" (.refMut 0 intVecTy)
private def R_CACHE_BL : TypedVar := Var.of "r_cache" (.ref 0 hmTy)
private def M_CACHE_BL : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def R_FC_BL : TypedVar := Var.of "r_fc" (.ref 0 intVecTy)
private def M_FC_BL : TypedVar := Var.of "m_fc" (.refMut 0 intVecTy)
private def C_BL : TypedVar := Var.of "c" .bool
private def I1_BL : TypedVar := Var.of "i1" .int
private def NEXT_N_BL : TypedVar := Var.of "next_n" .int
private def DP_BL : TypedVar := Var.of "dp" (.pair .int .bool)
private def NDIGITS_BL : TypedVar := Var.of "ndigits" .int
private def CACHED_BL : TypedVar := Var.of "cached" .int
private def LR_BL : TypedVar := Var.of "lr" (.pair .int .int)
private def SL_BL : TypedVar := Var.of "sl" .int
private def SR_BL : TypedVar := Var.of "sr" .int
private def S_BL : TypedVar := Var.of "s" .int
private def U_BL : TypedVar := Var.of "u_tmp" .unit
private def RET_BL : TypedVar := Var.of "ret" .int

/-- Self-recursive memoized translation of `fn blink` from `adventofcode-rust/2024/day11/src/main.rs:4-43`. -/
def blinkDecl : LLBC.FunDecl := {
  name := "blink"
  regions := [0]
  params := [N_BL.decl, I_BL.decl, CACHE_BL.decl, FC_BL.decl]
  locals := [R_CACHE_BL.decl, M_CACHE_BL.decl, R_FC_BL.decl, M_FC_BL.decl,
             C_BL.decl, I1_BL.decl, NEXT_N_BL.decl,
             DP_BL.decl, NDIGITS_BL.decl, CACHED_BL.decl,
             LR_BL.decl, SL_BL.decl, SR_BL.decl, S_BL.decl, U_BL.decl]
  retVar := RET_BL
  retTy := .int
  body := seq [
    M_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Mut),
    call C_BL "is_zero" [I_BL.copied, M_CACHE_BL.moved],
    ifthen C_BL.copied
      (seq [
        RET_BL.assign_to (i 1),
        ret
      ])
      (seq [
        C_BL.assign_to (N_BL.copied.eq (i 0)),
        ifthen C_BL.copied
          (seq [
            I1_BL.assign_to (I_BL.copied.sub (i 1)),
            M_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Mut),
            M_FC_BL.assign_to (FC_BL.deref.borrowed Mut),
            call RET_BL "blink" [i 1, I1_BL.moved, M_CACHE_BL.moved, M_FC_BL.moved],
            ret
          ])
          (seq [
            call DP_BL "digits_parity" [N_BL.copied],
            NDIGITS_BL.assign_to ((DP_BL.field Fst).copied),
            C_BL.assign_to ((DP_BL.field Snd).copied),
            ifthen C_BL.copied
              (seq [
                R_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Shr),
                R_FC_BL.assign_to (FC_BL.deref.borrowed Shr),
                call CACHED_BL "try_cache_get"
                  [NDIGITS_BL.copied, N_BL.copied, I_BL.copied, R_CACHE_BL.moved, R_FC_BL.moved],
                C_BL.assign_to (CACHED_BL.copied.eq (i (-1))),
                ifthen C_BL.copied
                  (seq [
                    call LR_BL "split_stone" [N_BL.copied, NDIGITS_BL.copied],
                    I1_BL.assign_to (I_BL.copied.sub (i 1)),
                    M_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Mut),
                    M_FC_BL.assign_to (FC_BL.deref.borrowed Mut),
                    call SL_BL "blink" [(LR_BL.field Fst).copied, I1_BL.copied, M_CACHE_BL.moved, M_FC_BL.moved],
                    M_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Mut),
                    M_FC_BL.assign_to (FC_BL.deref.borrowed Mut),
                    call SR_BL "blink" [(LR_BL.field Snd).copied, I1_BL.moved, M_CACHE_BL.moved, M_FC_BL.moved],
                    S_BL.assign_to (SL_BL.moved.add SR_BL.moved),
                    M_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Mut),
                    M_FC_BL.assign_to (FC_BL.deref.borrowed Mut),
                    call U_BL "try_cache_set"
                      [NDIGITS_BL.moved, N_BL.copied, I_BL.copied, S_BL.copied, M_CACHE_BL.moved, M_FC_BL.moved],
                    RET_BL.assign_to S_BL.moved,
                    ret
                  ])
                  (seq [
                    RET_BL.assign_to CACHED_BL.moved,
                    ret
                  ])
              ])
              (seq [
                NEXT_N_BL.assign_to (N_BL.copied.mul (i 2024)),
                I1_BL.assign_to (I_BL.copied.sub (i 1)),
                M_CACHE_BL.assign_to (CACHE_BL.deref.borrowed Mut),
                M_FC_BL.assign_to (FC_BL.deref.borrowed Mut),
                call RET_BL "blink" [NEXT_N_BL.moved, I1_BL.moved, M_CACHE_BL.moved, M_FC_BL.moved],
                ret
              ])
          ])
      ])
  ]
}

def blinkLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl blinkDecl,
    LLBCSharp.toSymbolicFunDecl isZeroDecl,
    LLBCSharp.toSymbolicFunDecl digitsParityDecl,
    LLBCSharp.toSymbolicFunDecl tryCacheGetDecl,
    LLBCSharp.toSymbolicFunDecl splitStoneDecl,
    LLBCSharp.toSymbolicFunDecl tryCacheSetDecl ]

section BlinkOnly

attribute [local instance 10] ITree.instSubeffectEmpty
attribute [local instance 10] ITree.instSubeffectSum
attribute [local instance 600] ITree.instSubeffectInr

def is_zero_opaque (p : Int × List (VecLib.tyModel bucketTy).LeanTy) :
    ITree (BaseE ⊕ₑ EmptyE.{0})
      (Bool × (Unit → ITree (BaseE ⊕ₑ EmptyE.{0}) (List (VecLib.tyModel bucketTy).LeanTy))) :=
  @Int.casesOn.{1}
    (fun _ => ITree (BaseE ⊕ₑ EmptyE.{0})
      (Bool × (Unit → ITree (BaseE ⊕ₑ EmptyE.{0}) (List (VecLib.tyModel bucketTy).LeanTy))))
    p.1
    (fun n => is_zero (Int.ofNat n, p.2))
    (fun n => is_zero (Int.negSucc n, p.2))

theorem is_zero_opaque_eq : is_zero_opaque = is_zero := by
  funext ⟨x, c⟩; cases x <;> rfl

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 2048 in
#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("is_zero", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl isZeroDecl) is_zero_opaque),
      ("digits_parity", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl digitsParityDecl) digits_parity),
      ("try_cache_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl) try_cache_get),
      ("split_stone", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl splitStoneDecl) split_stone),
      ("try_cache_set", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl) try_cache_set) ]
    fun _ => none)
  blinkLocalProg (LLBCSharp.toSymbolicFunDecl blinkDecl)

end BlinkOnly

private theorem subeffect_inr_eq_sumInr {F : Type} {Args Ret : F → Type} :
    (@ITree.instSubeffectInr (BaseE ⊕ₑ EmptyE) (BaseE ⊕ₑ EmptyE) (CallE F Args Ret)
      ITree.instSubeffectRefl) =
    (@ITree.instSubeffectSum BaseE EmptyE (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ EmptyE))
      (@ITree.instSubeffectInr _ _ _ (@ITree.instSubeffectInl _ _ _ ITree.instSubeffectRefl))
      (@ITree.instSubeffectInr _ _ _ (@ITree.instSubeffectInr _ _ _ ITree.instSubeffectRefl))) := by
  change ({ map := _ } : Subeffect _ _) = { map := _ }
  congr 1; funext x; rcases x with b | e
  · rfl
  · exact PEmpty.elim e

private theorem noUnwindCallWith_translate_instInr {F : Type} {Args Ret : F → Type}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    {t : ITree (BaseE ⊕ₑ EmptyE) R} (ht : LLBCSharp.ITree.NoUnwindWith P t) :
    LLBCSharp.ITree.NoUnwindCallWith Q P
      (@ITree.translate _ _ (@ITree.instSubeffectInr (BaseE ⊕ₑ EmptyE) (BaseE ⊕ₑ EmptyE)
        (CallE F Args Ret) ITree.instSubeffectRefl) _ t) := by
  rw [subeffect_inr_eq_sumInr]
  exact LLBCSharp.noUnwindCallWith_translate_inr (F := F) (Args := Args) (Ret := Ret) (E := EmptyE) ht

theorem blink_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind blink := by
  refine LLBCSharp.deepNoUnwind_mrec_unit blink_body fun args => ?_
  unfold blink_body
  rw [is_zero_opaque_eq]
  apply LLBCSharp.noUnwindCallWith_later
  refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (is_zero_noUnwind _)) fun cb hcb => ?_
  apply LLBCSharp.noUnwindCallWith_ite
  · refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hcb.2 ())) fun c0 _ => ?_
    exact LLBCSharp.noUnwindCallWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret (LLBCSharp.PureDeepNoUnwind.all_deep _)⟩
  · apply LLBCSharp.noUnwindCallWith_ite
    · refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hcb.2 ())) fun c0 _ => ?_
      refine LLBCSharp.noUnwindCallWith_bind (LLBCSharp.noUnwindCallWith_call _ _) fun rb hrb => ?_
      refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hrb.2 ())) fun p _ => ?_
      exact LLBCSharp.noUnwindCallWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret (LLBCSharp.PureDeepNoUnwind.all_deep _)⟩
    · apply LLBCSharp.noUnwindCallWith_later
      refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (digits_parity_noUnwind _)) fun dp _ => ?_
      apply LLBCSharp.noUnwindCallWith_ite
      · refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hcb.2 ())) fun c0 _ => ?_
        apply LLBCSharp.noUnwindCallWith_later
        refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (try_cache_get_noUnwind _)) fun cv _ => ?_
        apply LLBCSharp.noUnwindCallWith_ite
        · apply LLBCSharp.noUnwindCallWith_later
          refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (split_stone_noUnwind _)) fun lr _ => ?_
          refine LLBCSharp.noUnwindCallWith_bind (LLBCSharp.noUnwindCallWith_call _ _) fun rb1 hrb1 => ?_
          refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hrb1.2 ())) fun p1 _ => ?_
          refine LLBCSharp.noUnwindCallWith_bind (LLBCSharp.noUnwindCallWith_call _ _) fun rb2 hrb2 => ?_
          refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hrb2.2 ())) fun p2 _ => ?_
          apply LLBCSharp.noUnwindCallWith_later
          refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (try_cache_set_noUnwind _)) fun cs hcs => ?_
          refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hcs.2 ())) fun p3 _ => ?_
          exact LLBCSharp.noUnwindCallWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret (LLBCSharp.PureDeepNoUnwind.all_deep _)⟩
        · exact LLBCSharp.noUnwindCallWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret (LLBCSharp.PureDeepNoUnwind.all_deep _)⟩
      · refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hcb.2 ())) fun c0 _ => ?_
        refine LLBCSharp.noUnwindCallWith_bind (LLBCSharp.noUnwindCallWith_call _ _) fun rb hrb => ?_
        refine LLBCSharp.noUnwindCallWith_bind (noUnwindCallWith_translate_instInr (hrb.2 ())) fun p _ => ?_
        exact LLBCSharp.noUnwindCallWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret (LLBCSharp.PureDeepNoUnwind.all_deep _)⟩

-- 9. `blink_list<'0>(stones: &'0 Vec<Int>, blinks: Int, cache: &'0 mut Vec<Vec<Entry>>, fast_cache: &'0 mut Vec<Int>) -> Int`
private def STONES_BLI : TypedVar := Var.of "stones" (.ref 0 intVecTy)
private def BLINKS_BLI : TypedVar := Var.of "blinks" .int
private def CACHE_BLI : TypedVar := Var.of "cache" (.refMut 0 hmTy)
private def FC_BLI : TypedVar := Var.of "fast_cache" (.refMut 0 intVecTy)
private def R_STONES_BLI : TypedVar := Var.of "r_stones" (.ref 0 intVecTy)
private def M_CACHE_BLI : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def M_FC_BLI : TypedVar := Var.of "m_fc" (.refMut 0 intVecTy)
private def LEN_BLI : TypedVar := Var.of "len" .int
private def IDX_BLI : TypedVar := Var.of "idx" .int
private def TOTAL_BLI : TypedVar := Var.of "total" .int
private def STONE_REF_BLI : TypedVar := Var.of "stone_ref" (.ref 0 .int)
private def STONE_BLI : TypedVar := Var.of "stone" .int
private def CNT_BLI : TypedVar := Var.of "cnt" .int
private def C_BLI : TypedVar := Var.of "c" .bool
private def RET_BLI : TypedVar := Var.of "ret" .int

/-- Accumulates `blink(stones[idx], blinks, &mut *cache, &mut *fast_cache)` over all `stones`
    (`adventofcode-rust/2024/day11/src/main.rs:55-63`). -/
def blinkListDecl : LLBC.FunDecl := {
  name := "blink_list"
  regions := [0]
  params := [STONES_BLI.decl, BLINKS_BLI.decl, CACHE_BLI.decl, FC_BLI.decl]
  locals := [R_STONES_BLI.decl, M_CACHE_BLI.decl, M_FC_BLI.decl,
             LEN_BLI.decl, IDX_BLI.decl, TOTAL_BLI.decl,
             STONE_REF_BLI.decl, STONE_BLI.decl, CNT_BLI.decl, C_BLI.decl]
  retVar := RET_BLI
  retTy := .int
  body := seq [
    R_STONES_BLI.assign_to (STONES_BLI.deref.borrowed Shr),
    call LEN_BLI "fc_vec_len" [R_STONES_BLI.moved],
    IDX_BLI.assign_to (i 0),
    TOTAL_BLI.assign_to (i 0),
    looping (seq [
      C_BLI.assign_to (LEN_BLI.copied.le IDX_BLI.copied),
      ifthen C_BLI.copied
        (break_n 0)
        (seq [
          R_STONES_BLI.assign_to (STONES_BLI.deref.borrowed Shr),
          callUnwind STONE_REF_BLI "fc_vec_index" [R_STONES_BLI.moved, IDX_BLI.copied] abort,
          STONE_BLI.assign_to (STONE_REF_BLI.deref.copied),
          M_CACHE_BLI.assign_to (CACHE_BLI.deref.borrowed Mut),
          M_FC_BLI.assign_to (FC_BLI.deref.borrowed Mut),
          call CNT_BLI "blink" [STONE_BLI.moved, BLINKS_BLI.copied, M_CACHE_BLI.moved, M_FC_BLI.moved],
          TOTAL_BLI.assign_to (TOTAL_BLI.copied.add CNT_BLI.moved),
          IDX_BLI.assign_to (IDX_BLI.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_BLI.assign_to TOTAL_BLI.moved,
    ret
  ]
}

def blinkListLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl blinkListDecl,
    (VecLib.vecLenSigOf .int "fc_vec_len").toSymbolicStub,
    (VecLib.vecIndexSigOf .int "fc_vec_index").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl blinkDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fc_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf .int "fc_vec_len").toSymbolicStub fcVecLenFn),
      ("fc_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf .int "fc_vec_index").toSymbolicStub fcVecIndexFn),
      ("blink", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl blinkDecl) blink) ]
    fun _ => none)
  blinkListLocalProg (LLBCSharp.toSymbolicFunDecl blinkListDecl)

-- 10. `main() -> Unit`
private def CACHE_M : TypedVar := Var.of "cache" hmTy
private def FC_M : TypedVar := Var.of "fast_cache" intVecTy
private def STONES_M : TypedVar := Var.of "stones" intVecTy
private def R_STONES_M : TypedVar := Var.of "r_stones" (.ref 0 intVecTy)
private def M_STONES_M : TypedVar := Var.of "m_stones" (.refMut 0 intVecTy)
private def M_CACHE_M : TypedVar := Var.of "m_cache" (.refMut 0 hmTy)
private def M_FC_M : TypedVar := Var.of "m_fc" (.refMut 0 intVecTy)
private def ANS_M : TypedVar := Var.of "ans" .int
private def C_M : TypedVar := Var.of "c" .bool
private def U_M : TypedVar := Var.of "u_tmp" .unit
private def RET_M : TypedVar := Var.of "ret" .unit

/-- Entry point allocating `cache` (16 buckets), `fast_cache` (`750,000` entries),
    and `stones = [125, 17]`, computing `blink_list(&stones, 6, &mut cache, &mut fast_cache)`,
    asserting `ans == 22`, and freeing all dynamic vectors with zero heap leaks. -/
def mainDecl : LLBC.FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [CACHE_M.decl, FC_M.decl, STONES_M.decl, R_STONES_M.decl, M_STONES_M.decl,
             M_CACHE_M.decl, M_FC_M.decl, ANS_M.decl, C_M.decl, U_M.decl]
  retVar := RET_M
  retTy := .unit
  body := seq [
    call CACHE_M "hm_new" [],
    call FC_M "fc_new" [],
    call STONES_M "fc_vec_new" [],
    M_STONES_M.assign_to (STONES_M.borrowed Mut),
    call U_M "fc_vec_push" [M_STONES_M.moved, i 125],
    M_STONES_M.assign_to (STONES_M.borrowed Mut),
    call U_M "fc_vec_push" [M_STONES_M.moved, i 17],
    R_STONES_M.assign_to (STONES_M.borrowed Shr),
    M_CACHE_M.assign_to (CACHE_M.borrowed Mut),
    M_FC_M.assign_to (FC_M.borrowed Mut),
    call ANS_M "blink_list" [R_STONES_M.moved, i 6, M_CACHE_M.moved, M_FC_M.moved],
    C_M.assign_to (ANS_M.copied.eq (i 22)),
    assert_ C_M.copied,
    call U_M "fc_vec_free" [STONES_M.moved],
    call U_M "fc_vec_free" [FC_M.moved],
    call U_M "hm_free" [CACHE_M.moved],
    RET_M.assign_to u,
    ret
  ]
}

def mainLocalProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl mainDecl,
    LLBCSharp.toSymbolicFunDecl hmNewDecl,
    LLBCSharp.toSymbolicFunDecl fcNewDecl,
    (VecLib.vecNewSigOf .int "fc_vec_new").toSymbolicStub,
    (VecLib.vecPushSigOf .int "fc_vec_push").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl blinkListDecl,
    (VecLib.vecFreeSigOf .int "fc_vec_free").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl hmFreeDecl ]

#compile_llbc (eff := EmptyE) (externMayUnwind := mayUnwindSub)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_new", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmNewDecl) hm_new),
      ("fc_new", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcNewDecl) fc_new),
      ("fc_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .int "fc_vec_new").toSymbolicStub fcVecNewFn),
      ("fc_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "fc_vec_push").toSymbolicStub fcVecPushFn),
      ("blink_list", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl blinkListDecl) blink_list),
      ("fc_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .int "fc_vec_free").toSymbolicStub fcVecFreeFn),
      ("hm_free", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFreeDecl) hm_free) ]
    fun _ => none)
  mainLocalProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def aoc2024Day11Decls : LLBC.Prog :=
  [hmNewDecl, hmFreeDecl, bucketGetDecl, hmGetDecl, hmInsertDecl,
   fcNewDecl, fcGetDecl, fcSetDecl, digitsParityDecl, tryCacheGetDecl,
   tryCacheSetDecl, splitStoneDecl, isZeroDecl, blinkDecl, blinkListDecl, mainDecl]

def safeFuns : LLBC.Prog :=
  Aoc.IntArith.intArithDecls ++ aoc2024Day11Decls

end BlinkCompilation

/-! ## Section 3: Universal `wpPure` Correctness & Panic-Freedom (`wp_blink` & `wp_blink_list`) -/

section WPSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private theorem wpPure_later_intro {R : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]
  imodintro
  inext
  exact h

private theorem wpPure_catchUnwind {α : Type}
    (t : ITree (BaseE ⊕ₑ EmptyE) α) (Q : α → Prop)
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (Φ : α ⊕ PUnit → IProp GF) :
    (∀ x, ⌜Q x⌝ -∗ Φ (.inl x)) ⊢ wpPure ⊤ t.catchUnwind Φ := by
  dsimp only [wpPure, ITree.Iris.wp, ITree.Iris.wpWith] at ht ⊢
  rw [ITree.Iris.wpWithAbort_catchUnwind_eq]
  iintro HΦ
  ihave Ht := ht
  iapply (ITree.Iris.wpWithAbort_wand_fupd (MSpecs := MagicSpecs.empty) (M := ⊤)) $$ [] [] [HΦ] Ht
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro %x %hx; imodintro; iapply HΦ; ipureintro; exact hx

private theorem wpPure_bind_pure {A B : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) A} {k : A → ITree (BaseE ⊕ₑ EmptyE) B}
    {Q : A → Prop} {Φ : B → IProp GF}
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (hk : ∀ x, Q x → ⊢@{IProp GF} wpPure ⊤ (k x) Φ) :
    ⊢@{IProp GF} wpPure ⊤ (ITree.bind t k) Φ := by
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜Q x⌝)))
  · iintro %x %hx; istop; exact hk x hx
  · exact ht

private theorem wpPure_bind_iprop {A B : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) A} {k : A → ITree (BaseE ⊕ₑ EmptyE) B}
    {Ψ : A → IProp GF} {Φ : B → IProp GF}
    (ht : ⊢@{IProp GF} wpPure ⊤ t Ψ)
    (hk : ∀ x, Ψ x ⊢ wpPure ⊤ (k x) Φ) :
    ⊢@{IProp GF} wpPure ⊤ (ITree.bind t k) Φ := by
  wp_bind
  iapply (wpWith_wand (Φ₁ := Ψ))
  · iintro %x Hx; istop; exact hk x
  · exact ht

private theorem wpPure_wand_entails {A B : Type}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ EmptyE) A}
    {k : A → ITree (BaseE ⊕ₑ EmptyE) B}
    {Q : A → Prop} {Φ : B → IProp GF}
    (ht : P ⊢ wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (hk : ∀ x, Q x → ⊢@{IProp GF} wpPure ⊤ (k x) Φ) :
    P ⊢ wpPure ⊤ (ITree.bind t k) Φ := by
  iintro HP
  ihave Ht := ht $$ HP
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜Q x⌝))) $$ [] Ht
  iintro %x %hx; istop; exact hk x hx

private theorem wpPure_catchUnwind_bind {α β : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) α} {Q : α → Prop}
    {k : α ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) β} {Φ : β → IProp GF}
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (hk : ∀ x, Q x → ⊢@{IProp GF} wpPure ⊤ (k (.inl x)) Φ) :
    ⊢@{IProp GF} wpPure ⊤ (ITree.bind t.catchUnwind k) Φ := by
  wp_bind
  iapply (wpPure_catchUnwind t Q ht)
  iintro %x %hx; istop; exact hk x hx

private theorem wp_loop_inv_apply {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ EmptyE) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF)
    (hstep : ⊢ ∀ a, I a -∗ wpPure ⊤ (body a)
      (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : ⊢ I a₀) :
    ⊢ wpPure ⊤ (ITree.loop body a₀) Φ := by
  iapply (ITree.Iris.wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I body a₀ Φ)
  · iintro !>; istop; exact hstep
  · iapply hinit

theorem fcVecIndexFn_ok {xs : List Int} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    fcVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [fcVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem fcVecIndexMutFn_ok {xs : List Int} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    fcVecIndexMutFn (xs, idx) =
      .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [fcVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem entVecIndexFn_ok {xs : List Entry} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    entVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [entVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem hmVecIndexFn_ok {xs : List (List Entry)} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    hmVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [hmVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem hmVecIndexMutFn_ok {xs : List (List Entry)} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    hmVecIndexMutFn (xs, idx) =
      .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [hmVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem wp_hm_new :
    ⊢@{IProp GF} wpPure ⊤ (hm_new ()) (fun cache => iprop(⌜HashMapValid cache⌝)) := by
  unfold hm_new
  apply wpPure_later_intro
  dsimp only [hmVecNewFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b => iprop(⌜HashMapValid b.2.2.1⌝)))
  · iintro %b %hb; erw [wpPure_ret]; imodintro; ipureintro; exact hb
  · istop
    refine wp_loop_inv_apply
      (fun a => iprop(⌜0 ≤ a.1 ∧ a.1 ≤ 16 ∧ a.2.1 = List.replicate a.1.toNat []⌝)) _ _ _ ?_ ?_
    · iintro %a %hinv
      rcases hinv with ⟨hb0, hble, hrep⟩
      by_cases hge : (16 : Int) ≤ a.1
      · simp only [hge, ↓reduceIte]
        erw [wpPure_ret]; imodintro; ipureintro
        exact hashmap_init_done hble hge hrep
      · simp only [hge, ↓reduceIte]
        iapply wpPure_later_intro
        dsimp only [entVecNewFn, hmVecPushFn]
        erw [ITree.bind_ret]
        iapply wpPure_later_intro
        erw [ITree.bind_ret, ITree.bind_ret, wpPure_ret]
        imodintro; inext; ipureintro
        exact hashmap_init_step hb0 (by omega) hrep
    · ipureintro; exact ⟨by decide, by decide, rfl⟩

theorem wp_hm_free (cache : List (List Entry)) :
    ⊢@{IProp GF} wpPure ⊤ (hm_free cache) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [hm_free]
  refine wpPure_bind_pure (Q := fun _ => True) ?_ ?_
  · refine wp_loop_inv_apply (fun _ => iprop(⌜True⌝)) _ _ _ ?_ ?_
    · iintro %a %_
      istop; apply wpPure_later_intro
      dsimp only [hmVecPopFn]
      by_cases hnil : a.1 = []
      · simp only [hnil, ↓reduceDIte]
        erw [ITree.bind_ret, ITree.bind_ret, wpPure_ret]
        imodintro; ipureintro; trivial
      · simp only [hnil, ↓reduceDIte]
        erw [ITree.bind_ret, ITree.bind_ret]
        dsimp only
        apply wpPure_later_intro
        dsimp only [entVecFreeFn]
        erw [ITree.bind_ret, wpPure_ret]
        imodintro; inext; ipureintro; trivial
    · ipureintro; trivial
  · intro _ _
    apply wpPure_later_intro
    dsimp only [hmVecFreeFn]
    erw [ITree.bind_ret, wpPure_ret]
    imodintro; ipureintro; rfl

theorem wp_fc_new :
    ⊢@{IProp GF} wpPure ⊤ (fc_new ()) (fun fc => iprop(⌜FastCacheValid fc⌝)) := by
  dsimp only [fc_new]
  apply wpPure_later_intro
  dsimp only [fcVecNewFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b => iprop(⌜FastCacheValid b.2.1⌝)))
  · iintro %b %hb; erw [wpPure_ret]; imodintro; ipureintro; exact hb
  · istop
    refine wp_loop_inv_apply
      (fun a => iprop(⌜0 ≤ a.2.1 ∧ a.2.1 ≤ 750000 ∧ a.1 = List.replicate a.2.1.toNat (-1)⌝))
      _ _ _ ?_ ?_
    · iintro %a %hinv
      rcases hinv with ⟨hk0, hkle, hrep⟩
      by_cases hge : (750000 : Int) ≤ a.2.1
      · simp only [hge, ↓reduceIte]
        erw [wpPure_ret]; imodintro; ipureintro
        exact fast_cache_init_done hkle hge hrep
      · simp only [hge, ↓reduceIte]
        istop; apply wpPure_later_intro
        dsimp only [fcVecPushFn]
        erw [ITree.bind_ret, ITree.bind_ret, wpPure_ret]
        imodintro; inext; ipureintro
        exact fast_cache_init_step hk0 (by omega) hrep
    · ipureintro; exact ⟨by decide, by decide, rfl⟩

theorem wp_fc_get (fc : List Int) (n i : Int)
    (hfc : FastCacheValid fc) (hn : 0 < n)
    (hd : (Nat.digits10Len n.toNat : Int) < 5) (hi1 : 1 ≤ i) (hi75 : i ≤ 75) :
    ⊢@{IProp GF} wpPure ⊤ (fc_get (fc, n, i))
      (fun v => iprop(⌜v ≠ -1 → v = (blinkSpec n.toNat i.toNat : Int)⌝)) := by
  dsimp only [fc_get]
  apply wpPure_later_intro
  have ⟨hidx0, _, _⟩ := fast_cache_idx_bounds hn hd hi1 hi75
  have ⟨hlt, hlook⟩ := hfc.lookup hn hd hi1 hi75 rfl
  erw [fcVecIndexFn_ok hidx0 hlt, LeanDev.ITree.catchUnwind_ret, ITree.bind_ret, wpPure_ret]
  imodintro; ipureintro; exact hlook

theorem wp_fc_set (fc : List Int) (n i s : Int)
    (hfc : FastCacheValid fc) (hn : 0 < n)
    (hd : (Nat.digits10Len n.toNat : Int) < 5) (hi1 : 1 ≤ i) (hi75 : i ≤ 75)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    ⊢@{IProp GF} wpPure ⊤ (fc_set (fc, n, i, s))
      (fun rb => iprop(∀ u, wpPure ⊤ (rb.2 u) (fun fc' => iprop(⌜FastCacheValid fc'⌝)))) := by
  dsimp only [fc_set]
  apply wpPure_later_intro
  have ⟨hidx0, _, _⟩ := fast_cache_idx_bounds hn hd hi1 hi75
  have hlt := hfc.idx_lt hn hd hi1 hi75 rfl
  erw [fcVecIndexMutFn_ok hidx0 hlt, ITree.bind_ret]
  dsimp only
  erw [ITree.bind_ret, wpPure_ret]
  imodintro
  iintro %u
  erw [wpPure_ret]; imodintro; ipureintro
  exact hfc.set hn hd hi1 hi75 rfl hs

theorem wp_bucket_get (bkt : List Entry) (n i : Int) (hbkt : BucketValid bkt) :
    ⊢@{IProp GF} wpPure ⊤ (bucket_get (bkt, n, i))
      (fun opt => iprop(⌜∀ v, opt = .inr v → v = (blinkSpec n.toNat i.toNat : Int)⌝)) := by
  dsimp only [bucket_get]
  apply wpPure_later_intro
  dsimp only [entVecLenFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun
    | .inl a => iprop(⌜(∃ m, a.2.2 [] = ITree.ret m) ∧
        (∀ v, a.1.2.2.2.2.2.2.2.2.1 = .inr v → v = (blinkSpec n.toNat i.toNat : Int))⌝)
    | .inr b => iprop(⌜∀ v, b.1.2.2.2.2.2.2.1 = .inr v → v = (blinkSpec n.toNat i.toNat : Int)⌝)))
  · iintro %out Hout
    rcases out with ⟨a1, a21, a22⟩ | b
    · irevert Hout; iintro %hout
      dsimp only at hout ⊢
      rcases hout with ⟨⟨m, hm⟩, hv⟩
      rw [hm]
      erw [ITree.bind_ret, wpPure_ret]
      imodintro; ipureintro; exact hv
    · irevert Hout; iintro %hv
      dsimp only
      erw [wpPure_ret]; imodintro; ipureintro; exact hv
  · istop
    refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.1 = bkt ∧ a.1.2.1 = i ∧ a.1.2.2.2.1 = (bkt.length : Int) ∧
        a.1.2.2.2.2.1 = n ∧ 0 ≤ a.1.2.2.1 ∧ a.1.2.2.1 ≤ (bkt.length : Int)⌝)) _ _ _ ?_ ?_
    · iintro %a %hinv
      rcases hinv with ⟨hb, hi_eq, hlen_eq, hn_eq, hidx0, hidx_le⟩
      by_cases hdone : a.1.2.2.2.1 ≤ a.1.2.2.1
      · simp only [hdone, ↓reduceIte]
        erw [wpPure_ret]; imodintro; ipureintro
        intro v hcontr; cases hcontr
      · simp only [hdone, ↓reduceIte]
        have hlt : a.1.2.2.1.toNat < bkt.length := by omega
        istop; apply wpPure_later_intro
        erw [hb, entVecIndexFn_ok hidx0 hlt, LeanDev.ITree.catchUnwind_ret, ITree.bind_ret]
        dsimp only
        by_cases hk1 : (bkt[a.1.2.2.1.toNat]'hlt).1.1 = a.1.2.2.2.2.1
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : (bkt[a.1.2.2.1.toNat]'hlt).1.2 = a.1.2.1
          · simp only [hk2, ↓reduceIte]
            erw [wpPure_ret]; imodintro; ipureintro
            refine ⟨⟨_, rfl⟩, fun v hv => ?_⟩
            injection hv with hv_eq
            rw [← hv_eq]
            exact hbkt.getElem_fst_snd hlt (hk1.trans hn_eq) (hk2.trans hi_eq)
          · simp only [hk2, ↓reduceIte]
            erw [wpPure_ret]; imodintro; inext; ipureintro
            dsimp only
            exact ⟨rfl, hi_eq, hlen_eq, hn_eq, by omega, by omega⟩
        · simp only [hk1, ↓reduceIte]
          erw [wpPure_ret]; imodintro; inext; ipureintro
          dsimp only
          exact ⟨rfl, hi_eq, hlen_eq, hn_eq, by omega, by omega⟩
    · ipureintro
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩

theorem wp_hm_get (cache : List (List Entry)) (n i : Int)
    (hm : HashMapValid cache) (hn : 0 ≤ n) (hi : 0 ≤ i) :
    ⊢@{IProp GF} wpPure ⊤ (hm_get (cache, n, i))
      (fun opt => iprop(⌜∀ v, opt = .inr v → v = (blinkSpec n.toNat i.toNat : Int)⌝)) := by
  dsimp only [hm_get]
  apply wpPure_later_intro
  have hhash := int_pair_hash_bounds (k := (n, i)) hn hi
  dsimp only at hhash
  rcases hhash with ⟨hh0, hb0, _, hb_lt16⟩
  refine wpPure_catchUnwind_bind (Aoc.IntArith.wp_int_mod (n * 131 + i) 16 hh0 (by decide)) ?_
  intro b hb_eq; subst hb_eq
  dsimp only
  apply wpPure_later_intro
  have hb_lt : ((n * 131 + i) % 16).toNat < cache.length := hm.bucket_lt hb_lt16
  erw [hmVecIndexFn_ok hb0 hb_lt, LeanDev.ITree.catchUnwind_ret, ITree.bind_ret]
  dsimp only
  apply wpPure_later_intro
  refine wpPure_bind_pure (wp_bucket_get _ n i (hm.bucketValid hb_lt)) fun opt hopt => ?_
  erw [wpPure_ret]; imodintro; ipureintro; exact hopt

theorem wp_hm_insert (cache : List (List Entry)) (n i s : Int)
    (hm : HashMapValid cache) (hn : 0 ≤ n) (hi : 0 ≤ i)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    ⊢@{IProp GF} wpPure ⊤ (hm_insert (cache, n, i, s))
      (fun rb => iprop(∀ u, wpPure ⊤ (rb.2 u) (fun cache' => iprop(⌜HashMapValid cache'⌝)))) := by
  dsimp only [hm_insert]
  apply wpPure_later_intro
  have hhash := int_pair_hash_bounds (k := (n, i)) hn hi
  dsimp only at hhash
  rcases hhash with ⟨hh0, hb0, _, hb_lt16⟩
  refine wpPure_catchUnwind_bind (Aoc.IntArith.wp_int_mod (n * 131 + i) 16 hh0 (by decide)) ?_
  intro b hb_eq; subst hb_eq
  dsimp only
  apply wpPure_later_intro
  have hb_lt : ((n * 131 + i) % 16).toNat < cache.length := hm.bucket_lt hb_lt16
  erw [hmVecIndexMutFn_ok hb0 hb_lt, ITree.bind_ret]
  dsimp only
  apply wpPure_later_intro
  dsimp only [entVecPushFn]
  erw [ITree.bind_ret, ITree.bind_ret, ITree.bind_ret, wpPure_ret]
  imodintro
  iintro %u
  erw [wpPure_ret]; imodintro; ipureintro
  exact hm.push_entry hb_lt hn hi hs

theorem wp_digits_parity (n : Int) (hn : 1 ≤ n) :
    ⊢@{IProp GF} wpPure ⊤ (digits_parity n)
      (fun dp => iprop(⌜dp.1 = (Nat.digits10Len n.toNat : Int) ∧ dp.2 = decide (dp.1 % 2 = 0)⌝)) := by
  dsimp only [digits_parity]
  apply wpPure_later_intro
  wp_bind
  iapply (wpPure_catchUnwind _ _ (Aoc.IntArith.wp_num_digits10 n hn))
  iintro %d %hd
  have ⟨_, hd0, _⟩ := digits10Len_int_nonneg_bounds hd
  dsimp only
  istop; apply wpPure_later_intro
  wp_bind
  iapply (wpPure_catchUnwind _ _ (Aoc.IntArith.wp_mod2 d hd0))
  iintro %rem2 %hrem2
  dsimp only
  erw [wpPure_ret]; imodintro; ipureintro
  exact ⟨hd, by rw [hrem2]⟩

theorem wp_try_cache_get (d n i : Int) (cache : List (List Entry)) (fc : List Int)
    (hm : HashMapValid cache) (hfc : FastCacheValid fc)
    (hn : 0 < n) (hi : 1 ≤ i) (hd : d = (Nat.digits10Len n.toNat : Int)) :
    ⊢@{IProp GF} wpPure ⊤ (try_cache_get (d, n, i, cache, fc))
      (fun v => iprop(⌜v ≠ -1 → v = (blinkSpec n.toNat i.toNat : Int)⌝)) := by
  dsimp only [try_cache_get]
  by_cases hd4 : d ≤ 4
  · simp only [hd4, ↓reduceIte]
    by_cases hi75 : i ≤ 75
    · simp only [hi75, ↓reduceIte]
      apply wpPure_later_intro
      refine wpPure_bind_pure (wp_fc_get fc n i hfc hn (by omega) hi hi75) fun v hv => ?_
      erw [wpPure_ret]; imodintro; ipureintro; exact hv
    · simp only [hi75, ↓reduceIte]
      apply wpPure_later_intro
      refine wpPure_bind_pure (wp_hm_get cache n i hm (by omega) (by omega)) fun opt hopt => ?_
      rcases opt with _ | b
      · erw [wpPure_ret]; imodintro; ipureintro; intro hne; exact absurd rfl hne
      · erw [wpPure_ret]; imodintro; ipureintro; intro _; exact hopt b rfl
  · simp only [hd4, ↓reduceIte]
    apply wpPure_later_intro
    refine wpPure_bind_pure (wp_hm_get cache n i hm (by omega) (by omega)) fun opt hopt => ?_
    rcases opt with _ | b
    · erw [wpPure_ret]; imodintro; ipureintro; intro hne; exact absurd rfl hne
    · erw [wpPure_ret]; imodintro; ipureintro; intro _; exact hopt b rfl

theorem wp_try_cache_set (d n i s : Int) (cache : List (List Entry)) (fc : List Int)
    (hm : HashMapValid cache) (hfc : FastCacheValid fc)
    (hn : 0 < n) (hi : 1 ≤ i) (hd : d = (Nat.digits10Len n.toNat : Int))
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    ⊢@{IProp GF} wpPure ⊤ (try_cache_set (d, n, i, s, cache, fc))
      (fun rb => iprop(∀ u, wpPure ⊤ (rb.2 u)
        (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))) := by
  dsimp only [try_cache_set]
  by_cases hd4 : d ≤ 4
  · simp only [hd4, ↓reduceIte]
    by_cases hi75 : i ≤ 75
    · simp only [hi75, ↓reduceIte]
      apply wpPure_later_intro
      refine wpPure_bind_iprop (wp_fc_set fc n i s hfc hn (by omega) hi hi75 hs) fun rb => ?_
      iintro Hrb
      ispecialize Hrb $$ %()
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun fc' => iprop(⌜FastCacheValid fc'⌝))) $$ [] Hrb
      iintro %fc' %hfc'
      erw [wpPure_ret]; imodintro; iintro %u
      erw [wpPure_ret]; imodintro; ipureintro
      exact ⟨hm, hfc'⟩
    · simp only [hi75, ↓reduceIte]
      apply wpPure_later_intro
      refine wpPure_bind_iprop (wp_hm_insert cache n i s hm (by omega) (by omega) hs) fun ⟨_, back⟩ => ?_
      dsimp only
      refine wpPure_wand_entails (Q := HashMapValid) (BI.forall_elim ()) fun cache' hm' => ?_
      erw [wpPure_ret]; imodintro; iintro %u
      erw [wpPure_ret]; imodintro; ipureintro
      exact ⟨hm', hfc⟩
  · simp only [hd4, ↓reduceIte]
    apply wpPure_later_intro
    refine wpPure_bind_iprop (wp_hm_insert cache n i s hm (by omega) (by omega) hs) fun ⟨_, back⟩ => ?_
    dsimp only
    refine wpPure_wand_entails (Q := HashMapValid) (BI.forall_elim ()) fun cache' hm' => ?_
    erw [wpPure_ret]; imodintro; iintro %u
    erw [wpPure_ret]; imodintro; ipureintro
    exact ⟨hm', hfc⟩

theorem wp_split_stone (n i d : Int)
    (hi : 0 < i) (hn : 0 < n) (hd : d = (Nat.digits10Len n.toNat : Int)) (heven : d % 2 = 0) :
    ⊢@{IProp GF} wpPure ⊤ (split_stone (n, d))
      (fun lr => iprop(⌜0 ≤ lr.1 ∧ 0 ≤ lr.2 ∧
        (blinkSpec n.toNat i.toNat : Int) =
          (blinkSpec lr.1.toNat (i - 1).toNat : Int) +
            (blinkSpec lr.2.toNat (i - 1).toNat : Int)⌝)) := by
  dsimp only [split_stone]
  apply wpPure_later_intro
  have ⟨_, hd0, hhalf0⟩ := digits10Len_int_nonneg_bounds hd
  refine wpPure_catchUnwind_bind (Aoc.IntArith.wp_div2 d hd0) fun half hhalf => ?_
  subst hhalf
  dsimp only
  apply wpPure_later_intro
  refine wpPure_catchUnwind_bind (Aoc.IntArith.wp_pow10 (d / 2) hhalf0) fun mask hmask => ?_
  have ⟨hmask1, hdiv0, hmod0, hrec⟩ := blinkSpec_int_even hi hn hd heven hmask
  dsimp only
  apply wpPure_later_intro
  refine wpPure_catchUnwind_bind (Aoc.IntArith.wp_int_div n mask (by omega) hmask1) fun q hq => ?_
  dsimp only
  apply wpPure_later_intro
  refine wpPure_catchUnwind_bind (Aoc.IntArith.wp_int_mod n mask (by omega) hmask1) fun r hr => ?_
  erw [wpPure_ret]; imodintro; ipureintro
  rw [hq, hr]
  exact ⟨hdiv0, hmod0, hrec⟩

section BlinkUnfold

attribute [local instance 10] ITree.instSubeffectEmpty
attribute [local instance 10] ITree.instSubeffectSum
attribute [local instance 600] ITree.instSubeffectInr

private theorem blink_unfold_zero_blinks (n : Int) (cache : List (List Entry)) (fc : List Int) :
    blink (n, 0, cache, fc) =
      ITree.later (ITree.ret (1, fun _ => ITree.ret (cache, fc))) := by
  change ITree.mrec blink_body (blink_body () (n, 0, cache, fc)) = _
  dsimp only [blink_body]
  rw [is_zero_opaque_eq]
  erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
  dsimp only [is_zero]
  erw [ITree.bind_ret]
  dsimp only
  erw [mrec_bind, LLBCSharp.mrec_translate_inr, ITree.bind_ret, mrec_ret]
  rfl

private theorem blink_unfold_zero_stone (i : Int) (hi : i ≠ 0)
    (cache : List (List Entry)) (fc : List Int) :
    blink (0, i, cache, fc) =
      ITree.later (
        ITree.bind (blink (1, i - 1, cache, fc)).later fun rb =>
          ITree.bind (rb.2 ()) fun p =>
            ITree.ret (rb.1, fun _ => ITree.ret (p.1, p.2))) := by
  change ITree.mrec blink_body (blink_body () (0, i, cache, fc)) = _
  dsimp only [blink_body]
  rw [is_zero_opaque_eq]
  erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
  dsimp only [is_zero]
  erw [ITree.bind_ret]
  dsimp only
  have hdec : decide (i = 0) = Bool.false := decide_eq_false hi
  rw [hdec]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [mrec_bind, LLBCSharp.mrec_translate_inr, ITree.bind_ret]
  erw [mrec_bind, mrec_call]
  refine congrArg ITree.later (congrArg (ITree.bind (blink (1, i - 1, cache, fc)).later) (funext fun rb => ?_))
  erw [mrec_bind, LLBCSharp.mrec_translate_inr]
  refine congrArg (ITree.bind (rb.2 ())) (funext fun p => ?_)
  erw [mrec_ret]; rfl

private theorem blink_unfold_pos (n i : Int) (hn : n ≠ 0) (hi : i ≠ 0)
    (cache : List (List Entry)) (fc : List Int) :
    blink (n, i, cache, fc) =
      ITree.later (
        ITree.later (
          ITree.bind (digits_parity n) fun dp =>
            if dp.2 = true then
              ITree.later (
                ITree.bind (try_cache_get (dp.1, n, i, cache, fc)) fun cv =>
                  if cv = -1 then
                    ITree.later (
                      ITree.bind (split_stone (n, dp.1)) fun lr =>
                        ITree.bind (blink (lr.1, i - 1, cache, fc)).later fun rb1 =>
                          ITree.bind (rb1.2 ()) fun p1 =>
                            ITree.bind (blink (lr.2, i - 1, p1.1, p1.2)).later fun rb2 =>
                              ITree.bind (rb2.2 ()) fun p2 =>
                                ITree.later (
                                  ITree.bind (try_cache_set (dp.1, n, i, rb1.1 + rb2.1, p2.1, p2.2)) fun cs =>
                                    ITree.bind (cs.2 ()) fun p3 =>
                                      ITree.ret (rb1.1 + rb2.1, fun _ => ITree.ret (p3.1, p3.2))))
                  else
                    ITree.ret (cv, fun _ => ITree.ret (cache, fc)))
            else
              ITree.bind (blink (n * 2024, i - 1, cache, fc)).later fun rb =>
                ITree.bind (rb.2 ()) fun p =>
                  ITree.ret (rb.1, fun _ => ITree.ret (p.1, p.2)))) := by
  change ITree.mrec blink_body (blink_body () (n, i, cache, fc)) = _
  dsimp only [blink_body]
  rw [is_zero_opaque_eq]
  erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
  dsimp only [is_zero]
  erw [ITree.bind_ret]
  dsimp only
  have hdec : decide (i = 0) = Bool.false := decide_eq_false hi
  rw [hdec]
  simp only [Bool.false_eq_true, hn, ↓reduceIte]
  erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
  refine congrArg ITree.later (congrArg ITree.later (congrArg (ITree.bind (digits_parity n)) (funext fun dp => ?_)))
  cases hdp2 : dp.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    erw [mrec_bind, LLBCSharp.mrec_translate_inr, ITree.bind_ret]
    erw [mrec_bind, mrec_call]
    refine congrArg (ITree.bind (blink (n * 2024, i - 1, cache, fc)).later) (funext fun rb => ?_)
    erw [mrec_bind, LLBCSharp.mrec_translate_inr]
    refine congrArg (ITree.bind (rb.2 ())) (funext fun p => ?_)
    erw [mrec_ret]; rfl
  · simp only [↓reduceIte]
    erw [mrec_bind, LLBCSharp.mrec_translate_inr, ITree.bind_ret]
    erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
    refine congrArg ITree.later (congrArg (ITree.bind (try_cache_get (dp.1, n, i, cache, fc))) (funext fun cv => ?_))
    by_cases hmiss : cv = -1
    · simp only [hmiss, ↓reduceIte]
      erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
      refine congrArg ITree.later (congrArg (ITree.bind (split_stone (n, dp.1))) (funext fun lr => ?_))
      erw [mrec_bind, mrec_call]
      refine congrArg (ITree.bind (blink (lr.1, i - 1, cache, fc)).later) (funext fun rb1 => ?_)
      erw [mrec_bind, LLBCSharp.mrec_translate_inr]
      refine congrArg (ITree.bind (rb1.2 ())) (funext fun p1 => ?_)
      erw [mrec_bind, mrec_call]
      refine congrArg (ITree.bind (blink (lr.2, i - 1, p1.1, p1.2)).later) (funext fun rb2 => ?_)
      erw [mrec_bind, LLBCSharp.mrec_translate_inr]
      refine congrArg (ITree.bind (rb2.2 ())) (funext fun p2 => ?_)
      erw [mrec_later, mrec_bind, LLBCSharp.mrec_translate_inr]
      refine congrArg ITree.later (congrArg (ITree.bind (try_cache_set (dp.1, n, i, rb1.1 + rb2.1, p2.1, p2.2))) (funext fun cs => ?_))
      erw [mrec_bind, LLBCSharp.mrec_translate_inr]
      refine congrArg (ITree.bind (cs.2 ())) (funext fun p3 => ?_)
      erw [mrec_ret]; rfl
    · simp only [hmiss, ↓reduceIte]
      erw [mrec_ret]; rfl

end BlinkUnfold

private theorem wp_blink_aux :
    ∀ (k : Nat) (n i : Int) (cache : List (List Entry)) (fc : List Int),
      i.toNat = k → 0 ≤ n → 0 ≤ i → HashMapValid cache → FastCacheValid fc →
      ⊢@{IProp GF} wpPure ⊤ (blink (n, i, cache, fc))
        (fun rb => iprop(⌜rb.1 = (blinkSpec n.toNat i.toNat : Int)⌝ ∗
          ∀ u, wpPure ⊤ (rb.2 u)
            (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n i cache fc hk hn hi hm hfc
    by_cases hi0 : i = 0
    · subst hi0
      rw [blink_unfold_zero_blinks]
      apply wpPure_later_intro
      erw [wpPure_ret]; imodintro
      isplitr
      · ipureintro; exact (blinkSpec_int_zero rfl).symm
      · iintro %u; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨hm, hfc⟩
    · have hi_pos : 0 < i := by omega
      have hi1_nn : 0 ≤ i - 1 := by omega
      have hlt_k : (i - 1).toNat < k := by omega
      by_cases hn0 : n = 0
      · subst hn0
        rw [blink_unfold_zero_stone i hi0]
        apply wpPure_later_intro
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun rb =>
          iprop(⌜rb.1 = (blinkSpec (1 : Int).toNat (i - 1).toNat : Int)⌝ ∗
            ∀ u, wpPure ⊤ (rb.2 u)
              (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))))
        · iintro %rb ⟨%hr, Hback⟩
          wp_bind
          iapply (wpWith_wand (Φ₁ := fun p =>
            iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝))) $$ [] [Hback]
          · iintro %p %hp
            erw [wpPure_ret]; imodintro
            isplitr
            · ipureintro; rw [hr]; exact (blinkSpec_int_stone_zero hi_pos rfl).symm
            · iintro %u; erw [wpPure_ret]; imodintro; ipureintro; exact hp
          · iapply Hback
        · exact wpPure_later_intro
            (ih (i - 1).toNat hlt_k 1 (i - 1) cache fc rfl (by decide) hi1_nn hm hfc)
      · rw [blink_unfold_pos n i hn0 hi0]
        apply wpPure_later_intro
        have hn_pos : 0 < n := by omega
        apply wpPure_later_intro
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun dp =>
          iprop(⌜dp.1 = (Nat.digits10Len n.toNat : Int) ∧ dp.2 = decide (dp.1 % 2 = 0)⌝)))
        · iintro %dp %hdp
          rcases hdp with ⟨hd_eq, hev_eq⟩
          by_cases hev : dp.2 = true
          · simp only [hev, ↓reduceIte]
            have heven : dp.1 % 2 = 0 := of_decide_eq_true (hev_eq.symm.trans hev)
            istop; apply wpPure_later_intro
            wp_bind
            iapply (wpWith_wand (Φ₁ := fun cv =>
              iprop(⌜cv ≠ -1 → cv = (blinkSpec n.toNat i.toNat : Int)⌝)))
            · iintro %cv %hcv
              by_cases hmiss : cv = -1
              · simp only [hmiss, ↓reduceIte]
                istop; apply wpPure_later_intro
                wp_bind
                iapply (wpWith_wand (Φ₁ := fun lr =>
                  iprop(⌜0 ≤ lr.1 ∧ 0 ≤ lr.2 ∧
                    (blinkSpec n.toNat i.toNat : Int) =
                      (blinkSpec lr.1.toNat (i - 1).toNat : Int) +
                        (blinkSpec lr.2.toNat (i - 1).toNat : Int)⌝)))
                · iintro %lr %hlr
                  rcases hlr with ⟨hl0, hr0, hsplit⟩
                  wp_bind
                  iapply (wpWith_wand (Φ₁ := fun rb1 =>
                    iprop(⌜rb1.1 = (blinkSpec lr.1.toNat (i - 1).toNat : Int)⌝ ∗
                      ∀ u, wpPure ⊤ (rb1.2 u)
                        (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))))
                  · iintro %rb1 ⟨%hsl, Hb1⟩
                    wp_bind
                    iapply (wpWith_wand (Φ₁ := fun p1 =>
                      iprop(⌜HashMapValid p1.1 ∧ FastCacheValid p1.2⌝))) $$ [] [Hb1]
                    · iintro %p1 %hp1
                      rcases hp1 with ⟨hm1, hfc1⟩
                      wp_bind
                      iapply (wpWith_wand (Φ₁ := fun rb2 =>
                        iprop(⌜rb2.1 = (blinkSpec lr.2.toNat (i - 1).toNat : Int)⌝ ∗
                          ∀ u, wpPure ⊤ (rb2.2 u)
                            (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))))
                      · iintro %rb2 ⟨%hsr, Hb2⟩
                        wp_bind
                        iapply (wpWith_wand (Φ₁ := fun p2 =>
                          iprop(⌜HashMapValid p2.1 ∧ FastCacheValid p2.2⌝))) $$ [] [Hb2]
                        · iintro %p2 %hp2
                          rcases hp2 with ⟨hm2, hfc2⟩
                          istop; apply wpPure_later_intro
                          have hsum : rb1.1 + rb2.1 = (blinkSpec n.toNat i.toNat : Int) := by
                            rw [hsl, hsr, ← hsplit]
                          wp_bind
                          iapply (wpWith_wand (Φ₁ := fun cs =>
                            iprop(∀ u, wpPure ⊤ (cs.2 u)
                              (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))))
                          · iintro %cs Hcs
                            wp_bind
                            iapply (wpWith_wand (Φ₁ := fun p3 =>
                              iprop(⌜HashMapValid p3.1 ∧ FastCacheValid p3.2⌝))) $$ [] [Hcs]
                            · iintro %p3 %hp3
                              erw [wpPure_ret]; imodintro
                              isplitr
                              · ipureintro; exact hsum
                              · iintro %u; erw [wpPure_ret]; imodintro; ipureintro; exact hp3
                            · iapply Hcs
                          · exact wp_try_cache_set dp.1 n i (rb1.1 + rb2.1) p2.1 p2.2 hm2 hfc2
                              hn_pos (by omega) hd_eq hsum
                        · iapply Hb2
                      · exact wpPure_later_intro
                          (ih (i - 1).toNat hlt_k lr.2 (i - 1) p1.1 p1.2 rfl hr0 hi1_nn hm1 hfc1)
                    · iapply Hb1
                  · exact wpPure_later_intro
                      (ih (i - 1).toNat hlt_k lr.1 (i - 1) cache fc rfl hl0 hi1_nn hm hfc)
                · exact wp_split_stone n i dp.1 hi_pos hn_pos hd_eq heven
              · simp only [hmiss, ↓reduceIte]
                erw [wpPure_ret]; imodintro
                isplitr
                · ipureintro; exact hcv hmiss
                · iintro %u; erw [wpPure_ret]; imodintro; ipureintro; exact ⟨hm, hfc⟩
            · exact wp_try_cache_get dp.1 n i cache fc hm hfc hn_pos (by omega) hd_eq
          · simp only [hev]
            have hodd : dp.1 % 2 ≠ 0 := by
              intro h0
              exact hev (hev_eq.trans (decide_eq_true h0))
            have ⟨hmul0, hrec_odd⟩ := blinkSpec_int_odd hi_pos hn_pos hd_eq hodd
            wp_bind
            iapply (wpWith_wand (Φ₁ := fun rb =>
              iprop(⌜rb.1 = (blinkSpec (n * 2024).toNat (i - 1).toNat : Int)⌝ ∗
                ∀ u, wpPure ⊤ (rb.2 u)
                  (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))))
            · iintro %rb ⟨%hr, Hback⟩
              wp_bind
              iapply (wpWith_wand (Φ₁ := fun p =>
                iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝))) $$ [] [Hback]
              · iintro %p %hp
                erw [wpPure_ret]; imodintro
                isplitr
                · ipureintro; rw [hr, ← hrec_odd]
                · iintro %u; erw [wpPure_ret]; imodintro; ipureintro; exact hp
              · iapply Hback
            · exact wpPure_later_intro
                (ih (i - 1).toNat hlt_k (n * 2024) (i - 1) cache fc rfl hmul0 hi1_nn hm hfc)
        · exact wp_digits_parity n (by omega)

/-- Universal `wpPure` correctness and panic-freedom theorem for self-recursive memoized `blink`:
    for all `0 ≤ n`, `0 ≤ i`, `HashMapValid cache`, and `FastCacheValid fc`, `blink` never panics
    or aborts, returns `(blinkSpec n.toNat i.toNat : Int)`, and its backward closure produces
    `(cache', fc')` preserving `HashMapValid cache' ∧ FastCacheValid fc'`. -/
theorem wp_blink (n i : Int) (cache : List (List Entry)) (fc : List Int)
    (hn : 0 ≤ n) (hi : 0 ≤ i) (hm : HashMapValid cache) (hfc : FastCacheValid fc) :
    ⊢@{IProp GF} wpPure ⊤ (blink (n, i, cache, fc))
      (fun rb => iprop(⌜rb.1 = (blinkSpec n.toNat i.toNat : Int)⌝ ∗
        ∀ u, wpPure ⊤ (rb.2 u)
          (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))) :=
  wp_blink_aux i.toNat n i cache fc rfl hn hi hm hfc

/-- Universal `wpPure` correctness and panic-freedom theorem for `blink_list`:
    for all lists `stones` of non-negative stones, `0 ≤ blinks`, and valid caches,
    `blink_list` returns `blinkTotalIntSpec stones blinks` and preserves both cache invariants. -/
theorem wp_blink_list (stones : List Int) (blinks : Int)
    (cache : List (List Entry)) (fc : List Int)
    (hstones : ∀ s ∈ stones, 0 ≤ s) (hblinks : 0 ≤ blinks)
    (hm : HashMapValid cache) (hfc : FastCacheValid fc) :
    ⊢@{IProp GF} wpPure ⊤ (blink_list (stones, blinks, cache, fc))
      (fun rb => iprop(⌜rb.1 = blinkTotalIntSpec stones blinks⌝ ∗
        ∀ u, wpPure ⊤ (rb.2 u)
          (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))) := by
  dsimp only [blink_list]
  apply wpPure_later_intro
  dsimp only [fcVecLenFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b =>
    iprop(⌜b.1.2.2.2.2.2.2.2.1 = blinkTotalIntSpec stones blinks ∧
      HashMapValid b.1.2.2.2.2.2.2.2.2.2.2.1 ∧
      FastCacheValid b.1.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      (∀ c f, b.2 (c, f) = ITree.ret (c, f))⌝)))
  · iintro %b %hb
    rcases hb with ⟨htot, hm', hfc', hback⟩
    erw [wpPure_ret]; imodintro
    isplitr
    · ipureintro; exact htot
    · iintro %u
      erw [hback, ITree.bind_ret, wpPure_ret]
      imodintro; ipureintro
      exact ⟨hm', hfc'⟩
  · istop
    refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.1 = blinks ∧
        a.1.2.2.2.2.1 = (stones.length : Int) ∧
        a.1.2.2.2.2.2.1 = stones ∧
        0 ≤ a.1.2.2.2.1 ∧ a.1.2.2.2.1 ≤ (stones.length : Int) ∧
        a.1.2.2.2.2.2.2.1 = blinkTotalIntSpec (stones.take a.1.2.2.2.1.toNat) blinks ∧
        HashMapValid a.1.2.1 ∧ FastCacheValid a.1.2.2.1 ∧
        a.1.2.2.2.2.2.2.2.2.1 = a.1.2.1 ∧
        a.1.2.2.2.2.2.2.2.2.2.1 = a.1.2.2.1 ∧
        (∀ c f, a.2 (c, f) = ITree.ret (c, f))⌝)) _ _ _ ?_ ?_
    · iintro %a %hinv
      rcases hinv with ⟨hbl, hlen, hst, hidx0, hidx_le, htot, hm_a, hfc_a, hc_eq, hfc_eq, hback⟩
      by_cases hdone : a.1.2.2.2.2.1 ≤ a.1.2.2.2.1
      · simp only [hdone, ↓reduceIte]
        erw [wpPure_ret]; imodintro; ipureintro
        refine ⟨blinkTotalIntSpec_loop_done stones blinks hidx_le (by omega) htot,
          by rw [hc_eq]; exact hm_a, by rw [hfc_eq]; exact hfc_a, fun c f => ?_⟩
        dsimp only; rw [hback c f]; erw [ITree.bind_ret]
      · simp only [hdone, ↓reduceIte]
        have hlt_int : a.1.2.2.2.1 < (stones.length : Int) := by omega
        have hlt_nat : a.1.2.2.2.1.toNat < stones.length := by omega
        have hs_nn : 0 ≤ stones[a.1.2.2.2.1.toNat]'hlt_nat :=
          stones_getElem_nonneg hstones hidx0 hlt_int
        istop; apply wpPure_later_intro
        erw [hst, fcVecIndexFn_ok hidx0 hlt_nat, LeanDev.ITree.catchUnwind_ret, ITree.bind_ret]
        dsimp only
        apply wpPure_later_intro
        rw [hbl]
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun rb =>
          iprop(⌜rb.1 = (blinkSpec (stones[a.1.2.2.2.1.toNat]'hlt_nat).toNat blinks.toNat : Int)⌝ ∗
            ∀ u, wpPure ⊤ (rb.2 u)
              (fun p => iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝)))))
        · iintro %rb ⟨%hcnt, Hrb⟩
          wp_bind
          iapply (wpWith_wand (Φ₁ := fun p =>
            iprop(⌜HashMapValid p.1 ∧ FastCacheValid p.2⌝))) $$ [] [Hrb]
          · iintro %p %hp
            rcases hp with ⟨hm_p, hfc_p⟩
            have ⟨hnext0, hnext_le, hnext_tot⟩ :=
              blinkTotalIntSpec_loop_step stones blinks hidx0 hlt_int htot hcnt
            erw [wpPure_ret]; imodintro; inext; ipureintro
            dsimp only
            refine ⟨rfl, hlen, rfl, hnext0, hnext_le, hnext_tot, hm_p, hfc_p, rfl, rfl, fun c f => ?_⟩
            rw [hback c f]; erw [ITree.bind_ret]
          · iapply Hrb
        · exact wp_blink _ blinks a.1.2.1 a.1.2.2.1 hs_nn hblinks hm_a hfc_a
    · ipureintro
      dsimp only
      exact ⟨rfl, rfl, rfl, by omega, by omega, rfl, hm, hfc, rfl, rfl, fun _ _ => rfl⟩

/-- `wpPure` specification for `main()`: allocates `cache` (`16` buckets) and `fast_cache`
    (`750,000` entries), computes `blink_list(&[125, 17], 6, &mut cache, &mut fast_cache) == 22`,
    frees all dynamic vectors, and returns `()`. -/
theorem wp_main :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  apply wpPure_later_intro
  refine wpPure_bind_pure wp_hm_new fun cache hm => ?_
  apply wpPure_later_intro
  refine wpPure_bind_pure wp_fc_new fun fc hfc => ?_
  apply wpPure_later_intro
  dsimp only [fcVecNewFn, fcVecPushFn]
  erw [ITree.bind_ret]
  apply wpPure_later_intro
  erw [ITree.bind_ret, ITree.bind_ret]
  apply wpPure_later_intro
  erw [ITree.bind_ret, ITree.bind_ret]
  apply wpPure_later_intro
  have hst : ∀ s ∈ ([125, 17] : List Int), 0 ≤ s := by decide
  refine wpPure_bind_iprop (wp_blink_list [125, 17] 6 cache fc hst (by decide) hm hfc) fun rb => ?_
  iintro ⟨%hans, Hrb⟩
  rw [blinkTotalIntSpec_example_6] at hans
  simp only [hans, ↓reduceIte]
  istop
  refine wpPure_wand_entails (Q := fun p => HashMapValid p.1 ∧ FastCacheValid p.2)
    (by iintro Hrb; iapply Hrb) fun p _ => ?_
  apply wpPure_later_intro
  dsimp only [fcVecFreeFn]
  erw [ITree.bind_ret]
  apply wpPure_later_intro
  erw [ITree.bind_ret]
  apply wpPure_later_intro
  refine wpPure_bind_pure (wp_hm_free p.1) fun _ _ => ?_
  erw [wpPure_ret]; imodintro; ipureintro; trivial

end WPSpecs

/-! ## Section 4: Linking & Closed End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("hm_new", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmNewDecl) hm_new),
      ("hm_free", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFreeDecl) hm_free),
      ("bucket_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bucketGetDecl) bucket_get),
      ("hm_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmGetDecl) hm_get),
      ("hm_insert", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmInsertDecl) hm_insert),
      ("fc_new", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcNewDecl) fc_new),
      ("fc_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcGetDecl) fc_get),
      ("fc_set", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcSetDecl) fc_set),
      ("digits_parity", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl digitsParityDecl) digits_parity),
      ("try_cache_get", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl) try_cache_get),
      ("try_cache_set", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl) try_cache_set),
      ("split_stone", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl splitStoneDecl) split_stone),
      ("is_zero", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl isZeroDecl) is_zero),
      ("blink", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl blinkDecl) blink),
      ("blink_list", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl blinkListDecl) blink_list),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    Aoc.IntArith.intArithDecls_fnEnv

def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv
    adtEnv := fun {_ _ _} => VecLib.vecAdtEnv
    adtEnv_wf := fun {_ _ _} => VecLib.vecAdtEnv_wf }

private theorem fnEnv_fc_vec_new :
    linkedProg.fnEnv "fc_vec_new" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .int "fc_vec_new").toSymbolicStub fcVecNewFn) := by
  change some (VecLib.vecNewExternOf .int "fc_vec_new").fSem = _
  dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]
  rw [vecNewFnOf_intTy_eq]

private theorem fnEnv_fc_vec_len :
    linkedProg.fnEnv "fc_vec_len" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf .int "fc_vec_len").toSymbolicStub fcVecLenFn) := by
  change some (VecLib.vecLenExternOf .int "fc_vec_len").fSem = _
  dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]
  rw [vecLenFnOf_intTy_eq]

private theorem fnEnv_fc_vec_push :
    linkedProg.fnEnv "fc_vec_push" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .int "fc_vec_push").toSymbolicStub fcVecPushFn) := by
  change some (VecLib.vecPushExternOf .int "fc_vec_push").fSem = _
  dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]
  rw [vecPushFnOf_intTy_eq]

private theorem fnEnv_fc_vec_index :
    linkedProg.fnEnv "fc_vec_index" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf .int "fc_vec_index").toSymbolicStub fcVecIndexFn) := by
  change some (VecLib.vecIndexExternOf .int "fc_vec_index").fSem = _
  dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]
  rw [vecIndexFnOf_intTy_eq]

private theorem fnEnv_fc_vec_index_mut :
    linkedProg.fnEnv "fc_vec_index_mut" =
      some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf .int "fc_vec_index_mut").toSymbolicStub fcVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf .int "fc_vec_index_mut").fSem = _
  dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]
  rw [vecIndexMutFnOf_intTy_eq]

private theorem fnEnv_fc_vec_free :
    linkedProg.fnEnv "fc_vec_free" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .int "fc_vec_free").toSymbolicStub fcVecFreeFn) := by
  change some (VecLib.vecFreeExternOf .int "fc_vec_free").fSem = _
  dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]
  rw [vecFreeFnOf_intTy_eq]

private theorem fnEnv_ent_vec_new :
    linkedProg.fnEnv "ent_vec_new" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf entryTy "ent_vec_new").toSymbolicStub entVecNewFn) := by
  change some (VecLib.vecNewExternOf entryTy "ent_vec_new").fSem = _
  dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]
  rw [vecNewFnOf_entryTy_eq]

private theorem fnEnv_ent_vec_len :
    linkedProg.fnEnv "ent_vec_len" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf entryTy "ent_vec_len").toSymbolicStub entVecLenFn) := by
  change some (VecLib.vecLenExternOf entryTy "ent_vec_len").fSem = _
  dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]
  rw [vecLenFnOf_entryTy_eq]

private theorem fnEnv_ent_vec_push :
    linkedProg.fnEnv "ent_vec_push" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf entryTy "ent_vec_push").toSymbolicStub entVecPushFn) := by
  change some (VecLib.vecPushExternOf entryTy "ent_vec_push").fSem = _
  dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]
  rw [vecPushFnOf_entryTy_eq]

private theorem fnEnv_ent_vec_index :
    linkedProg.fnEnv "ent_vec_index" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf entryTy "ent_vec_index").toSymbolicStub entVecIndexFn) := by
  change some (VecLib.vecIndexExternOf entryTy "ent_vec_index").fSem = _
  dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]
  rw [vecIndexFnOf_entryTy_eq]

private theorem fnEnv_ent_vec_free :
    linkedProg.fnEnv "ent_vec_free" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf entryTy "ent_vec_free").toSymbolicStub entVecFreeFn) := by
  change some (VecLib.vecFreeExternOf entryTy "ent_vec_free").fSem = _
  dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]
  rw [vecFreeFnOf_entryTy_eq]

private theorem fnEnv_hm_vec_new :
    linkedProg.fnEnv "hm_vec_new" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub hmVecNewFn) := by
  change some (VecLib.vecNewExternOf bucketTy "hm_vec_new").fSem = _
  dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]
  rw [vecNewFnOf_bucketTy_eq]

private theorem fnEnv_hm_vec_push :
    linkedProg.fnEnv "hm_vec_push" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub hmVecPushFn) := by
  change some (VecLib.vecPushExternOf bucketTy "hm_vec_push").fSem = _
  dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]
  rw [vecPushFnOf_bucketTy_eq]

private theorem fnEnv_hm_vec_pop :
    linkedProg.fnEnv "hm_vec_pop" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub hmVecPopFn) := by
  change some (VecLib.vecPopExternOf bucketTy "hm_vec_pop").fSem = _
  dsimp only [VecLib.vecPopExternOf, ExternFun.ofFnLean]
  rw [vecPopFnOf_bucketTy_eq]

private theorem fnEnv_hm_vec_index :
    linkedProg.fnEnv "hm_vec_index" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub hmVecIndexFn) := by
  change some (VecLib.vecIndexExternOf bucketTy "hm_vec_index").fSem = _
  dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]
  rw [vecIndexFnOf_bucketTy_eq]

private theorem fnEnv_hm_vec_index_mut :
    linkedProg.fnEnv "hm_vec_index_mut" =
      some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub hmVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf bucketTy "hm_vec_index_mut").fSem = _
  dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]
  rw [vecIndexMutFnOf_bucketTy_eq]

private theorem fnEnv_hm_vec_free :
    linkedProg.fnEnv "hm_vec_free" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub hmVecFreeFn) := by
  change some (VecLib.vecFreeExternOf bucketTy "hm_vec_free").fSem = _
  dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]
  rw [vecFreeFnOf_bucketTy_eq]

private theorem hmNew_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl hmNewDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmNewDecl) hm_new) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ hm_new_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmNewDecl).body.calledFuns,
        f = "hm_vec_new" ∨ f = "ent_vec_new" ∨ f = "hm_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmNewDecl).body.calledFuns,
        f = "hm_vec_new" ∨ f = "ent_vec_new" ∨ f = "hm_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl
    · exact fnEnv_hm_vec_new
    · exact fnEnv_ent_vec_new
    · exact fnEnv_hm_vec_push

private theorem hmFree_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl hmFreeDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFreeDecl) hm_free) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ hm_free_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmFreeDecl).body.calledFuns,
        f = "hm_vec_pop" ∨ f = "ent_vec_free" ∨ f = "hm_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmFreeDecl).body.calledFuns,
        f = "hm_vec_pop" ∨ f = "ent_vec_free" ∨ f = "hm_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl
    · exact fnEnv_hm_vec_pop
    · exact fnEnv_ent_vec_free
    · exact fnEnv_hm_vec_free

private theorem bucketGet_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bucketGetDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bucketGetDecl) bucket_get) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ bucket_get_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bucketGetDecl).body.calledFuns,
        f = "ent_vec_len" ∨ f = "ent_vec_index" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bucketGetDecl).body.calledFuns,
        f = "ent_vec_len" ∨ f = "ent_vec_index" := by decide
    rcases hc fn hfn with rfl | rfl
    · exact fnEnv_ent_vec_len
    · exact fnEnv_ent_vec_index

private theorem hmGet_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl hmGetDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmGetDecl) hm_get) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ hm_get_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmGetDecl).body.calledFuns,
        f = "int_mod" ∨ f = "hm_vec_index" ∨ f = "bucket_get" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmGetDecl).body.calledFuns,
        f = "int_mod" ∨ f = "hm_vec_index" ∨ f = "bucket_get" := by decide
    rcases hc fn hfn with rfl | rfl | rfl
    · rfl
    · exact fnEnv_hm_vec_index
    · rfl

private theorem hmInsert_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl hmInsertDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmInsertDecl) hm_insert) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ hm_insert_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmInsertDecl).body.calledFuns,
        f = "int_mod" ∨ f = "hm_vec_index_mut" ∨ f = "ent_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmInsertDecl).body.calledFuns,
        f = "int_mod" ∨ f = "hm_vec_index_mut" ∨ f = "ent_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl
    · rfl
    · exact fnEnv_hm_vec_index_mut
    · exact fnEnv_ent_vec_push

private theorem fcNew_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl fcNewDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcNewDecl) fc_new) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ fc_new_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fcNewDecl).body.calledFuns,
        f = "fc_vec_new" ∨ f = "fc_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fcNewDecl).body.calledFuns,
        f = "fc_vec_new" ∨ f = "fc_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl
    · exact fnEnv_fc_vec_new
    · exact fnEnv_fc_vec_push

private theorem fcGet_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl fcGetDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcGetDecl) fc_get) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ fc_get_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fcGetDecl).body.calledFuns,
        f = "fc_vec_index" := by decide
    rcases hc fn hfn with rfl; rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fcGetDecl).body.calledFuns,
        f = "fc_vec_index" := by decide
    rcases hc fn hfn with rfl; exact fnEnv_fc_vec_index

private theorem fcSet_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl fcSetDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fcSetDecl) fc_set) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ fc_set_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fcSetDecl).body.calledFuns,
        f = "fc_vec_index_mut" := by decide
    rcases hc fn hfn with rfl; rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fcSetDecl).body.calledFuns,
        f = "fc_vec_index_mut" := by decide
    rcases hc fn hfn with rfl; exact fnEnv_fc_vec_index_mut

private theorem digitsParity_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl digitsParityDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl digitsParityDecl) digits_parity) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ digits_parity_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl digitsParityDecl).body.calledFuns,
        f = "num_digits10" ∨ f = "mod2" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl digitsParityDecl).body.calledFuns,
        f = "num_digits10" ∨ f = "mod2" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl

private theorem tryCacheGet_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl) try_cache_get) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ try_cache_get_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl).body.calledFuns,
        f = "fc_get" ∨ f = "hm_get" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl tryCacheGetDecl).body.calledFuns,
        f = "fc_get" ∨ f = "hm_get" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl

private theorem tryCacheSet_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl) try_cache_set) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ try_cache_set_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl).body.calledFuns,
        f = "fc_set" ∨ f = "hm_insert" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl tryCacheSetDecl).body.calledFuns,
        f = "fc_set" ∨ f = "hm_insert" := by decide
    rcases hc fn hfn with rfl | rfl <;> rfl

private theorem splitStone_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl splitStoneDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl splitStoneDecl) split_stone) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ split_stone_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl splitStoneDecl).body.calledFuns,
        f = "div2" ∨ f = "pow10" ∨ f = "int_div" ∨ f = "int_mod" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl splitStoneDecl).body.calledFuns,
        f = "div2" ∨ f = "pow10" ∨ f = "int_div" ∨ f = "int_mod" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;> rfl

private theorem isZero_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl isZeroDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl isZeroDecl) is_zero) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ is_zero_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : (LLBCSharp.toSymbolicFunDecl isZeroDecl).body.calledFuns = [] := by decide
    rw [hc] at hfn; cases hfn
  · intro fn hfn
    have hc : (LLBCSharp.toSymbolicFunDecl isZeroDecl).body.calledFuns = [] := by decide
    rw [hc] at hfn; cases hfn

private theorem blink_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl blinkDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl blinkDecl) blink) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ blink_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl blinkDecl).body.calledFuns,
        f = "is_zero" ∨ f = "blink" ∨ f = "digits_parity" ∨ f = "try_cache_get" ∨
        f = "split_stone" ∨ f = "try_cache_set" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl blinkDecl).body.calledFuns,
        f = "is_zero" ∨ f = "blink" ∨ f = "digits_parity" ∨ f = "try_cache_get" ∨
        f = "split_stone" ∨ f = "try_cache_set" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl
    · change linkedProg.fnEnv "is_zero" =
        some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl isZeroDecl) is_zero_opaque)
      rw [is_zero_opaque_eq]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private theorem blinkList_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl blinkListDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl blinkListDecl) blink_list) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ blink_list_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl blinkListDecl).body.calledFuns,
        f = "fc_vec_len" ∨ f = "fc_vec_index" ∨ f = "blink" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl blinkListDecl).body.calledFuns,
        f = "fc_vec_len" ∨ f = "fc_vec_index" ∨ f = "blink" := by decide
    rcases hc fn hfn with rfl | rfl | rfl
    · exact fnEnv_fc_vec_len
    · exact fnEnv_fc_vec_index
    · rfl

private theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv ?_ ?_ main_borrow_checks.to_borrowChecksSem
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
        f = "hm_new" ∨ f = "fc_new" ∨ f = "fc_vec_new" ∨ f = "fc_vec_push" ∨
        f = "blink_list" ∨ f = "fc_vec_free" ∨ f = "hm_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro fn hfn
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
        f = "hm_new" ∨ f = "fc_new" ∨ f = "fc_vec_new" ∨ f = "fc_vec_push" ∨
        f = "blink_list" ∨ f = "fc_vec_free" ∨ f = "hm_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact fnEnv_fc_vec_new
    · exact fnEnv_fc_vec_push
    · rfl
    · exact fnEnv_fc_vec_free
    · rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns,
      ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
        LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
          (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  change fd ∈ Aoc.IntArith.intArithDecls ++ aoc2024Day11Decls at hfd
  rw [List.mem_append] at hfd
  rcases hfd with hlib | haoc
  · exact Aoc.IntArith.intArithDecls_borrowChecksSem_of_extends
      (by
        intro fn hfn
        simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil, or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by
        intro fn hfn
        simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil, or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (LLBCSharp.toSymbolicFunDecl fd) (List.mem_map_of_mem hlib)
  · simp only [aoc2024Day11Decls, List.mem_cons, List.not_mem_nil, or_false] at haoc
    rcases haoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, hmNew_borrowChecksSem⟩
    · exact ⟨_, rfl, hmFree_borrowChecksSem⟩
    · exact ⟨_, rfl, bucketGet_borrowChecksSem⟩
    · exact ⟨_, rfl, hmGet_borrowChecksSem⟩
    · exact ⟨_, rfl, hmInsert_borrowChecksSem⟩
    · exact ⟨_, rfl, fcNew_borrowChecksSem⟩
    · exact ⟨_, rfl, fcGet_borrowChecksSem⟩
    · exact ⟨_, rfl, fcSet_borrowChecksSem⟩
    · exact ⟨_, rfl, digitsParity_borrowChecksSem⟩
    · exact ⟨_, rfl, tryCacheGet_borrowChecksSem⟩
    · exact ⟨_, rfl, tryCacheSet_borrowChecksSem⟩
    · exact ⟨_, rfl, splitStone_borrowChecksSem⟩
    · exact ⟨_, rfl, isZero_borrowChecksSem⟩
    · exact ⟨_, rfl, blink_borrowChecksSem⟩
    · exact ⟨_, rfl, blinkList_borrowChecksSem⟩
    · exact ⟨_, rfl, main_borrowChecksSem⟩

private def allProgNames : List String :=
  Aoc.IntArith.intArithFnNames ++
  [ "hm_new", "hm_free", "bucket_get", "hm_get", "hm_insert",
    "fc_new", "fc_get", "fc_set", "digits_parity", "try_cache_get",
    "try_cache_set", "split_stone", "is_zero", "blink", "blink_list", "main",
    "fc_vec_new", "fc_vec_len", "fc_vec_push", "fc_vec_pop",
    "fc_vec_index", "fc_vec_index_mut", "fc_vec_free",
    "ent_vec_new", "ent_vec_len", "ent_vec_push", "ent_vec_pop",
    "ent_vec_index", "ent_vec_index_mut", "ent_vec_free",
    "hm_vec_new", "hm_vec_len", "hm_vec_push", "hm_vec_pop",
    "hm_vec_index", "hm_vec_index_mut", "hm_vec_free" ]

private theorem linkedProg_allSigs_names :
    linkedProg.allSigs.map (·.name) = allProgNames := rfl

private theorem linkedProg_nodup :
    (linkedProg.allSigs.map (·.name)).Nodup := by
  rw [linkedProg_allSigs_names]
  decide

private theorem vecExternFunsOf_wellFormed (τ : Ty)
    (nNew nLen nPush nPop nIdx nIdxMut nFree : String) :
    ∀ ef ∈ VecLib.vecExternFunsOf τ nNew nLen nPush nPop nIdx nIdxMut nFree,
      ef.WellFormed := by
  intro ef hef
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecNew_wellFormed τ nNew
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecLen_wellFormed τ nLen
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecPush_wellFormed τ nPush
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecPop_wellFormed τ nPop
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecIndex_wellFormed τ nIdx
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecIndexMut_wellFormed τ nIdxMut
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecFree_wellFormed τ nFree
  cases hef

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  intro ef hef
  change ef ∈ fcVecExternFuns ++ entVecExternFuns ++ hmVecExternFuns at hef
  rw [List.mem_append, List.mem_append] at hef
  rcases hef with (hfc | hent) | hhm
  · exact vecExternFunsOf_wellFormed .int _ _ _ _ _ _ _ ef hfc
  · exact vecExternFunsOf_wellFormed entryTy _ _ _ _ _ _ _ ef hent
  · exact vecExternFunsOf_wellFormed bucketTy _ _ _ _ _ _ _ ef hhm

private theorem vecExternFunsOf_isFlatWF {τ : Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (nNew nLen nPush nPop nIdx nIdxMut nFree : String) :
    ∀ ef ∈ VecLib.vecExternFunsOf τ nNew nLen nPush nPop nIdx nIdxMut nFree,
      ef.isFlatWF = Bool.true := by
  intro ef hef
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecNew_isFlatWF hτ nNew
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecLen_isFlatWF hτ nLen
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecPush_isFlatWF hτ nPush
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecPop_isFlatWF hτ nPop
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecIndex_isFlatWF hτ nIdx
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecIndexMut_isFlatWF hτ nIdxMut
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecFree_isFlatWF hτ nFree
  cases hef

private theorem linkedProg_extern_flat :
    (linkedProg.externFuns.all ExternFun.isFlatWF) = Bool.true := by
  apply List.all_eq_true.mpr
  intro ef hef
  change ef ∈ fcVecExternFuns ++ entVecExternFuns ++ hmVecExternFuns at hef
  rw [List.mem_append, List.mem_append] at hef
  rcases hef with (hfc | hent) | hhm
  · exact vecExternFunsOf_isFlatWF validVecElem_intTy _ _ _ _ _ _ _ ef hfc
  · exact vecExternFunsOf_isFlatWF validVecElem_entryTy _ _ _ _ _ _ _ ef hent
  · exact vecExternFunsOf_isFlatWF validVecElem_bucketTy _ _ _ _ _ _ _ ef hhm

private theorem vecExternFunsOf_externFnBodySound
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    {τ : Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {nNew nLen nPush nPop nIdx nIdxMut nFree : String}
    (hNew : linkedProg.fnEnv nNew = some (VecLib.vecNewExternOf τ nNew).fSem)
    (hLen : linkedProg.fnEnv nLen = some (VecLib.vecLenExternOf τ nLen).fSem)
    (hPush : linkedProg.fnEnv nPush = some (VecLib.vecPushExternOf τ nPush).fSem)
    (hPop : linkedProg.fnEnv nPop = some (VecLib.vecPopExternOf τ nPop).fSem)
    (hIdx : linkedProg.fnEnv nIdx = some (VecLib.vecIndexExternOf τ nIdx).fSem)
    (hIdxMut : linkedProg.fnEnv nIdxMut = some (VecLib.vecIndexMutExternOf τ nIdxMut).fSem)
    (hFree : linkedProg.fnEnv nFree = some (VecLib.vecFreeExternOf τ nFree).fSem) :
    ∀ ef ∈ VecLib.vecExternFunsOf τ nNew nLen nPush nPop nIdx nIdxMut nFree,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) linkedProg ef := by
  intro ef hef
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecNew_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hNew
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecLen_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hLen
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecPush_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hPush
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecPop_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hPop
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecIndex_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hIdx
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecIndexMut_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hIdxMut
  rcases List.mem_cons.mp hef with rfl | hef
  · exact VecLib.vecFree_externFnBodySound τ hτ VecLib.vecAdtEnv_hasVecAdtEnv hFree
  cases hef

private theorem linkedProg_extern_sound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) linkedProg ef := by
  intro _ ef hef
  change ef ∈ fcVecExternFuns ++ entVecExternFuns ++ hmVecExternFuns at hef
  rw [List.mem_append, List.mem_append] at hef
  rcases hef with (hfc | hent) | hhm
  · refine vecExternFunsOf_externFnBodySound validVecElem_intTy
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ef hfc <;> rfl
  · refine vecExternFunsOf_externFnBodySound validVecElem_entryTy
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ef hent <;> rfl
  · refine vecExternFunsOf_externFnBodySound validVecElem_bucketTy
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ef hhm <;> rfl

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2024 Day 11 (`blink`):
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` allocates the 16-bucket
    nested `Vec<Vec<Entry>>` `HashMap` and `750,000`-entry `Vec<Int>` `fast_cache`, runs the
    self-recursive memoized `blink` on `[125, 17]` for `6` blinks, verifies `ans == 22`,
    frees all dynamic allocations without leaks, never panics or accesses out-of-bounds memory,
    and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2024_day11_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_linked_pure_itree_wp (lp := linkedProg)
    linkedProg_nodup linkedProg_extern_wf safe_borrowChecksSem linkedProg_extern_sound
    (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl)
      (f_main := main) rfl rfl rfl HEq.rfl)
    (fun [_] => wp_main) linkedProg_extern_flat

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def example_aoc2024_day11 : IO Unit := do
  IO.println "=== aoc_2024_day11 ==="
  let externStr := "\n".intercalate (externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{aoc2024Day11Decls.toStr}\n"
  IO.println s!"Worked example ([125, 17], 6 blinks): {blinkTotalIntSpec [125, 17] 6}"

end LeanDev.LLBC.Aoc2024Day11
