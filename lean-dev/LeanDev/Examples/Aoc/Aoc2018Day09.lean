import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Lib.VecDequeSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2018Day09Spec

/-!
# Advent of Code 2018 Day 09 (`play`) in Safe Borrow-Checked `LLBC`

End-to-end verified `LLBC` implementation of AoC 2018 Day 09 ("Marble Mania",
`adventofcode-rust/2018/day09/src/main.rs`) combining three heap-allocated containers under
`VecDequeLib.vecAndDequeAdtEnv`:
1. **Container & Extern Setup**:
   - `VecDeque<Int>` (`dequeIntTy`, `"deque_*"` including `deque_swap` via `dequeSwapExternOf`)
     for the two-deque unreversed marble-circle zipper `(left, right)`.
   - `Vec<Int × Int>` (`bucketTy`, `"bkt_vec_*"`) for per-bucket `(player, score)` association lists.
   - `Vec<Vec<Int × Int>>` (`hmTy`, `"hm_vec_*"`) for the 16-bucket `HashMap<Int, Int>`, including
     Tier-2/3 `&'0 mut Int` `hm_entry_or_default` (`scores.entry(current_player).or_default()`).
2. **Modular Safe Borrow-Checked `LLBC` Functions**:
   `hm_new`, `bkt_find_key`, `hm_entry_or_default`, `bkt_fold_max`, `hm_fold_max`, `hm_free`,
   `hm_max_and_free`, `step_cw`, `step_ccw`, `step_ccw7`, `play_round`, `play`, and `main`.
3. **Universal `wpPure` Correctness & Unwrap/Panic-Freedom (`wp_play`, `wp_main`)**:
   Proves for all `0 < players` and `0 ≤ last_points` that none of the `.unwrap()` calls on
   `deque_pop_front` / `deque_pop_back` or `HashMap` bucket lookups can ever panic, and that
   `play(players, last_points)` returns `marbleGameMaxScore players.toNat last_points.toNat`.
4. **Closed End-to-End `PL.Iris` `.NotStuck` Adequacy (`main_aoc2018_day09_adequate`)**:
   Verifies `play(9, 25) == 32` and `play(10, 25) == 32` with full heap cleanup.
-/

namespace LeanDev.LLBC.Aoc2018Day09

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Container & Extern Setup Under `VecDequeLib.vecAndDequeAdtEnv` -/

section ContainerSetup

abbrev KV : Type := Int × Int
/-- `LLBC` type for `VecDeque<Int>` (`left` and `right` zipper halves). -/
abbrev dequeIntTy : LLBC.Ty := .adt (VecDequeLib.vecDequeSpec .int)
/-- `LLBC` type for `(player, score)` key-value pairs `Int × Int`. -/
abbrev kvTy : LLBC.Ty := .pair .int .int
/-- `LLBC` type for a single hash-map bucket `Vec<Int × Int>`. -/
abbrev bucketTy : LLBC.Ty := .adt (VecLib.vecSpec kvTy)
/-- `LLBC` type for the 16-bucket `HashMap<Int, Int>` (`Vec<Vec<Int × Int>>`). -/
abbrev hmTy : LLBC.Ty := .adt (VecLib.vecSpec bucketTy)
/-- `Option<Int>` encoded as `Unit + Int` (`Left () = None`, `Right x = Some(x)`). -/
abbrev optIntTy : LLBC.Ty := .sum .unit .int

theorem eraseTy_dequeIntTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy dequeIntTy) = List Int := rfl
theorem eraseTy_kvTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy kvTy) = KV := rfl
theorem eraseTy_bucketTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy bucketTy) = List KV := rfl
theorem eraseTy_hmTy : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy hmTy) = List (List KV) := rfl

theorem validVecElem_int : VecLib.ValidVecElem .int = Bool.true := rfl
theorem validVecElem_kvTy : VecLib.ValidVecElem kvTy = Bool.true := rfl
theorem validVecElem_bucketTy : VecLib.ValidVecElem bucketTy = Bool.true := rfl

@[simp] theorem elemToModel_int (x : Int) : VecLib.elemToModel .int x = x := rfl
@[simp] theorem modelToElem_int (x : Int) : VecLib.modelToElem .int x = x := rfl
@[simp] theorem elemToModel_kvTy (x : KV) : VecLib.elemToModel kvTy x = x := rfl
@[simp] theorem modelToElem_kvTy (x : KV) : VecLib.modelToElem kvTy x = x := rfl
@[simp] theorem elemToModel_bucketTy (x : List KV) : VecLib.elemToModel bucketTy x = x := rfl
@[simp] theorem modelToElem_bucketTy (x : List KV) : VecLib.modelToElem bucketTy x = x := rfl

def dequeExternFuns : List (ExternFun EmptyE) :=
  [ VecDequeLib.dequeNewExternOf .int "deque_new", VecDequeLib.dequeIsEmptyExternOf .int "deque_is_empty",
    VecDequeLib.dequePushBackExternOf .int "deque_push_back", VecDequeLib.dequePushFrontExternOf .int "deque_push_front",
    VecDequeLib.dequePopFrontExternOf .int "deque_pop_front", VecDequeLib.dequePopBackExternOf .int "deque_pop_back",
    VecDequeLib.dequeFreeExternOf .int "deque_free", VecDequeLib.dequeSwapExternOf .int "deque_swap" ]

def bktExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf kvTy "bkt_vec_new" "bkt_vec_len" "bkt_vec_push" "bkt_vec_pop"
    "bkt_vec_index" "bkt_vec_index_mut" "bkt_vec_free"

def hmExternFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf bucketTy "hm_vec_new" "hm_vec_len" "hm_vec_push" "hm_vec_pop"
    "hm_vec_index" "hm_vec_index_mut" "hm_vec_free"

def externFuns : List (ExternFun EmptyE) := dequeExternFuns ++ bktExternFuns ++ hmExternFuns

/-! ### 1a. `VecDeque<Int>` (`"deque_*"`) Concrete `ITree` Models & `@[simp]` Unfolding Lemmas -/

def dequeNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int) := fun _ => .ret []
def dequeIsEmptyFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Bool := fun xs => .ret xs.isEmpty
def dequePushBackFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def dequePushFrontFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (x :: xs))
def dequePopFrontFn : List Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.head h), fun _ => .ret xs.tail)
def dequePopBackFn : List Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def dequeFreeFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

@[simp] theorem dequeNewFnOf_int (u : Unit) :
    VecDequeLib.dequeNewFnOf .int "deque_new" u = .ret ([] : List Int) := by
  rw [VecDequeLib.dequeNewFnOf_eq]; exact congrArg ITree.ret (cast_eq _ _)
theorem dequeNewFnOf_int_eq : VecDequeLib.dequeNewFnOf .int "deque_new" = dequeNewFn := funext dequeNewFnOf_int
@[simp] theorem dequeIsEmptyFnOf_int (xs : List Int) :
    VecDequeLib.dequeIsEmptyFnOf .int "deque_is_empty" xs = .ret xs.isEmpty := by
  rw [VecDequeLib.dequeIsEmptyFnOf_eq validVecElem_int]; exact congrArg ITree.ret (cast_eq _ _)
theorem dequeIsEmptyFnOf_int_eq : VecDequeLib.dequeIsEmptyFnOf .int "deque_is_empty" = dequeIsEmptyFn :=
  funext dequeIsEmptyFnOf_int
@[simp] theorem dequePushBackFnOf_int (xs : List Int) (x : Int) :
    VecDequeLib.dequePushBackFnOf .int "deque_push_back" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecDequeLib.dequePushBackFnOf, VecDequeLib.dequePushBackCore]
  rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem dequePushBackFnOf_int_eq : VecDequeLib.dequePushBackFnOf .int "deque_push_back" = dequePushBackFn :=
  funext fun ⟨xs, x⟩ => dequePushBackFnOf_int xs x
@[simp] theorem dequePushFrontFnOf_int (xs : List Int) (x : Int) :
    VecDequeLib.dequePushFrontFnOf .int "deque_push_front" (xs, x) = .ret ((), fun _ => .ret (x :: xs)) := by
  dsimp only [VecDequeLib.dequePushFrontFnOf, VecDequeLib.dequePushFrontCore]
  rw [dite_eq_left validVecElem_int]; exact cast_eq _ _
theorem dequePushFrontFnOf_int_eq : VecDequeLib.dequePushFrontFnOf .int "deque_push_front" = dequePushFrontFn :=
  funext fun ⟨xs, x⟩ => dequePushFrontFnOf_int xs x
@[simp] theorem dequePopFrontFnOf_int (xs : List Int) :
    VecDequeLib.dequePopFrontFnOf .int "deque_pop_front" xs = dequePopFrontFn xs := by
  cases xs with
  | nil =>
    rw [VecDequeLib.dequePopFrontFnOf_nil_eq validVecElem_int]
    dsimp only [dequePopFrontFn]; simp only [↓reduceDIte]; exact congrArg ITree.ret (cast_eq _ _)
  | cons y ys =>
    rw [VecDequeLib.dequePopFrontFnOf_cons_eq validVecElem_int]; dsimp only [dequePopFrontFn]
    simp only [List.cons_ne_nil, ↓reduceDIte, List.head_cons, List.tail_cons]; exact congrArg ITree.ret (cast_eq _ _)
theorem dequePopFrontFnOf_int_eq : VecDequeLib.dequePopFrontFnOf .int "deque_pop_front" = dequePopFrontFn :=
  funext dequePopFrontFnOf_int
@[simp] theorem dequePopBackFnOf_int (xs : List Int) :
    VecDequeLib.dequePopBackFnOf .int "deque_pop_back" xs = dequePopBackFn xs := by
  by_cases h : xs = []
  · subst h; rw [VecDequeLib.dequePopBackFnOf_nil_eq validVecElem_int]; exact congrArg ITree.ret (cast_eq _ _)
  · rw [VecDequeLib.dequePopBackFnOf_ne_eq validVecElem_int _ h]
    dsimp only [dequePopBackFn]; simp only [h, ↓reduceDIte]; exact congrArg ITree.ret (cast_eq _ _)
theorem dequePopBackFnOf_int_eq : VecDequeLib.dequePopBackFnOf .int "deque_pop_back" = dequePopBackFn :=
  funext dequePopBackFnOf_int
@[simp] theorem dequeFreeFnOf_int (xs : List Int) :
    VecDequeLib.dequeFreeFnOf .int "deque_free" xs = .ret () := by
  rw [VecDequeLib.dequeFreeFnOf_eq]; exact congrArg ITree.ret (cast_eq _ _)
theorem dequeFreeFnOf_int_eq : VecDequeLib.dequeFreeFnOf .int "deque_free" = dequeFreeFn := funext dequeFreeFnOf_int

/-! ### 1b. `Vec<Int × Int>` (`"bkt_vec_*"`) Concrete `ITree` Models & `@[simp]` Unfolding Lemmas -/

def bktVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List KV) := fun _ => .ret []
def bktVecLenFn : List KV → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def bktVecPushFn : List KV × KV →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List KV))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def bktVecPopFn : List KV →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ KV) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List KV))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def bktVecIndexFn : List KV × Int → ITree (BaseE ⊕ₑ EmptyE) KV :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def bktVecIndexMutFn : List KV × Int →
    ITree (BaseE ⊕ₑ EmptyE)
      ((KV × (KV → ITree (BaseE ⊕ₑ EmptyE) (List KV))) ⊕ (Unit → ITree (BaseE ⊕ₑ EmptyE) (List KV))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1)))
      (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def bktVecFreeFn : List KV → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

@[simp] theorem vecNewFnOf_kvTy (u : Unit) : VecLib.vecNewFnOf kvTy "bkt_vec_new" u = .ret ([] : List KV) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_kvTy_eq : VecLib.vecNewFnOf kvTy "bkt_vec_new" = bktVecNewFn := funext vecNewFnOf_kvTy
@[simp] theorem vecLenFnOf_kvTy (xs : List KV) : VecLib.vecLenFnOf kvTy "bkt_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_kvTy]; exact cast_eq _ _
theorem vecLenFnOf_kvTy_eq : VecLib.vecLenFnOf kvTy "bkt_vec_len" = bktVecLenFn := funext vecLenFnOf_kvTy
@[simp] theorem vecPushFnOf_kvTy (xs : List KV) (x : KV) :
    VecLib.vecPushFnOf kvTy "bkt_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_kvTy]; exact cast_eq _ _
theorem vecPushFnOf_kvTy_eq : VecLib.vecPushFnOf kvTy "bkt_vec_push" = bktVecPushFn := funext fun ⟨xs, x⟩ => vecPushFnOf_kvTy xs x
@[simp] theorem vecPopFnOf_kvTy (xs : List KV) : VecLib.vecPopFnOf kvTy "bkt_vec_pop" xs = bktVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, bktVecPopFn]; rw [dite_eq_left validVecElem_kvTy]; exact cast_eq _ _
theorem vecPopFnOf_kvTy_eq : VecLib.vecPopFnOf kvTy "bkt_vec_pop" = bktVecPopFn := funext vecPopFnOf_kvTy
@[simp] theorem vecIndexFnOf_kvTy (xs : List KV) (idx : Int) :
    VecLib.vecIndexFnOf kvTy "bkt_vec_index" (xs, idx) = bktVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, bktVecIndexFn]; rw [dite_eq_left validVecElem_kvTy]; exact cast_eq _ _
theorem vecIndexFnOf_kvTy_eq : VecLib.vecIndexFnOf kvTy "bkt_vec_index" = bktVecIndexFn := funext fun ⟨xs, idx⟩ => vecIndexFnOf_kvTy xs idx
@[simp] theorem vecIndexMutFnOf_kvTy (xs : List KV) (idx : Int) :
    VecLib.vecIndexMutFnOf kvTy "bkt_vec_index_mut" (xs, idx) = bktVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, bktVecIndexMutFn]; rw [dite_eq_left validVecElem_kvTy]; exact cast_eq _ _
theorem vecIndexMutFnOf_kvTy_eq : VecLib.vecIndexMutFnOf kvTy "bkt_vec_index_mut" = bktVecIndexMutFn := funext fun ⟨xs, idx⟩ => vecIndexMutFnOf_kvTy xs idx
@[simp] theorem vecFreeFnOf_kvTy (xs : List KV) : VecLib.vecFreeFnOf kvTy "bkt_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_kvTy_eq : VecLib.vecFreeFnOf kvTy "bkt_vec_free" = bktVecFreeFn := funext vecFreeFnOf_kvTy

/-! ### 1c. `Vec<Vec<Int × Int>>` (`"hm_vec_*"`) Concrete `ITree` Models & `@[simp]` Unfolding Lemmas -/

def hmVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List KV)) := fun _ => .ret []
def hmVecLenFn : List (List KV) → ITree (BaseE ⊕ₑ EmptyE) Int := fun xs => .ret (xs.length : Int)
def hmVecPushFn : List (List KV) × List KV →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List KV)))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))
def hmVecPopFn : List (List KV) →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ List KV) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List KV)))) :=
  fun xs => if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)
def hmVecIndexFn : List (List KV) × Int → ITree (BaseE ⊕ₑ EmptyE) (List KV) :=
  fun p => if p.2 < 0 then ITree.unwind else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)
def hmVecIndexMutFn : List (List KV) × Int →
    ITree (BaseE ⊕ₑ EmptyE) ((List KV × (List KV → ITree (BaseE ⊕ₑ EmptyE) (List (List KV)))) ⊕
      (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (List KV)))) :=
  fun p => if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else Option.casesOn p.1[p.2.toNat]? (.ret (.inr (fun _ => .ret p.1)))
      (fun x => .ret (.inl (x, fun x' => .ret (p.1.set p.2.toNat x'))))
def hmVecFreeFn : List (List KV) → ITree (BaseE ⊕ₑ EmptyE) Unit := fun _ => .ret ()

@[simp] theorem vecNewFnOf_bucketTy (u : Unit) : VecLib.vecNewFnOf bucketTy "hm_vec_new" u = .ret ([] : List (List KV)) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]; exact cast_eq _ _
theorem vecNewFnOf_bucketTy_eq : VecLib.vecNewFnOf bucketTy "hm_vec_new" = hmVecNewFn := funext vecNewFnOf_bucketTy
@[simp] theorem vecLenFnOf_bucketTy (xs : List (List KV)) : VecLib.vecLenFnOf bucketTy "hm_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]; rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _
theorem vecLenFnOf_bucketTy_eq : VecLib.vecLenFnOf bucketTy "hm_vec_len" = hmVecLenFn := funext vecLenFnOf_bucketTy
@[simp] theorem vecPushFnOf_bucketTy (xs : List (List KV)) (x : List KV) :
    VecLib.vecPushFnOf bucketTy "hm_vec_push" (xs, x) = .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]; rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _
theorem vecPushFnOf_bucketTy_eq : VecLib.vecPushFnOf bucketTy "hm_vec_push" = hmVecPushFn := funext fun ⟨xs, x⟩ => vecPushFnOf_bucketTy xs x
@[simp] theorem vecPopFnOf_bucketTy (xs : List (List KV)) : VecLib.vecPopFnOf bucketTy "hm_vec_pop" xs = hmVecPopFn xs := by
  dsimp only [VecLib.vecPopFnOf, VecLib.vecPopCore, hmVecPopFn]; rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _
theorem vecPopFnOf_bucketTy_eq : VecLib.vecPopFnOf bucketTy "hm_vec_pop" = hmVecPopFn := funext vecPopFnOf_bucketTy
@[simp] theorem vecIndexFnOf_bucketTy (xs : List (List KV)) (idx : Int) :
    VecLib.vecIndexFnOf bucketTy "hm_vec_index" (xs, idx) = hmVecIndexFn (xs, idx) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore, hmVecIndexFn]; rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _
theorem vecIndexFnOf_bucketTy_eq : VecLib.vecIndexFnOf bucketTy "hm_vec_index" = hmVecIndexFn := funext fun ⟨xs, idx⟩ => vecIndexFnOf_bucketTy xs idx
@[simp] theorem vecIndexMutFnOf_bucketTy (xs : List (List KV)) (idx : Int) :
    VecLib.vecIndexMutFnOf bucketTy "hm_vec_index_mut" (xs, idx) = hmVecIndexMutFn (xs, idx) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore, hmVecIndexMutFn]; rw [dite_eq_left validVecElem_bucketTy]; exact cast_eq _ _
theorem vecIndexMutFnOf_bucketTy_eq : VecLib.vecIndexMutFnOf bucketTy "hm_vec_index_mut" = hmVecIndexMutFn := funext fun ⟨xs, idx⟩ => vecIndexMutFnOf_bucketTy xs idx
@[simp] theorem vecFreeFnOf_bucketTy (xs : List (List KV)) : VecLib.vecFreeFnOf bucketTy "hm_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]; exact cast_eq _ _
theorem vecFreeFnOf_bucketTy_eq : VecLib.vecFreeFnOf bucketTy "hm_vec_free" = hmVecFreeFn := funext vecFreeFnOf_bucketTy

end ContainerSetup

/-! ## Section 2: Modular Safe Borrow-Checked `LLBC` Declarations & Compilation -/

section Declarations

set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

@[reducible] private def noExtUnw : LLBCSharp.FunName → Bool := fun _ => Bool.false
@[reducible] private def extMayUnw : LLBCSharp.FunName → Bool := fun nm =>
  nm == "bkt_vec_index" || nm == "bkt_vec_index_mut" ||
  nm == "hm_vec_index" || nm == "hm_vec_index_mut" ||
  nm == "int_div_mod" || nm == "int_mod" ||
  nm == "bkt_find_key" || nm == "hm_entry_or_default" ||
  nm == "bkt_fold_max" || nm == "hm_fold_max" || nm == "hm_max_and_free" ||
  nm == "step_cw" || nm == "step_ccw" || nm == "step_ccw7" ||
  nm == "play_round" || nm == "play"

private abbrev dequePairTy : LLBC.Ty := .pair dequeIntTy dequeIntTy
private abbrev roundStateTy : LLBC.Ty := .pair dequePairTy hmTy

private def C_VAR : TypedVar := Var.of "c" .bool
private def U_VAR : TypedVar := Var.of "u_tmp" .unit
private def RET_UNIT : TypedVar := Var.of "ret" .unit
private def RET_INT : TypedVar := Var.of "ret" .int
private def RET_HM : TypedVar := Var.of "ret" hmTy
private def RET_REF_INT : TypedVar := Var.of "ret" (.refMut 0 .int)
private def RET_LR : TypedVar := Var.of "ret" dequePairTy
private def RET_ROUND : TypedVar := Var.of "ret" roundStateTy

-- 1. `hm_new() -> Vec<Vec<Int × Int>>`
private def SCORES_OWN : TypedVar := Var.of "scores" hmTy
private def SCORES_TMP : TypedVar := Var.of "scores_tmp" hmTy
private def M_SCORES : TypedVar := Var.of "m_scores" (.refMut 0 hmTy)
private def EMPTY_BKT : TypedVar := Var.of "empty_bkt" bucketTy
private def B_IDX : TypedVar := Var.of "b" .int

/-- Allocates an empty 16-bucket `HashMap<Int, Int>` (`emptyBuckets 16`). -/
def hmNewDecl : LLBC.FunDecl := {
  name := "hm_new", regions := [], params := [],
  locals := [SCORES_OWN.decl, SCORES_TMP.decl, M_SCORES.decl, EMPTY_BKT.decl, B_IDX.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_HM, retTy := hmTy,
  body := seq [
    call SCORES_OWN "hm_vec_new" [], B_IDX.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to ((i 16).le B_IDX.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          call EMPTY_BKT "bkt_vec_new" [], M_SCORES.assign_to (SCORES_OWN.borrowed Mut),
          call U_VAR "hm_vec_push" [M_SCORES.moved, EMPTY_BKT.moved],
          SCORES_TMP.assign_to SCORES_OWN.moved, SCORES_OWN.assign_to SCORES_TMP.moved,
          B_IDX.assign_to (B_IDX.copied.add (i 1)), continue_n 0 ]) ]),
    RET_HM.assign_to SCORES_OWN.moved, ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub hmVecNewFn),
      ("bkt_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf kvTy "bkt_vec_new").toSymbolicStub bktVecNewFn),
      ("hm_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub hmVecPushFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl hmNewDecl, (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub,
    (VecLib.vecNewSigOf kvTy "bkt_vec_new").toSymbolicStub, (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl hmNewDecl)

-- 2. `bkt_find_key<'0>(bkt: &'0 Vec<Int × Int>, k: Int) -> Int`
private def BKT_SHR : TypedVar := Var.of "bkt" (.ref 0 bucketTy)
private def R_BKT : TypedVar := Var.of "r_bkt" (.ref 0 bucketTy)
private def K_KEY : TypedVar := Var.of "k" .int
private def LEN_VAR : TypedVar := Var.of "len" .int
private def IDX_VAR : TypedVar := Var.of "idx" .int
private def KV_REF : TypedVar := Var.of "kv_ref" (.ref 0 kvTy)
private def KV_VAL : TypedVar := Var.of "kv" kvTy

/-- Scans `0..bkt_vec_len(&*bkt)` for the first `idx` with `(*bkt_vec_index(&*bkt, idx)).fst == k`,
    returning `idx` if found or `-1` if absent. -/
def bktFindKeyDecl : LLBC.FunDecl := {
  name := "bkt_find_key", regions := [0], params := [BKT_SHR.decl, K_KEY.decl],
  locals := [R_BKT.decl, LEN_VAR.decl, IDX_VAR.decl, KV_REF.decl, KV_VAL.decl, C_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    R_BKT.assign_to (BKT_SHR.deref.borrowed Shr), call LEN_VAR "bkt_vec_len" [R_BKT.moved],
    IDX_VAR.assign_to (i 0), RET_INT.assign_to (i (-1)),
    looping (seq [
      C_VAR.assign_to (LEN_VAR.copied.le IDX_VAR.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          R_BKT.assign_to (BKT_SHR.deref.borrowed Shr), call KV_REF "bkt_vec_index" [R_BKT.moved, IDX_VAR.copied],
          KV_VAL.assign_to (KV_REF.deref.copied), C_VAR.assign_to (((KV_VAL.field Fst).copied).eq K_KEY.copied),
          ifthen C_VAR.copied
            (seq [ RET_INT.assign_to IDX_VAR.copied, break_n 0 ])
            (seq [ IDX_VAR.assign_to (IDX_VAR.copied.add (i 1)), continue_n 0 ]) ]) ]),
    ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub bktVecLenFn),
      ("bkt_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf kvTy "bkt_vec_index").toSymbolicStub bktVecIndexFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl bktFindKeyDecl, (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub,
    (VecLib.vecIndexSigOf kvTy "bkt_vec_index").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl bktFindKeyDecl)

-- 3. `hm_entry_or_default<'0>(scores: &'0 mut Vec<Vec<Int × Int>>, k: Int) -> &'0 mut Int`
private def SCORES_MUT : TypedVar := Var.of "scores" (.refMut 0 hmTy)
private def BKT_MUT : TypedVar := Var.of "bkt" (.refMut 0 bucketTy)
private def M_BKT : TypedVar := Var.of "m_bkt" (.refMut 0 bucketTy)
private def KV_MUT : TypedVar := Var.of "kv_mut" (.refMut 0 kvTy)

/-- Rust `scores.entry(k).or_default()`: computes `b = int_mod(k, 16)`, borrows `bkt = hm_vec_index_mut(scores, b)`,
    scans via `bkt_find_key(&*bkt, k)`, appends `(k, 0)` if absent, and returns `&'0 mut (*bkt_vec_index_mut(bkt, idx)).snd`. -/
def hmEntryOrDefaultDecl : LLBC.FunDecl := {
  name := "hm_entry_or_default", regions := [0], params := [SCORES_MUT.decl, K_KEY.decl],
  locals := [B_IDX.decl, M_SCORES.decl, BKT_MUT.decl, R_BKT.decl, M_BKT.decl,
             IDX_VAR.decl, KV_VAL.decl, KV_MUT.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_REF_INT, retTy := .refMut 0 .int,
  body := seq [
    call B_IDX "int_mod" [K_KEY.copied, i 16], M_SCORES.assign_to (SCORES_MUT.deref.borrowed Mut),
    call BKT_MUT "hm_vec_index_mut" [M_SCORES.moved, B_IDX.copied],
    R_BKT.assign_to (BKT_MUT.deref.borrowed Shr), call IDX_VAR "bkt_find_key" [R_BKT.moved, K_KEY.copied],
    C_VAR.assign_to (IDX_VAR.copied.le (i (-1))),
    ifthen C_VAR.copied
      (seq [
        R_BKT.assign_to (BKT_MUT.deref.borrowed Shr), call IDX_VAR "bkt_vec_len" [R_BKT.moved],
        M_BKT.assign_to (BKT_MUT.deref.borrowed Mut), KV_VAL.assign_to (p K_KEY.copied (i 0)),
        call U_VAR "bkt_vec_push" [M_BKT.moved, KV_VAL.moved] ])
      skip,
    call KV_MUT "bkt_vec_index_mut" [BKT_MUT.moved, IDX_VAR.copied],
    RET_REF_INT.assign_to ((KV_MUT.deref.field Snd).borrowed Mut), ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl) Aoc.IntArith.int_mod),
      ("hm_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub hmVecIndexMutFn),
      ("bkt_find_key", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktFindKeyDecl) bkt_find_key),
      ("bkt_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub bktVecLenFn),
      ("bkt_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf kvTy "bkt_vec_push").toSymbolicStub bktVecPushFn),
      ("bkt_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf kvTy "bkt_vec_index_mut").toSymbolicStub bktVecIndexMutFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl hmEntryOrDefaultDecl, LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl,
    (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub, LLBCSharp.toSymbolicFunDecl bktFindKeyDecl,
    (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub, (VecLib.vecPushSigOf kvTy "bkt_vec_push").toSymbolicStub,
    (VecLib.vecIndexMutSigOf kvTy "bkt_vec_index_mut").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl hmEntryOrDefaultDecl)

-- 4. `bkt_fold_max<'0>(bkt: &'0 Vec<Int × Int>, acc: Int) -> Int`
private def ACC_VAR : TypedVar := Var.of "acc" .int
private def S_SCORE : TypedVar := Var.of "s" .int

/-- Folds `max` over all `(_, s)` entries in a single bucket starting from `acc`. -/
def bktFoldMaxDecl : LLBC.FunDecl := {
  name := "bkt_fold_max", regions := [0], params := [BKT_SHR.decl, ACC_VAR.decl],
  locals := [R_BKT.decl, LEN_VAR.decl, IDX_VAR.decl, KV_REF.decl, KV_VAL.decl, S_SCORE.decl, C_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    R_BKT.assign_to (BKT_SHR.deref.borrowed Shr), call LEN_VAR "bkt_vec_len" [R_BKT.moved],
    IDX_VAR.assign_to (i 0), RET_INT.assign_to ACC_VAR.copied,
    looping (seq [
      C_VAR.assign_to (LEN_VAR.copied.le IDX_VAR.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          R_BKT.assign_to (BKT_SHR.deref.borrowed Shr), call KV_REF "bkt_vec_index" [R_BKT.moved, IDX_VAR.copied],
          KV_VAL.assign_to (KV_REF.deref.copied), S_SCORE.assign_to ((KV_VAL.field Snd).copied),
          C_VAR.assign_to (S_SCORE.copied.le RET_INT.copied),
          ifthen C_VAR.copied skip (RET_INT.assign_to S_SCORE.copied),
          IDX_VAR.assign_to (IDX_VAR.copied.add (i 1)), continue_n 0 ]) ]),
    ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bkt_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub bktVecLenFn),
      ("bkt_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf kvTy "bkt_vec_index").toSymbolicStub bktVecIndexFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl bktFoldMaxDecl, (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub,
    (VecLib.vecIndexSigOf kvTy "bkt_vec_index").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl bktFoldMaxDecl)

-- 5. `hm_fold_max<'0>(scores: &'0 Vec<Vec<Int × Int>>) -> Int`
private def SCORES_SHR : TypedVar := Var.of "scores" (.ref 0 hmTy)
private def R_SCORES : TypedVar := Var.of "r_scores" (.ref 0 hmTy)

/-- Folds `max` across all buckets in `scores` starting from `0` (`bucketFoldMax`). -/
def hmFoldMaxDecl : LLBC.FunDecl := {
  name := "hm_fold_max", regions := [0], params := [SCORES_SHR.decl],
  locals := [R_SCORES.decl, BKT_SHR.decl, LEN_VAR.decl, B_IDX.decl, C_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    R_SCORES.assign_to (SCORES_SHR.deref.borrowed Shr), call LEN_VAR "hm_vec_len" [R_SCORES.moved],
    B_IDX.assign_to (i 0), RET_INT.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to (LEN_VAR.copied.le B_IDX.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          R_SCORES.assign_to (SCORES_SHR.deref.borrowed Shr), call BKT_SHR "hm_vec_index" [R_SCORES.moved, B_IDX.copied],
          call RET_INT "bkt_fold_max" [BKT_SHR.moved, RET_INT.copied],
          B_IDX.assign_to (B_IDX.copied.add (i 1)), continue_n 0 ]) ]),
    ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf bucketTy "hm_vec_len").toSymbolicStub hmVecLenFn),
      ("hm_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub hmVecIndexFn),
      ("bkt_fold_max", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktFoldMaxDecl) bkt_fold_max) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl hmFoldMaxDecl, (VecLib.vecLenSigOf bucketTy "hm_vec_len").toSymbolicStub,
    (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub, LLBCSharp.toSymbolicFunDecl bktFoldMaxDecl ]
  (LLBCSharp.toSymbolicFunDecl hmFoldMaxDecl)

-- 6. `hm_free(mut scores: Vec<Vec<Int × Int>>) -> Unit`
private def POP_BKT : TypedVar := Var.of "pop_bkt" (.sum .unit bucketTy)
private def INNER_BKT : TypedVar := Var.of "inner_bkt" bucketTy

/-- Pops and frees every inner `Vec<Int × Int>` bucket, then frees the outer `Vec`. -/
def hmFreeDecl : LLBC.FunDecl := {
  name := "hm_free", regions := [], params := [SCORES_OWN.decl],
  locals := [M_SCORES.decl, POP_BKT.decl, INNER_BKT.decl, U_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    looping (seq [
      M_SCORES.assign_to (SCORES_OWN.borrowed Mut), call POP_BKT "hm_vec_pop" [M_SCORES.moved],
      matchon POP_BKT.toPlace
        (seq [ U_VAR.assign_to ((POP_BKT.field Left).moved), break_n 0 ])
        (seq [ INNER_BKT.assign_to ((POP_BKT.field Right).moved),
               call U_VAR "bkt_vec_free" [INNER_BKT.moved], continue_n 0 ]) ]),
    call U_VAR "hm_vec_free" [SCORES_OWN.moved], RET_UNIT.assign_to u, ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_vec_pop", LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub hmVecPopFn),
      ("bkt_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf kvTy "bkt_vec_free").toSymbolicStub bktVecFreeFn),
      ("hm_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub hmVecFreeFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl hmFreeDecl, (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub,
    (VecLib.vecFreeSigOf kvTy "bkt_vec_free").toSymbolicStub, (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl hmFreeDecl)

-- 7. `hm_max_and_free(scores: Vec<Vec<Int × Int>>) -> Int`
/-- Folds `max` over all entries in `scores` (`for (_, s) in scores { if s > max_score { max_score = s } }`)
    and frees all inner bucket vectors plus the outer vector. -/
def hmMaxAndFreeDecl : LLBC.FunDecl := {
  name := "hm_max_and_free", regions := [], params := [SCORES_OWN.decl],
  locals := [SCORES_TMP.decl, R_SCORES.decl, U_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    R_SCORES.assign_to (SCORES_OWN.borrowed Shr), call RET_INT "hm_fold_max" [R_SCORES.moved],
    SCORES_TMP.assign_to SCORES_OWN.moved, SCORES_OWN.assign_to SCORES_TMP.moved,
    call U_VAR "hm_free" [SCORES_OWN.moved], ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("hm_fold_max", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFoldMaxDecl) hm_fold_max),
      ("hm_free", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFreeDecl) hm_free) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl hmMaxAndFreeDecl, LLBCSharp.toSymbolicFunDecl hmFoldMaxDecl,
    LLBCSharp.toSymbolicFunDecl hmFreeDecl ]
  (LLBCSharp.toSymbolicFunDecl hmMaxAndFreeDecl)

-- 8. `step_cw<'0>(left: &'0 mut VecDeque<Int>, right: &'0 mut VecDeque<Int>) -> Unit`
private def LEFT_MUT : TypedVar := Var.of "left" (.refMut 0 dequeIntTy)
private def RIGHT_MUT : TypedVar := Var.of "right" (.refMut 0 dequeIntTy)
private def R_DEQ : TypedVar := Var.of "r_deq" (.ref 0 dequeIntTy)
private def M_LEFT : TypedVar := Var.of "m_left" (.refMut 0 dequeIntTy)
private def M_RIGHT : TypedVar := Var.of "m_right" (.refMut 0 dequeIntTy)
private def OPT_X : TypedVar := Var.of "opt_x" optIntTy
private def X_VAL : TypedVar := Var.of "x" .int

/-- Clockwise zipper step (`2018/day09/src/main.rs:28-31`):
    `if right.is_empty() { std::mem::swap(&mut left, &mut right); } left.push_back(right.pop_front().unwrap());` -/
def stepCwDecl : LLBC.FunDecl := {
  name := "step_cw", regions := [0], params := [LEFT_MUT.decl, RIGHT_MUT.decl],
  locals := [R_DEQ.decl, M_LEFT.decl, M_RIGHT.decl, OPT_X.decl, X_VAL.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    R_DEQ.assign_to (RIGHT_MUT.deref.borrowed Shr), call C_VAR "deque_is_empty" [R_DEQ.moved],
    ifthen C_VAR.copied
      (seq [ M_LEFT.assign_to (LEFT_MUT.deref.borrowed Mut), M_RIGHT.assign_to (RIGHT_MUT.deref.borrowed Mut),
             call U_VAR "deque_swap" [M_LEFT.moved, M_RIGHT.moved] ])
      skip,
    M_RIGHT.assign_to (RIGHT_MUT.deref.borrowed Mut), call OPT_X "deque_pop_front" [M_RIGHT.moved],
    matchon OPT_X.toPlace panic
      (seq [ X_VAL.assign_to ((OPT_X.field Right).copied), M_LEFT.assign_to (LEFT_MUT.deref.borrowed Mut),
             call U_VAR "deque_push_back" [M_LEFT.moved, X_VAL.copied] ]),
    RET_UNIT.assign_to u, ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("deque_is_empty", LLBCSharp.wrapFnToSem (VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty").toSymbolicStub dequeIsEmptyFn),
      ("deque_swap", MemSwapLib.memSwapSem),
      ("deque_pop_front", LLBCSharp.wrapFnToSem (VecDequeLib.dequePopFrontSigOf .int "deque_pop_front").toSymbolicStub dequePopFrontFn),
      ("deque_push_back", LLBCSharp.wrapFnToSem (VecDequeLib.dequePushBackSigOf .int "deque_push_back").toSymbolicStub dequePushBackFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl stepCwDecl, (VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty").toSymbolicStub,
    (VecDequeLib.dequeSwapExternOf (Eff := EmptyE) .int "deque_swap").sig.toSymbolicStub,
    (VecDequeLib.dequePopFrontSigOf .int "deque_pop_front").toSymbolicStub,
    (VecDequeLib.dequePushBackSigOf .int "deque_push_back").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl stepCwDecl)

-- 9. `step_ccw<'0>(left: &'0 mut VecDeque<Int>, right: &'0 mut VecDeque<Int>) -> Unit`
/-- Counter-clockwise zipper step (`2018/day09/src/main.rs:18-21`):
    `if left.is_empty() { std::mem::swap(&mut left, &mut right); } right.push_front(left.pop_back().unwrap());` -/
def stepCcwDecl : LLBC.FunDecl := {
  name := "step_ccw", regions := [0], params := [LEFT_MUT.decl, RIGHT_MUT.decl],
  locals := [R_DEQ.decl, M_LEFT.decl, M_RIGHT.decl, OPT_X.decl, X_VAL.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    R_DEQ.assign_to (LEFT_MUT.deref.borrowed Shr), call C_VAR "deque_is_empty" [R_DEQ.moved],
    ifthen C_VAR.copied
      (seq [ M_LEFT.assign_to (LEFT_MUT.deref.borrowed Mut), M_RIGHT.assign_to (RIGHT_MUT.deref.borrowed Mut),
             call U_VAR "deque_swap" [M_LEFT.moved, M_RIGHT.moved] ])
      skip,
    M_LEFT.assign_to (LEFT_MUT.deref.borrowed Mut), call OPT_X "deque_pop_back" [M_LEFT.moved],
    matchon OPT_X.toPlace panic
      (seq [ X_VAL.assign_to ((OPT_X.field Right).copied), M_RIGHT.assign_to (RIGHT_MUT.deref.borrowed Mut),
             call U_VAR "deque_push_front" [M_RIGHT.moved, X_VAL.copied] ]),
    RET_UNIT.assign_to u, ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := noExtUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("deque_is_empty", LLBCSharp.wrapFnToSem (VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty").toSymbolicStub dequeIsEmptyFn),
      ("deque_swap", MemSwapLib.memSwapSem),
      ("deque_pop_back", LLBCSharp.wrapFnToSem (VecDequeLib.dequePopBackSigOf .int "deque_pop_back").toSymbolicStub dequePopBackFn),
      ("deque_push_front", LLBCSharp.wrapFnToSem (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub dequePushFrontFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl stepCcwDecl, (VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty").toSymbolicStub,
    (VecDequeLib.dequeSwapExternOf (Eff := EmptyE) .int "deque_swap").sig.toSymbolicStub,
    (VecDequeLib.dequePopBackSigOf .int "deque_pop_back").toSymbolicStub,
    (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl stepCcwDecl)

-- 10. `step_ccw7(mut left: VecDeque<Int>, mut right: VecDeque<Int>) -> (VecDeque<Int>, VecDeque<Int>)`
private def LEFT_OWN : TypedVar := Var.of "left" dequeIntTy
private def RIGHT_OWN : TypedVar := Var.of "right" dequeIntTy
private def LEFT_TMP : TypedVar := Var.of "left_tmp" dequeIntTy
private def RIGHT_TMP : TypedVar := Var.of "right_tmp" dequeIntTy
private def STEP_P : TypedVar := Var.of "step" .int

/-- 7-step CCW loop (`for _ in 0..7 { step_ccw(&mut left, &mut right); }` in `2018/day09/src/main.rs:17-22`). -/
def stepCcw7Decl : LLBC.FunDecl := {
  name := "step_ccw7", regions := [], params := [LEFT_OWN.decl, RIGHT_OWN.decl],
  locals := [LEFT_TMP.decl, RIGHT_TMP.decl, M_LEFT.decl, M_RIGHT.decl, STEP_P.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_LR, retTy := dequePairTy,
  body := seq [
    STEP_P.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to ((i 7).le STEP_P.copied),
      ifthen C_VAR.copied (break_n 0)
        (seq [
          M_LEFT.assign_to (LEFT_OWN.borrowed Mut), M_RIGHT.assign_to (RIGHT_OWN.borrowed Mut),
          call U_VAR "step_ccw" [M_LEFT.moved, M_RIGHT.moved],
          LEFT_TMP.assign_to LEFT_OWN.moved, LEFT_OWN.assign_to LEFT_TMP.moved,
          RIGHT_TMP.assign_to RIGHT_OWN.moved, RIGHT_OWN.assign_to RIGHT_TMP.moved,
          STEP_P.assign_to (STEP_P.copied.add (i 1)), continue_n 0 ]) ]),
    RET_LR.assign_to (p LEFT_OWN.moved RIGHT_OWN.moved), ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("step_ccw", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl stepCcwDecl) step_ccw) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl stepCcw7Decl, LLBCSharp.toSymbolicFunDecl stepCcwDecl ]
  (LLBCSharp.toSymbolicFunDecl stepCcw7Decl)

-- 11. `play_round(left, right, scores, marble, current_player) -> ((left, right), scores)`
private def MARBLE_P : TypedVar := Var.of "marble" .int
private def CUR_PLAYER_P : TypedVar := Var.of "current_player" .int
private def LR_PAIR : TypedVar := Var.of "lr_pair" dequePairTy
private def REM23_P : TypedVar := Var.of "rem23" .int
private def POPPED_P : TypedVar := Var.of "popped" .int
private def S_MUT_P : TypedVar := Var.of "s" (.refMut 0 .int)

/-- Single marble round (`2018/day09/src/main.rs:16-39`):
    - If `int_mod(marble, 23) == 0`: runs `step_ccw7`, pops `popped = deque_pop_front(&mut right).unwrap()`,
      borrows `s = hm_entry_or_default(&mut scores, current_player)`, and performs `*s = *s + marble; *s = *s + popped`.
    - Else: runs `step_cw` twice and `deque_push_front(&mut right, marble)`. -/
def playRoundDecl : LLBC.FunDecl := {
  name := "play_round", regions := [],
  params := [LEFT_OWN.decl, RIGHT_OWN.decl, SCORES_OWN.decl, MARBLE_P.decl, CUR_PLAYER_P.decl],
  locals := [LEFT_TMP.decl, RIGHT_TMP.decl, SCORES_TMP.decl, M_LEFT.decl, M_RIGHT.decl, M_SCORES.decl,
             LR_PAIR.decl, REM23_P.decl, OPT_X.decl, POPPED_P.decl, S_MUT_P.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_ROUND, retTy := roundStateTy,
  body := seq [
    call REM23_P "int_mod" [MARBLE_P.copied, i 23], C_VAR.assign_to (REM23_P.copied.eq (i 0)),
    ifthen C_VAR.copied
      (seq [
        call LR_PAIR "step_ccw7" [LEFT_OWN.moved, RIGHT_OWN.moved],
        LEFT_OWN.assign_to ((LR_PAIR.field Fst).moved), RIGHT_OWN.assign_to ((LR_PAIR.field Snd).moved),
        M_RIGHT.assign_to (RIGHT_OWN.borrowed Mut), call OPT_X "deque_pop_front" [M_RIGHT.moved],
        RIGHT_TMP.assign_to RIGHT_OWN.moved, RIGHT_OWN.assign_to RIGHT_TMP.moved,
        matchon OPT_X.toPlace panic (POPPED_P.assign_to ((OPT_X.field Right).copied)),
        M_SCORES.assign_to (SCORES_OWN.borrowed Mut),
        call S_MUT_P "hm_entry_or_default" [M_SCORES.moved, CUR_PLAYER_P.copied],
        S_MUT_P.deref.assign_to (S_MUT_P.deref.copied.add MARBLE_P.copied),
        S_MUT_P.deref.assign_to (S_MUT_P.deref.copied.add POPPED_P.copied),
        SCORES_TMP.assign_to SCORES_OWN.moved, SCORES_OWN.assign_to SCORES_TMP.moved ])
      (seq [
        M_LEFT.assign_to (LEFT_OWN.borrowed Mut), M_RIGHT.assign_to (RIGHT_OWN.borrowed Mut),
        call U_VAR "step_cw" [M_LEFT.moved, M_RIGHT.moved],
        LEFT_TMP.assign_to LEFT_OWN.moved, LEFT_OWN.assign_to LEFT_TMP.moved,
        RIGHT_TMP.assign_to RIGHT_OWN.moved, RIGHT_OWN.assign_to RIGHT_TMP.moved,
        M_LEFT.assign_to (LEFT_OWN.borrowed Mut), M_RIGHT.assign_to (RIGHT_OWN.borrowed Mut),
        call U_VAR "step_cw" [M_LEFT.moved, M_RIGHT.moved],
        LEFT_TMP.assign_to LEFT_OWN.moved, LEFT_OWN.assign_to LEFT_TMP.moved,
        M_RIGHT.assign_to (RIGHT_OWN.borrowed Mut),
        call U_VAR "deque_push_front" [M_RIGHT.moved, MARBLE_P.copied],
        RIGHT_TMP.assign_to RIGHT_OWN.moved, RIGHT_OWN.assign_to RIGHT_TMP.moved ]),
    LR_PAIR.assign_to (p LEFT_OWN.moved RIGHT_OWN.moved),
    RET_ROUND.assign_to (p LR_PAIR.moved SCORES_OWN.moved), ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl) Aoc.IntArith.int_mod),
      ("step_ccw7", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl stepCcw7Decl) step_ccw7),
      ("deque_pop_front", LLBCSharp.wrapFnToSem (VecDequeLib.dequePopFrontSigOf .int "deque_pop_front").toSymbolicStub dequePopFrontFn),
      ("hm_entry_or_default", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl hmEntryOrDefaultDecl) hm_entry_or_default),
      ("step_cw", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl stepCwDecl) step_cw),
      ("deque_push_front", LLBCSharp.wrapFnToSem (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub dequePushFrontFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl playRoundDecl, LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl,
    LLBCSharp.toSymbolicFunDecl stepCcw7Decl, (VecDequeLib.dequePopFrontSigOf .int "deque_pop_front").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl hmEntryOrDefaultDecl, LLBCSharp.toSymbolicFunDecl stepCwDecl,
    (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl playRoundDecl)

-- 12. `play(players: Int, last_points: Int) -> Int`
private def PLAYERS_P : TypedVar := Var.of "players" .int
private def LAST_PTS_P : TypedVar := Var.of "last_points" .int
private def ROUND_ST : TypedVar := Var.of "round_st" roundStateTy
private def NEXT_CP_P : TypedVar := Var.of "next_cp" .int

/-- Imperative translation of `fn play(players: usize, last_points: usize) -> usize`
    from `adventofcode-rust/2018/day09/src/main.rs:6-52`. -/
def playDecl : LLBC.FunDecl := {
  name := "play", regions := [], params := [PLAYERS_P.decl, LAST_PTS_P.decl],
  locals := [LEFT_OWN.decl, RIGHT_OWN.decl, RIGHT_TMP.decl, SCORES_OWN.decl, M_RIGHT.decl, LR_PAIR.decl,
             ROUND_ST.decl, MARBLE_P.decl, CUR_PLAYER_P.decl, NEXT_CP_P.decl, C_VAR.decl, U_VAR.decl],
  retVar := RET_INT, retTy := .int,
  body := seq [
    call LEFT_OWN "deque_new" [], call RIGHT_OWN "deque_new" [],
    MARBLE_P.assign_to (i 1), CUR_PLAYER_P.assign_to (i 0), call SCORES_OWN "hm_new" [],
    M_RIGHT.assign_to (RIGHT_OWN.borrowed Mut), call U_VAR "deque_push_front" [M_RIGHT.moved, i 0],
    RIGHT_TMP.assign_to RIGHT_OWN.moved, RIGHT_OWN.assign_to RIGHT_TMP.moved,
    looping (seq [
      C_VAR.assign_to (MARBLE_P.copied.le LAST_PTS_P.copied),
      ifthen C_VAR.copied
        (seq [
          call ROUND_ST "play_round"
            [LEFT_OWN.moved, RIGHT_OWN.moved, SCORES_OWN.moved, MARBLE_P.copied, CUR_PLAYER_P.copied],
          LR_PAIR.assign_to ((ROUND_ST.field Fst).moved), LEFT_OWN.assign_to ((LR_PAIR.field Fst).moved),
          RIGHT_OWN.assign_to ((LR_PAIR.field Snd).moved), SCORES_OWN.assign_to ((ROUND_ST.field Snd).moved),
          MARBLE_P.assign_to (MARBLE_P.copied.add (i 1)), NEXT_CP_P.assign_to (CUR_PLAYER_P.copied.add (i 1)),
          call CUR_PLAYER_P "int_mod" [NEXT_CP_P.moved, PLAYERS_P.copied], continue_n 0 ])
        (break_n 0) ]),
    call RET_INT "hm_max_and_free" [SCORES_OWN.moved],
    call U_VAR "deque_free" [LEFT_OWN.moved], call U_VAR "deque_free" [RIGHT_OWN.moved], ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("deque_new", LLBCSharp.wrapFnToSem (VecDequeLib.dequeNewSigOf .int "deque_new").toSymbolicStub dequeNewFn),
      ("hm_new", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmNewDecl) hm_new),
      ("deque_push_front", LLBCSharp.wrapFnToSem (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub dequePushFrontFn),
      ("play_round", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl playRoundDecl) play_round),
      ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl) Aoc.IntArith.int_mod),
      ("hm_max_and_free", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmMaxAndFreeDecl) hm_max_and_free),
      ("deque_free", LLBCSharp.wrapFnToSem (VecDequeLib.dequeFreeSigOf .int "deque_free").toSymbolicStub dequeFreeFn) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl playDecl, (VecDequeLib.dequeNewSigOf .int "deque_new").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl hmNewDecl, (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl playRoundDecl, LLBCSharp.toSymbolicFunDecl Aoc.IntArith.intModDecl,
    LLBCSharp.toSymbolicFunDecl hmMaxAndFreeDecl, (VecDequeLib.dequeFreeSigOf .int "deque_free").toSymbolicStub ]
  (LLBCSharp.toSymbolicFunDecl playDecl)

-- 13. `main() -> Unit`
private def S1_M : TypedVar := Var.of "s1" .int
private def S2_M : TypedVar := Var.of "s2" .int

/-- Closed entry point verifying canonical AoC 2018 Day 09 examples (`play(9, 25) == 32`, `play(10, 25) == 32`). -/
def mainDecl : LLBC.FunDecl := {
  name := "main", regions := [], params := [],
  locals := [S1_M.decl, S2_M.decl, C_VAR.decl],
  retVar := RET_UNIT, retTy := .unit,
  body := seq [
    call S1_M "play" [i 9, i 25], C_VAR.assign_to (S1_M.copied.eq (i 32)), assert_ C_VAR.copied,
    call S2_M "play" [i 10, i 25], C_VAR.assign_to (S2_M.copied.eq (i 32)), assert_ C_VAR.copied,
    RET_UNIT.assign_to u, ret ]
}

#compile_llbc (eff := EmptyE) (fuel := 60) (externMayUnwind := extMayUnw)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("play", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl playDecl) play) ]
    fun _ => none)
  [ LLBCSharp.toSymbolicFunDecl mainDecl, LLBCSharp.toSymbolicFunDecl playDecl ]
  (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFuns : LLBC.Prog :=
  Aoc.IntArith.intArithDecls ++
    [hmNewDecl, bktFindKeyDecl, hmEntryOrDefaultDecl,
     bktFoldMaxDecl, hmFoldMaxDecl, hmFreeDecl, hmMaxAndFreeDecl,
     stepCwDecl, stepCcwDecl, stepCcw7Decl, playRoundDecl, playDecl, mainDecl]

def symExternStubs : LLBCSharp.Prog :=
  [ (VecDequeLib.dequeNewSigOf .int "deque_new").toSymbolicStub, (VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty").toSymbolicStub,
    (VecDequeLib.dequePushBackSigOf .int "deque_push_back").toSymbolicStub, (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub,
    (VecDequeLib.dequePopFrontSigOf .int "deque_pop_front").toSymbolicStub, (VecDequeLib.dequePopBackSigOf .int "deque_pop_back").toSymbolicStub,
    (VecDequeLib.dequeFreeSigOf .int "deque_free").toSymbolicStub, (MemSwapLib.memSwapSigOf dequeIntTy "deque_swap").toSymbolicStub,
    (VecLib.vecNewSigOf kvTy "bkt_vec_new").toSymbolicStub, (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub,
    (VecLib.vecPushSigOf kvTy "bkt_vec_push").toSymbolicStub, (VecLib.vecPopSigOf kvTy "bkt_vec_pop").toSymbolicStub,
    (VecLib.vecIndexSigOf kvTy "bkt_vec_index").toSymbolicStub, (VecLib.vecIndexMutSigOf kvTy "bkt_vec_index_mut").toSymbolicStub,
    (VecLib.vecFreeSigOf kvTy "bkt_vec_free").toSymbolicStub,
    (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub, (VecLib.vecLenSigOf bucketTy "hm_vec_len").toSymbolicStub,
    (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub, (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub,
    (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub, (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub,
    (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub ]

def symProg : LLBCSharp.Prog := LLBCSharp.toSymbolicProg safeFuns ++ symExternStubs

end Declarations

/-! ## Section 3: Universal `wpPure` Correctness & Unwrap/Panic-Freedom (`wp_play` & `wp_main`) -/

section WPSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private theorem wpPure_later_intro {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by rw [wpPure_later]; imodintro; inext; exact h

private theorem wpPure_wand {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R}
    {Φ₁ Φ₂ : R → IProp GF} (ht : ⊢ wpPure ⊤ t Φ₁) (hΦ : ⊢ ∀ x, Φ₁ x -∗ Φ₂ x) : ⊢ wpPure ⊤ t Φ₂ := by
  dsimp only [wpPure, ITree.Iris.wp] at ht ⊢
  iapply (wpWith_wand (Φ₁ := Φ₁))
  · exact hΦ
  · exact ht

private theorem wpPure_catchUnwind_apply {α : Type} (t : ITree (BaseE ⊕ₑ EmptyE) α) (Q : α → Prop)
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝))) (Φ : α ⊕ PUnit → IProp GF)
    (hΦ : ⊢ ∀ x, ⌜Q x⌝ -∗ Φ (.inl x)) : ⊢ wpPure ⊤ t.catchUnwind Φ := by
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

theorem bktVecIndexFn_ok {xs : List KV} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    bktVecIndexFn (xs, idx) = .ret ((xs[idx.toNat]'hlt).1, (xs[idx.toNat]'hlt).2) := by
  simp [bktVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem bktVecIndexMutFn_ok {xs : List KV} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    bktVecIndexMutFn (xs, idx) = .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [bktVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem hmVecIndexFn_ok {xs : List (List KV)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    hmVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [hmVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]
theorem hmVecIndexMutFn_ok {xs : List (List KV)} {idx : Int} (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    hmVecIndexMutFn (xs, idx) = .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [hmVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

/-! ### 3a. 16-Bucket `HashMap<Int, Int>` `wpPure` Specifications -/

private theorem replicate_append_singleton {α : Type} (n : Nat) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private theorem list_append_singleton_set_last {α : Type} (xs : List α) (a b : α) :
    (xs ++ [a]).set xs.length b = xs ++ [b] := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

theorem wp_hm_new :
    ⊢@{IProp GF} wpPure ⊤ (hm_new ()) (fun scores => iprop(⌜scores = emptyBuckets 16⌝)) := by
  unfold hm_new
  dsimp only [hmVecNewFn, bktVecNewFn, hmVecPushFn, VecLib.tyModel, VecLib.vecSpec,
    LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun out => iprop(⌜out.2.2.1 = emptyBuckets 16⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜0 ≤ a.1 ∧ a.1 ≤ 16 ∧ a.2.1 = List.replicate a.1.toNat ([] : List KV)⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%ha0, %ha16, %hrep⟩
      by_cases hge : (16 : Int) ≤ a.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have heq16 : a.1.toNat = 16 := by omega
        rw [hrep, heq16]; rfl
      · simp only [hge, ↓reduceIte]
        apply wpPure_later_intro; apply wpPure_later_intro; erw [wpPure_ret]
        imodintro; inext; ipureintro; dsimp only
        refine ⟨by omega, by omega, ?_⟩
        rw [hrep, show (a.1 + 1).toNat = a.1.toNat + 1 by omega]
        exact replicate_append_singleton a.1.toNat []
    · ipureintro; dsimp only; exact ⟨by omega, by omega, rfl⟩
  · iintro %out %hout; erw [wpPure_ret]; imodintro; ipureintro; exact hout

theorem wp_bkt_find_key (bkt : List KV) (k : Int) :
    ⊢@{IProp GF} wpPure ⊤ (bkt_find_key (bkt, k))
      (fun idx => iprop(⌜(idx = -1 ∧ ∀ p ∈ bkt, p.1 ≠ k) ∨
        (0 ≤ idx ∧ ∃ hlt : idx.toNat < bkt.length,
          (bkt[idx.toNat]'hlt).1 = k ∧
          ∀ j (hj : j < idx.toNat), (bkt[j]'(Nat.lt_trans hj hlt)).1 ≠ k)⌝)) := by
  unfold bkt_find_key
  dsimp only [bktVecLenFn, VecLib.tyModel, VecLib.vecSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds; wp_bind
  let Post (idx : Int) : Prop :=
    (idx = -1 ∧ ∀ p ∈ bkt, p.1 ≠ k) ∨
      (0 ≤ idx ∧ ∃ hlt : idx.toNat < bkt.length,
        (bkt[idx.toNat]'hlt).1 = k ∧
        ∀ j (hj : j < idx.toNat), (bkt[j]'(Nat.lt_trans hj hlt)).1 ≠ k)
  refine wpPure_wand (Φ₁ := fun
    | .inl val => iprop(⌜(∃ u, val.2.2 [] = .ret u) ∧ Post val.1.2.2.2.2.2.2.2.1⌝)
    | .inr (.inl _) => iprop(False)
    | .inr (.inr val) => iprop(⌜Post val.1.2.2.2.2.2.1⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.1 = bkt ∧ a.1.2.2.1 = k ∧ a.1.2.2.2.1 = (bkt.length : Int) ∧
        a.1.2.2.2.2.1 = -1 ∧ 0 ≤ a.1.2.1 ∧
        ∃ hile : a.1.2.1.toNat ≤ bkt.length, a.1.2.1 ≤ (bkt.length : Int) ∧
          ∀ j (hj : j < a.1.2.1.toNat), (bkt[j]'(Nat.lt_of_lt_of_le hj hile)).1 ≠ k⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%hbkt, %hk, %hlen, %hret, %hi0, %hile_nat, %hile, %hprev⟩
      by_cases hge : a.1.2.2.2.1 ≤ a.1.2.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have hi_eq : a.1.2.1.toNat = bkt.length := by omega
        refine Or.inl ⟨hret, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact hprev j (by omega)
      · simp only [hge, ↓reduceIte]
        have hlt : a.1.2.1.toNat < bkt.length := by omega
        apply wpPure_later_intro
        rw [hbkt, bktVecIndexFn_ok hi0 hlt, ITree.catchUnwind_ret]; simp_binds
        by_cases heq_k : (bkt[a.1.2.1.toNat]'hlt).1 = a.1.2.2.1
        · simp only [heq_k, ↓reduceIte]; erw [wpPure_ret]
          imodintro; ipureintro; dsimp only
          refine ⟨⟨_, rfl⟩, Or.inr ⟨hi0, hlt, ?_, fun j hj => hprev j hj⟩⟩
          rw [← hk]; exact heq_k
        · simp only [heq_k, ↓reduceIte]; erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          refine ⟨rfl, hk, hlen, hret, by omega, by omega, by omega, fun j hj => ?_⟩
          have hj_le : j ≤ a.1.2.1.toNat := by omega
          rcases Nat.lt_or_eq_of_le hj_le with hj_lt | rfl
          · exact hprev j hj_lt
          · rw [← hk]; exact heq_k
    · ipureintro; dsimp only
      exact ⟨rfl, rfl, rfl, rfl, by omega, Nat.zero_le _, by omega, fun _ hj => by simp at hj⟩
  · iintro %r Hr
    rcases r with ⟨v1, bc1, bc2⟩ | (bad | val)
    · irevert Hr; iintro ⟨⟨%u, %hu⟩, %hpost⟩; dsimp only at hu hpost ⊢
      rw [hu]; simp_binds; erw [wpPure_ret]; imodintro; ipureintro; exact hpost
    · iexfalso; iexact Hr
    · irevert Hr; iintro %hpost; dsimp only
      erw [wpPure_ret]; imodintro; ipureintro; exact hpost

theorem wp_hm_entry_or_default {scores : List (List KV)} {players : Nat} {scoreFn : ScoreFn} {k : Int}
    (hm : BucketScoresMatch (modBucketIdx 16) scores players scoreFn)
    (hk0 : 0 ≤ k) (hk : k.toNat < players) :
    ⊢@{IProp GF} wpPure ⊤ (hm_entry_or_default (scores, k))
      (fun res => iprop(∃ back,
        ⌜res = .inl (scoreFn k.toNat, back) ∧
          ∀ v' : Int, back v' = .ret (bucketInsert (modBucketIdx 16) k v' scores)⌝)) := by
  have hmod0 : 0 ≤ k % 16 := Int.emod_nonneg k (by decide)
  have hbi_eq : (k % 16).toNat = modBucketIdx 16 k := rfl
  have hblt : (k % 16).toNat < scores.length := by rw [hbi_eq]; exact hm.1.2.1 k hk0
  have hgetD : assocGetD k (scores[modBucketIdx 16 k]'(by rw [← hbi_eq]; exact hblt)) = scoreFn k.toNat := by
    have hg := bucketScoresMatch_getD hm hk0 hk
    unfold bucketGetD at hg
    have hbi' : modBucketIdx 16 k < scores.length := by rw [← hbi_eq]; exact hblt
    simpa [hbi'] using hg
  unfold hm_entry_or_default
  dsimp only [bktVecLenFn, bktVecPushFn, VecLib.tyModel, VecLib.vecSpec, LLBC.AdtSpec.model,
    LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; wp_bind
  refine wpPure_catchUnwind_apply _ _ (Aoc.IntArith.wp_int_mod k 16 hk0 (by decide)) _ ?_
  iintro %b %hb; subst hb; dsimp only
  apply wpPure_later_intro
  erw [hmVecIndexMutFn_ok hmod0 hblt]; simp_binds
  let bkt : List KV := scores[(k % 16).toNat]'hblt
  apply wpPure_later_intro; wp_bind
  refine wpPure_catchUnwind_apply _ _ (wp_bkt_find_key bkt k) _ ?_
  iintro %idx %hidx; dsimp only
  rcases hidx with ⟨rfl, hmiss⟩ | ⟨hidx0, hlt, hkey, hfirst⟩
  · simp only [Int.le_refl, ↓reduceIte]
    apply wpPure_later_intro; simp_binds
    apply wpPure_later_intro; simp_binds
    apply wpPure_later_intro
    have hlen0 : 0 ≤ (bkt.length : Int) := by omega
    have hlen_lt : (bkt.length : Int).toNat < (bkt ++ [(k, 0)]).length := by simp
    erw [bktVecIndexMutFn_ok hlen0 hlen_lt]; simp_binds
    erw [wpPure_ret]; imodintro
    have hlast_eq : (bkt ++ [(k, 0)])[(bkt.length : Int).toNat]'hlen_lt = (k, 0) := by
      simp [Int.toNat_natCast]
    have hmiss_spec := append_singleton_eq_assocInsert bkt k 0 hmiss
    have hscore0 : scoreFn k.toNat = 0 := by
      rw [← hgetD]; simpa [bkt, hbi_eq] using hmiss_spec.2.1
    iexists _; ipureintro
    refine ⟨?_, fun v' => ?_⟩
    · rw [hlast_eq, hscore0]
    · simp_binds
      apply congrArg ITree.ret
      rw [Int.toNat_natCast, list_append_singleton_set_last,
          (append_singleton_eq_assocInsert bkt k v' hmiss).2.2]
      unfold bucketInsert
      have hbi' : modBucketIdx 16 k < scores.length := by rw [← hbi_eq]; exact hblt
      simp [hbi', bkt, hbi_eq]
  · have hnle : ¬ (idx ≤ -1) := by omega
    simp only [hnle, ↓reduceIte]
    apply wpPure_later_intro
    erw [bktVecIndexMutFn_ok hidx0 hlt]; simp_binds
    erw [wpPure_ret]; imodintro
    have hfound_val : (bkt[idx.toNat]'hlt).2 = scoreFn k.toNat := by
      have h1 := (set_eq_assocInsert bkt hlt k 0 hkey hfirst).1
      rw [← hgetD]; simpa [bkt, hbi_eq] using h1
    iexists _; ipureintro
    refine ⟨by rw [hfound_val], fun v' => ?_⟩
    simp_binds
    rw [hkey, (set_eq_assocInsert bkt hlt k v' hkey hfirst).2]
    unfold bucketInsert
    have hbi' : modBucketIdx 16 k < scores.length := by rw [← hbi_eq]; exact hblt
    simp [hbi', bkt, hbi_eq]

theorem wp_bkt_fold_max (bkt : List KV) (acc₀ : Int) :
    ⊢@{IProp GF} wpPure ⊤ (bkt_fold_max (bkt, acc₀))
      (fun r => iprop(⌜r = bkt.foldl (fun a kv => max a kv.2) acc₀⌝)) := by
  unfold bkt_fold_max
  dsimp only [bktVecLenFn, VecLib.tyModel, VecLib.vecSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl _ => iprop(False)
    | .inr val => iprop(⌜val.1.2.2.2.2.2.1 = bkt.foldl (fun a kv => max a kv.2) acc₀⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.2.1 = bkt ∧ a.1.2.2.2.1 = (bkt.length : Int) ∧
        0 ≤ a.1.2.2.1 ∧ a.1.2.2.1 ≤ (bkt.length : Int) ∧
        a.1.2.2.2.2.1 = (bkt.take a.1.2.2.1.toNat).foldl (fun acc kv => max acc kv.2) acc₀⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%hbkt, %hlen, %hi0, %hile, %hacc⟩
      by_cases hge : a.1.2.2.2.1 ≤ a.1.2.2.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have hi_eq : a.1.2.2.1.toNat = bkt.length := by omega
        rw [hacc, hi_eq, List.take_length]
      · simp only [hge, ↓reduceIte]
        have hlt : a.1.2.2.1.toNat < bkt.length := by omega
        apply wpPure_later_intro
        rw [hbkt, bktVecIndexFn_ok hi0 hlt, ITree.catchUnwind_ret]; simp_binds
        have htake_succ :
            (bkt.take (a.1.2.2.1 + 1).toNat).foldl (fun acc kv => max acc kv.2) acc₀ =
              max a.1.2.2.2.2.1 (bkt[a.1.2.2.1.toNat]'hlt).2 := by
          rw [show (a.1.2.2.1 + 1).toNat = a.1.2.2.1.toNat + 1 by omega,
              List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]
        by_cases hle_s : (bkt[a.1.2.2.1.toNat]'hlt).2 ≤ a.1.2.2.2.2.1
        · simp only [hle_s, ↓reduceIte]; erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          refine ⟨rfl, hlen, by omega, by omega, ?_⟩
          rw [htake_succ, ← ite_le_eq_max]; simp [hle_s]
        · simp only [hle_s, ↓reduceIte]; erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          refine ⟨rfl, hlen, by omega, by omega, ?_⟩
          rw [htake_succ, ← ite_le_eq_max]; simp [hle_s]
    · ipureintro; dsimp only; exact ⟨rfl, rfl, by omega, by omega, rfl⟩
  · iintro %r Hr
    rcases r with bad | val
    · iexfalso; iexact Hr
    · irevert Hr; iintro %hpost; dsimp only
      erw [wpPure_ret]; imodintro; ipureintro; exact hpost

theorem wp_hm_fold_max (scores : List (List KV)) :
    ⊢@{IProp GF} wpPure ⊤ (hm_fold_max scores)
      (fun r => iprop(⌜r = bucketFoldMax scores⌝)) := by
  unfold hm_fold_max
  dsimp only [hmVecLenFn, VecLib.tyModel, VecLib.vecSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds; wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl _ => iprop(False)
    | .inr (.inl _) => iprop(False)
    | .inr (.inr val) => iprop(⌜val.1.2.2.2.1 = bucketFoldMax scores⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.1.2.2.2.1 = scores ∧ a.1.2.1 = (scores.length : Int) ∧
        0 ≤ a.1.1 ∧ a.1.1 ≤ (scores.length : Int) ∧
        a.1.2.2.1 = bucketFoldMax (scores.take a.1.1.toNat)⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%hsc, %hlen, %hb0, %hble, %hacc⟩
      by_cases hge : a.1.2.1 ≤ a.1.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have hb_eq : a.1.1.toNat = scores.length := by omega
        rw [hacc, hb_eq, bucketFoldMax_take_length]
      · simp only [hge, ↓reduceIte]
        have hlt : a.1.1.toNat < scores.length := by omega
        apply wpPure_later_intro
        rw [hsc, hmVecIndexFn_ok hb0 hlt, ITree.catchUnwind_ret]; simp_binds
        apply wpPure_later_intro; wp_bind
        refine wpPure_catchUnwind_apply _ _
          (wp_bkt_fold_max (scores[a.1.1.toNat]'hlt) a.1.2.2.1) _ ?_
        iintro %acc' %hacc'; dsimp only
        erw [wpPure_ret]; imodintro; inext; ipureintro; dsimp only
        refine ⟨rfl, hlen, by omega, by omega, ?_⟩
        rw [hacc', hacc, show (a.1.1 + 1).toNat = a.1.1.toNat + 1 by omega,
            bucketFoldMax_take_succ scores hlt]
    · ipureintro; dsimp only; exact ⟨rfl, rfl, by omega, by omega, rfl⟩
  · iintro %r Hr
    rcases r with bad | (bad | val)
    · iexfalso; iexact Hr
    · iexfalso; iexact Hr
    · irevert Hr; iintro %hpost; dsimp only
      erw [wpPure_ret]; imodintro; ipureintro; exact hpost

theorem wp_hm_free (scores : List (List KV)) :
    ⊢@{IProp GF} wpPure ⊤ (hm_free scores) (fun r => iprop(⌜r = ()⌝)) := by
  unfold hm_free
  dsimp only [bktVecFreeFn, hmVecFreeFn, VecLib.tyModel, VecLib.vecSpec, LLBC.AdtSpec.model,
    LLBC.ModelTy.LeanTy, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_bind
  refine wpPure_wand (Φ₁ := fun (_, back) => iprop(⌜back () = .ret []⌝)) ?_ ?_
  · refine wp_loop_inv_apply (fun _ => iprop(⌜True⌝)) _ _ _ ?_ ?_
    · iintro %a %_; apply wpPure_later_intro
      by_cases hnil : a.1 = []
      · simp only [hmVecPopFn, hnil, ↓reduceDIte]; simp_binds; erw [wpPure_ret]
        imodintro; ipureintro; rfl
      · simp only [hmVecPopFn, hnil, ↓reduceDIte]; simp_binds
        apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
        imodintro; inext; ipureintro; trivial
    · ipureintro; trivial
  · iintro %p %hback; rcases p with ⟨_, back⟩; dsimp only at hback ⊢
    rw [hback]; simp_binds; apply wpPure_later_intro; erw [wpPure_ret]
    imodintro; ipureintro; trivial

theorem wp_hm_max_and_free (scores : List (List KV)) :
    ⊢@{IProp GF} wpPure ⊤ (hm_max_and_free scores)
      (fun r => iprop(⌜r = bucketFoldMax scores⌝)) := by
  unfold hm_max_and_free
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_hm_fold_max scores) ?_
  iintro %mx %hmx
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_hm_free scores) ?_
  iintro %_ _; erw [wpPure_ret]; imodintro; ipureintro; exact hmx

/-! ### 3b. Two-`VecDeque` Zipper, Single-Round, & Full `play` `wpPure` Specifications -/

private theorem getLast_eq_getLast! {l : List Int} (hl : l ≠ []) : l.getLast hl = l.getLast! := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (List.cons_ne_nil y ys)

private theorem head_eq_head! {l : List Int} (hl : l ≠ []) : l.head hl = l.head! := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ _ => rfl

theorem wp_step_cw {left right : List Int} (hne : left ++ right ≠ []) :
    ⊢@{IProp GF} wpPure ⊤ (step_cw (left, right))
      (fun res => iprop(∃ back,
        ⌜res = .inl ((), back) ∧ back () = .ret (zipperStepCW left right)⌝)) := by
  unfold step_cw
  dsimp only [dequeIsEmptyFn, dequePushBackFn, MemSwapLib.memSwapSem, VecLib.tyModel,
    VecDequeLib.vecDequeSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds
  rcases right with _ | ⟨y, ys⟩
  · rcases left with _ | ⟨x, xs⟩
    · exact False.elim (hne rfl)
    · simp only [List.isEmpty_nil, ↓reduceIte, dequePopFrontFn, List.cons_ne_nil, ↓reduceDIte,
        List.head_cons, List.tail_cons]
      apply wpPure_later_intro; apply wpPure_later_intro; simp_binds
      apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
      imodintro; iexists _; ipureintro
      exact ⟨rfl, by simp [zipperStepCW, List.head!]⟩
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, dequePopFrontFn,
      List.cons_ne_nil, ↓reduceDIte, List.head_cons, List.tail_cons]
    apply wpPure_later_intro; simp_binds
    apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
    imodintro; iexists _; ipureintro
    exact ⟨rfl, by simp [zipperStepCW, List.head!]⟩

theorem wp_step_ccw {left right : List Int} (hne : left ++ right ≠ []) :
    ⊢@{IProp GF} wpPure ⊤ (step_ccw (left, right))
      (fun res => iprop(∃ back,
        ⌜res = .inl ((), back) ∧ back () = .ret (zipperStepCCW left right)⌝)) := by
  unfold step_ccw
  dsimp only [dequeIsEmptyFn, dequePushFrontFn, MemSwapLib.memSwapSem, VecLib.tyModel,
    VecDequeLib.vecDequeSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro; simp_binds
  rcases left with _ | ⟨x, xs⟩
  · have hr : right ≠ [] := by simpa using hne
    simp only [List.isEmpty_nil, ↓reduceIte, dequePopBackFn, hr, ↓reduceDIte]
    apply wpPure_later_intro; apply wpPure_later_intro; simp_binds
    apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
    imodintro; iexists _; ipureintro
    exact ⟨rfl, by simp [zipperStepCCW, getLast_eq_getLast! hr]⟩
  · have hl : x :: xs ≠ [] := List.cons_ne_nil x xs
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, dequePopBackFn, hl, ↓reduceDIte]
    apply wpPure_later_intro; simp_binds
    apply wpPure_later_intro; simp_binds; erw [wpPure_ret]
    imodintro; iexists _; ipureintro
    exact ⟨rfl, by simp [zipperStepCCW, hl, getLast_eq_getLast! hl]⟩

theorem wp_step_ccw7 {left₀ right₀ : List Int} (hne : left₀ ++ right₀ ≠ []) :
    ⊢@{IProp GF} wpPure ⊤ (step_ccw7 (left₀, right₀))
      (fun (l7, r7) => iprop(⌜toRing l7 r7 = rotateCCWN 7 (toRing left₀ right₀) ∧
        l7 ++ r7 ≠ [] ∧ r7 ≠ []⌝)) := by
  unfold step_ccw7
  wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl _ => iprop(False)
    | .inr b => iprop(⌜toRing b.2.1 b.2.2.1 = rotateCCWN 7 (toRing left₀ right₀) ∧
        b.2.1 ++ b.2.2.1 ≠ [] ∧ b.2.2.1 ≠ []⌝)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜0 ≤ a.2.2.1 ∧ CCWLoopInv left₀ right₀ a.1 a.2.1 a.2.2.1.toNat⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%hs0, %hinv⟩
      by_cases hge : (7 : Int) ≤ a.2.2.1
      · simp only [hge, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have hs7 : a.2.2.1.toNat = 7 := by have := hinv.1; omega
        rw [hs7] at hinv
        exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2 (by omega)⟩
      · simp only [hge, ↓reduceIte]
        apply wpPure_later_intro; wp_bind
        refine wpPure_wand (wp_step_ccw hinv.2.2.1) ?_
        iintro %res ⟨%back, %hres, %hback⟩
        rw [hres]; dsimp only; rw [hback]; simp_binds
        erw [wpPure_ret]; imodintro; inext; ipureintro; dsimp only
        have hstep := ccwLoopInv_step hinv (by omega)
        rcases heq : zipperStepCCW a.1 a.2.1 with ⟨l', r'⟩
        rw [heq] at hstep; dsimp only at hstep ⊢
        rw [show (a.2.2.1 + 1).toNat = a.2.2.1.toNat + 1 by omega]
        exact ⟨by omega, hstep⟩
    · ipureintro; dsimp only; exact ⟨by omega, ccwLoopInv_zero left₀ right₀ hne⟩
  · iintro %r Hr
    rcases r with bad | b
    · iexfalso; iexact Hr
    · irevert Hr; iintro %hb; dsimp only
      erw [wpPure_ret]; imodintro; ipureintro; exact hb

theorem wp_play_round {players : Nat} {left right : List Int} {scores : List (List KV)}
    {scoreFn : ScoreFn} {marble current_player : Int}
    (hm1 : 1 ≤ marble) (hcp0 : 0 ≤ current_player) (hcplt : current_player.toNat < players)
    (hring : MarbleRingInv (toRing left right) marble.toNat)
    (hscores : MarbleScoresInv players scoreFn marble.toNat)
    (hmap : BucketScoresMatch (modBucketIdx 16) scores players scoreFn) :
    ⊢@{IProp GF} wpPure ⊤ (play_round (left, right, scores, marble, current_player))
      (fun ((left', right'), scores') =>
        iprop(⌜let (ring', scoreFn') :=
            marbleStep players (toRing left right) scoreFn marble.toNat current_player.toNat
          toRing left' right' = ring' ∧
          MarbleRingInv ring' (marble.toNat + 1) ∧
          MarbleScoresInv players scoreFn' (marble.toNat + 1) ∧
          BucketScoresMatch (modBucketIdx 16) scores' players scoreFn'⌝)) := by
  have hm_cast : ((marble.toNat : Nat) : Int) = marble := Int.toNat_of_nonneg (by omega)
  have hpres := marbleStep_preserves_inv players (toRing left right) scoreFn
    marble.toNat current_player.toNat hcplt hring hscores
  unfold play_round
  dsimp only
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (Aoc.IntArith.wp_int_mod marble 23 (by omega) (by decide)) ?_
  iintro %rem23 %hrem; subst hrem
  by_cases hmod0 : marble % 23 = 0
  · simp only [hmod0, ↓reduceIte]
    have hmod_nat : marble.toNat % 23 = 0 := (int_emod_23_eq_zero_iff (by omega)).mp hmod0
    have hlen2 : 2 ≤ (toRing left right).length := hring.two_le_length_of_mod23 hmod_nat
    have hring_ne : toRing left right ≠ [] := fun hnil => by rw [hnil] at hlen2; simp at hlen2
    have hne : left ++ right ≠ [] := (toRing_ne_nil_iff left right).mp hring_ne
    apply wpPure_later_intro; wp_bind
    refine wpPure_wand (wp_step_ccw7 hne) ?_
    iintro %lr7 %hlr7; rcases lr7 with ⟨l7, r7⟩; dsimp only at hlr7 ⊢
    rcases hlr7 with ⟨hrot7, _, hr7_ne⟩
    apply wpPure_later_intro
    simp only [dequePopFrontFn, hr7_ne, ↓reduceDIte]; simp_binds
    apply wpPure_later_intro; wp_bind
    refine wpPure_wand (wp_hm_entry_or_default hmap hcp0 hcplt) ?_
    iintro %eres ⟨%back, %heres, %hback⟩
    rw [heres]; dsimp only
    rw [hback (scoreFn current_player.toNat + marble + r7.head hr7_ne)]; simp_binds
    erw [wpPure_ret]; imodintro; ipureintro
    have hpop := zipper_ccw7_pop_of_rot players left right l7 r7 scoreFn
      marble.toNat current_player.toNat hlen2 hrot7 hr7_ne
    have hms_eq : marbleStep players (toRing left right) scoreFn marble.toNat current_player.toNat =
        (toRing l7 r7.tail, updateScore scoreFn current_player.toNat (marble + r7.head!)) := by
      rw [hpop.2.2.2.2.2.2 hmod_nat, hm_cast]
    rw [hms_eq] at hpres ⊢
    dsimp only at hpres ⊢
    refine ⟨rfl, hpres.1, hpres.2, ?_⟩
    rw [head_eq_head! hr7_ne]
    exact bucketScoresMatch_insert hmap hcp0 hcplt
      (scoreFn current_player.toNat + marble + r7.head!) (marble + r7.head!) (by omega)
  · simp only [hmod0, ↓reduceIte]
    have hmod_nat : marble.toNat % 23 ≠ 0 := fun h => hmod0 ((int_emod_23_eq_zero_iff (by omega)).mpr h)
    have hlen1 : 1 ≤ (toRing left right).length := hring.2.1
    have hring_ne : toRing left right ≠ [] := fun hnil => by rw [hnil] at hlen1; simp at hlen1
    have hne : left ++ right ≠ [] := (toRing_ne_nil_iff left right).mp hring_ne
    have hnon23 := zipper_non23_round_spec players left right scoreFn
      marble.toNat current_player.toNat hne hmod_nat
    apply wpPure_later_intro; wp_bind
    refine wpPure_wand (wp_step_cw hne) ?_
    iintro %res1 ⟨%back1, %hres1, %hback1⟩
    rw [hres1]; dsimp only; rw [hback1]; simp_binds
    rcases hcw1 : zipperStepCW left right with ⟨l2, r2⟩
    rw [hcw1] at hnon23; dsimp only at hnon23 ⊢
    apply wpPure_later_intro; wp_bind
    refine wpPure_wand (wp_step_cw hnon23.1) ?_
    iintro %res2 ⟨%back2, %hres2, %hback2⟩
    rw [hres2]; dsimp only; rw [hback2]; simp_binds
    rcases hcw2 : zipperStepCW l2 r2 with ⟨l4, r4⟩
    rw [hcw2] at hnon23; dsimp only at hnon23 ⊢
    apply wpPure_later_intro
    erw [wpPure_ret]; imodintro; ipureintro
    rw [hm_cast] at hnon23
    rw [hnon23.2.2.1] at hpres ⊢
    exact ⟨rfl, hpres.1, hpres.2, hmap⟩

private def PlayOuterInv (players last_points : Int)
    (left right : List Int) (scores : List (List KV)) (marble current_player : Int) : Prop :=
  1 ≤ marble ∧ marble ≤ last_points + 1 ∧
  0 ≤ current_player ∧ current_player < players ∧
  ∃ scoreFn : ScoreFn,
    MarbleRingInv (toRing left right) marble.toNat ∧
    MarbleScoresInv players.toNat scoreFn marble.toNat ∧
    BucketScoresMatch (modBucketIdx 16) scores players.toNat scoreFn ∧
    runMarbleGame players.toNat [0] zeroScores 1 0 last_points.toNat =
      runMarbleGame players.toNat (toRing left right) scoreFn marble.toNat current_player.toNat
        (last_points.toNat + 1 - marble.toNat)

theorem wp_play_aux (players last_points : Int) (hp : 0 < players) (hlp : 0 ≤ last_points) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (play (players, last_points))
      (fun r => iprop(⌜r = marbleGameMaxScore players.toNat last_points.toNat⌝)) := by
  have hp_nat : 0 < players.toNat := by omega
  unfold play
  dsimp only [dequeNewFn, dequePushFrontFn, dequeFreeFn]
  apply wpPure_later_intro; simp_binds
  apply wpPure_later_intro; simp_binds
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_hm_new (hlc := hlc) (GF := GF)) ?_
  iintro %scores₀ %hscores₀; subst hscores₀
  apply wpPure_later_intro; simp_binds
  wp_bind
  refine wpPure_wand (Φ₁ := fun
    | .inl out =>
      iprop(⌜bucketFoldMax out.2.2.2.2.2.2.2.1 =
        marbleGameMaxScore players.toNat last_points.toNat⌝)
    | .inr _ => iprop(False)) ?_ ?_
  · refine wp_loop_inv_apply
      (fun a => iprop(⌜a.2.1 = last_points ∧ a.2.2.2.2.1 = players ∧
        PlayOuterInv players last_points a.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
          a.2.2.2.1 a.1⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%hlp_eq, %hp_eq, %hinv⟩
      obtain ⟨hm1, hmle, hcp0, hcplt, scoreFn, hring, hscores, hmap, hrun⟩ := hinv
      by_cases hcond : a.2.2.2.1 ≤ a.2.1
      · simp only [hcond, ↓reduceIte]
        have hm_le_lp : a.2.2.2.1.toNat ≤ last_points.toNat := by omega
        have hcplt_nat : a.1.toNat < players.toNat := by omega
        apply wpPure_later_intro; wp_bind
        refine wpPure_catchUnwind_apply _ _
          (wp_play_round hm1 hcp0 hcplt_nat hring hscores hmap) _ ?_
        iintro %st %hst; rcases st with ⟨⟨l', r'⟩, scores'⟩; dsimp only at hst ⊢
        apply wpPure_later_intro; wp_bind
        rw [hp_eq]
        refine wpPure_catchUnwind_apply _ _
          (Aoc.IntArith.wp_int_mod (a.1 + 1) players (by omega) hp) _ ?_
        iintro %cp' %hcp'; subst hcp'; dsimp only
        erw [wpPure_ret]; imodintro; inext; ipureintro; dsimp only
        refine ⟨hlp_eq, rfl, by omega, by omega,
          (int_next_player_bounds a.1 hp).1, (int_next_player_bounds a.1 hp).2, ?_⟩
        rw [runMarbleGame_unfold_step players.toNat (toRing a.2.2.1 a.2.2.2.2.2.1) scoreFn hm_le_lp]
          at hrun
        rcases hms : marbleStep players.toNat (toRing a.2.2.1 a.2.2.2.2.2.1) scoreFn
          a.2.2.2.1.toNat a.1.toNat with ⟨ring', scoreFn'⟩
        rw [hms] at hst hrun
        rcases hst with ⟨hring_eq, hring', hscores', hmap'⟩
        refine ⟨scoreFn', ?_, ?_, hmap', ?_⟩
        · rwa [hring_eq, show (a.2.2.2.1 + 1).toNat = a.2.2.2.1.toNat + 1 by omega]
        · rwa [show (a.2.2.2.1 + 1).toNat = a.2.2.2.1.toNat + 1 by omega]
        · rw [hring_eq, show (a.2.2.2.1 + 1).toNat = a.2.2.2.1.toNat + 1 by omega,
              int_next_player_toNat hcp0 hp]
          exact hrun
      · simp only [hcond, ↓reduceIte]; erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have hm_end : a.2.2.2.1.toNat = last_points.toNat + 1 := by omega
        rw [hm_end, runMarbleGame_done] at hrun
        unfold marbleGameMaxScore
        rw [hrun, bucketFoldMax_eq_maxScoreList hmap]
    · ipureintro; dsimp only
      obtain ⟨hr0, hs0⟩ := marbleGame_init_inv players.toNat
      refine ⟨rfl, rfl, by omega, by omega, by omega, hp, zeroScores, hr0, hs0,
        bucketScoresMatch_empty_mod (by decide) players.toNat, ?_⟩
      simp [toRing, show last_points.toNat + 1 - 1 = last_points.toNat by omega]
  · iintro %r Hr
    rcases r with out | bad
    · irevert Hr; iintro %hmax; dsimp only
      apply wpPure_later_intro; wp_bind
      refine wpPure_wand (wp_hm_max_and_free out.2.2.2.2.2.2.2.1) ?_
      iintro %mx %hmx
      apply wpPure_later_intro; simp_binds
      apply wpPure_later_intro; simp_binds
      erw [wpPure_ret]; imodintro; ipureintro
      rw [hmx, hmax]
    · iexfalso; iexact Hr

end WPSpecs

/-- Universal `wpPure` algorithmic correctness and OOB/unwrap/panic-freedom theorem for `play`:
    for ALL `players last_points : Int` with `0 < players` and `0 ≤ last_points`, none of the
    `.unwrap()` calls on `deque_pop_front` / `deque_pop_back` or `HashMap` bucket accesses ever
    panic, all dynamic buffers are cleanly freed, and `play(players, last_points)` returns
    `marbleGameMaxScore players.toNat last_points.toNat`. -/
theorem wp_play {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (players last_points : Int) (hp : 0 < players) (hlp : 0 ≤ last_points) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (play (players, last_points))
      (fun r => iprop(⌜r = marbleGameMaxScore players.toNat last_points.toNat⌝)) :=
  wp_play_aux players last_points hp hlp

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  unfold main
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_play 9 25 (by decide) (by decide)) ?_
  iintro %s1 %hs1
  rw [show (9 : Int).toNat = 9 from rfl, show (25 : Int).toNat = 25 from rfl,
      marbleGameMaxScore_9_25] at hs1
  subst hs1; simp only [↓reduceIte]
  apply wpPure_later_intro; wp_bind
  refine wpPure_wand (wp_play 10 25 (by decide) (by decide)) ?_
  iintro %s2 %hs2
  rw [show (10 : Int).toNat = 10 from rfl, show (25 : Int).toNat = 25 from rfl,
      marbleGameMaxScore_10_25] at hs2
  subst hs2; simp only [↓reduceIte]
  erw [wpPure_ret]; imodintro; ipureintro; trivial

/-! ## Section 4: Linking & Closed End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

noncomputable def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("hm_new", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmNewDecl) hm_new),
      ("bkt_find_key", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktFindKeyDecl) bkt_find_key),
      ("hm_entry_or_default", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl hmEntryOrDefaultDecl) hm_entry_or_default),
      ("bkt_fold_max", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bktFoldMaxDecl) bkt_fold_max),
      ("hm_fold_max", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFoldMaxDecl) hm_fold_max),
      ("hm_free", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmFreeDecl) hm_free),
      ("hm_max_and_free", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl hmMaxAndFreeDecl) hm_max_and_free),
      ("step_cw", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl stepCwDecl) step_cw),
      ("step_ccw", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl stepCcwDecl) step_ccw),
      ("step_ccw7", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl stepCcw7Decl) step_ccw7),
      ("play_round", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl playRoundDecl) play_round),
      ("play", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl playDecl) play),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    Aoc.IntArith.intArithDecls_fnEnv

noncomputable def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns, safeFuns := safeFuns, safeFnEnv := safeFnEnv,
    adtEnv := fun {_ _ _} => VecDequeLib.vecAndDequeAdtEnv,
    adtEnv_wf := fun {_ _ _} => VecDequeLib.vecAndDequeAdtEnv_wf }

private theorem linkedProg_toSymbolicProg_eq : linkedProg.toSymbolicProg = symProg := rfl

private theorem linkedProg_allSigNames_nodup : (linkedProg.allSigs.map (·.name)).Nodup := by
  have heq : linkedProg.allSigs.map (·.name) =
      ["int_div_mod", "int_div", "int_mod", "div2", "mod2", "pow10", "num_digits10",
       "hm_new", "bkt_find_key", "hm_entry_or_default", "bkt_fold_max", "hm_fold_max",
       "hm_free", "hm_max_and_free", "step_cw", "step_ccw", "step_ccw7", "play_round",
       "play", "main",
       "deque_new", "deque_is_empty", "deque_push_back", "deque_push_front",
       "deque_pop_front", "deque_pop_back", "deque_free", "deque_swap",
       "bkt_vec_new", "bkt_vec_len", "bkt_vec_push", "bkt_vec_pop",
       "bkt_vec_index", "bkt_vec_index_mut", "bkt_vec_free",
       "hm_vec_new", "hm_vec_len", "hm_vec_push", "hm_vec_pop",
       "hm_vec_index", "hm_vec_index_mut", "hm_vec_free"] := rfl
  rw [heq]; decide

private theorem fnEnv_deque_new : linkedProg.fnEnv "deque_new" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequeNewSigOf .int "deque_new").toSymbolicStub dequeNewFn) := by
  change some (VecDequeLib.dequeNewExternOf .int "deque_new").fSem = _; dsimp only [VecDequeLib.dequeNewExternOf, ExternFun.ofFnLean]; rw [dequeNewFnOf_int_eq]
private theorem fnEnv_deque_is_empty : linkedProg.fnEnv "deque_is_empty" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty").toSymbolicStub dequeIsEmptyFn) := by
  change some (VecDequeLib.dequeIsEmptyExternOf .int "deque_is_empty").fSem = _; dsimp only [VecDequeLib.dequeIsEmptyExternOf, ExternFun.ofFnLean]; rw [dequeIsEmptyFnOf_int_eq]
private theorem fnEnv_deque_push_back : linkedProg.fnEnv "deque_push_back" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequePushBackSigOf .int "deque_push_back").toSymbolicStub dequePushBackFn) := by
  change some (VecDequeLib.dequePushBackExternOf .int "deque_push_back").fSem = _; dsimp only [VecDequeLib.dequePushBackExternOf, ExternFun.ofFnLean]; rw [dequePushBackFnOf_int_eq]
private theorem fnEnv_deque_push_front : linkedProg.fnEnv "deque_push_front" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequePushFrontSigOf .int "deque_push_front").toSymbolicStub dequePushFrontFn) := by
  change some (VecDequeLib.dequePushFrontExternOf .int "deque_push_front").fSem = _; dsimp only [VecDequeLib.dequePushFrontExternOf, ExternFun.ofFnLean]; rw [dequePushFrontFnOf_int_eq]
private theorem fnEnv_deque_pop_front : linkedProg.fnEnv "deque_pop_front" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequePopFrontSigOf .int "deque_pop_front").toSymbolicStub dequePopFrontFn) := by
  change some (VecDequeLib.dequePopFrontExternOf .int "deque_pop_front").fSem = _; dsimp only [VecDequeLib.dequePopFrontExternOf, ExternFun.ofFnLean]; rw [dequePopFrontFnOf_int_eq]
private theorem fnEnv_deque_pop_back : linkedProg.fnEnv "deque_pop_back" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequePopBackSigOf .int "deque_pop_back").toSymbolicStub dequePopBackFn) := by
  change some (VecDequeLib.dequePopBackExternOf .int "deque_pop_back").fSem = _; dsimp only [VecDequeLib.dequePopBackExternOf, ExternFun.ofFnLean]; rw [dequePopBackFnOf_int_eq]
private theorem fnEnv_deque_free : linkedProg.fnEnv "deque_free" = some (LLBCSharp.wrapFnToSem (VecDequeLib.dequeFreeSigOf .int "deque_free").toSymbolicStub dequeFreeFn) := by
  change some (VecDequeLib.dequeFreeExternOf .int "deque_free").fSem = _; dsimp only [VecDequeLib.dequeFreeExternOf, ExternFun.ofFnLean]; rw [dequeFreeFnOf_int_eq]
private theorem fnEnv_deque_swap : linkedProg.fnEnv "deque_swap" = some MemSwapLib.memSwapSem := rfl

private theorem fnEnv_bkt_vec_new : linkedProg.fnEnv "bkt_vec_new" = some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf kvTy "bkt_vec_new").toSymbolicStub bktVecNewFn) := by
  change some (VecLib.vecNewExternOf kvTy "bkt_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_kvTy_eq]
private theorem fnEnv_bkt_vec_len : linkedProg.fnEnv "bkt_vec_len" = some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf kvTy "bkt_vec_len").toSymbolicStub bktVecLenFn) := by
  change some (VecLib.vecLenExternOf kvTy "bkt_vec_len").fSem = _; dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [vecLenFnOf_kvTy_eq]
private theorem fnEnv_bkt_vec_push : linkedProg.fnEnv "bkt_vec_push" = some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf kvTy "bkt_vec_push").toSymbolicStub bktVecPushFn) := by
  change some (VecLib.vecPushExternOf kvTy "bkt_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_kvTy_eq]
private theorem fnEnv_bkt_vec_index : linkedProg.fnEnv "bkt_vec_index" = some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf kvTy "bkt_vec_index").toSymbolicStub bktVecIndexFn) := by
  change some (VecLib.vecIndexExternOf kvTy "bkt_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [vecIndexFnOf_kvTy_eq]
private theorem fnEnv_bkt_vec_index_mut : linkedProg.fnEnv "bkt_vec_index_mut" = some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf kvTy "bkt_vec_index_mut").toSymbolicStub bktVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf kvTy "bkt_vec_index_mut").fSem = _; dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]; rw [vecIndexMutFnOf_kvTy_eq]
private theorem fnEnv_bkt_vec_free : linkedProg.fnEnv "bkt_vec_free" = some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf kvTy "bkt_vec_free").toSymbolicStub bktVecFreeFn) := by
  change some (VecLib.vecFreeExternOf kvTy "bkt_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_kvTy_eq]

private theorem fnEnv_hm_vec_new : linkedProg.fnEnv "hm_vec_new" = some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf bucketTy "hm_vec_new").toSymbolicStub hmVecNewFn) := by
  change some (VecLib.vecNewExternOf bucketTy "hm_vec_new").fSem = _; dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_bucketTy_eq]
private theorem fnEnv_hm_vec_len : linkedProg.fnEnv "hm_vec_len" = some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf bucketTy "hm_vec_len").toSymbolicStub hmVecLenFn) := by
  change some (VecLib.vecLenExternOf bucketTy "hm_vec_len").fSem = _; dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [vecLenFnOf_bucketTy_eq]
private theorem fnEnv_hm_vec_push : linkedProg.fnEnv "hm_vec_push" = some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf bucketTy "hm_vec_push").toSymbolicStub hmVecPushFn) := by
  change some (VecLib.vecPushExternOf bucketTy "hm_vec_push").fSem = _; dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_bucketTy_eq]
private theorem fnEnv_hm_vec_pop : linkedProg.fnEnv "hm_vec_pop" = some (LLBCSharp.wrapFnToSem (VecLib.vecPopSigOf bucketTy "hm_vec_pop").toSymbolicStub hmVecPopFn) := by
  change some (VecLib.vecPopExternOf bucketTy "hm_vec_pop").fSem = _; dsimp only [VecLib.vecPopExternOf, ExternFun.ofFnLean]; rw [vecPopFnOf_bucketTy_eq]
private theorem fnEnv_hm_vec_index : linkedProg.fnEnv "hm_vec_index" = some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf bucketTy "hm_vec_index").toSymbolicStub hmVecIndexFn) := by
  change some (VecLib.vecIndexExternOf bucketTy "hm_vec_index").fSem = _; dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [vecIndexFnOf_bucketTy_eq]
private theorem fnEnv_hm_vec_index_mut : linkedProg.fnEnv "hm_vec_index_mut" = some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut").toSymbolicStub hmVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf bucketTy "hm_vec_index_mut").fSem = _; dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]; rw [vecIndexMutFnOf_bucketTy_eq]
private theorem fnEnv_hm_vec_free : linkedProg.fnEnv "hm_vec_free" = some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf bucketTy "hm_vec_free").toSymbolicStub hmVecFreeFn) := by
  change some (VecLib.vecFreeExternOf bucketTy "hm_vec_free").fSem = _; dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_bucketTy_eq]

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
  rcases hfd with hlib | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aoc.IntArith.intArithDecls_borrowChecksSem_of_extends
      (by intro fn hfn; simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
            _root_.or_false] at hfn; rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro fn hfn; simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
            _root_.or_false] at hfn; rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (LLBCSharp.toSymbolicFunDecl fd) (List.mem_map_of_mem hlib)
  · refine ⟨_, rfl, lift_bc hm_new_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmNewDecl).body.calledFuns,
        f = "hm_vec_new" ∨ f = "bkt_vec_new" ∨ f = "hm_vec_push" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_hm_vec_new⟩ | exact ⟨rfl, fnEnv_bkt_vec_new⟩ | exact ⟨rfl, fnEnv_hm_vec_push⟩
  · refine ⟨_, rfl, lift_bc bkt_find_key_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bktFindKeyDecl).body.calledFuns,
        f = "bkt_vec_len" ∨ f = "bkt_vec_index" := by decide
    rcases hc fn hfn with rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_bkt_vec_len⟩ | exact ⟨rfl, fnEnv_bkt_vec_index⟩
  · refine ⟨_, rfl, lift_bc hm_entry_or_default_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmEntryOrDefaultDecl).body.calledFuns,
        f = "int_mod" ∨ f = "hm_vec_index_mut" ∨ f = "bkt_find_key" ∨
        f = "bkt_vec_len" ∨ f = "bkt_vec_push" ∨ f = "bkt_vec_index_mut" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_hm_vec_index_mut⟩ |
        exact ⟨rfl, fnEnv_bkt_vec_len⟩ | exact ⟨rfl, fnEnv_bkt_vec_push⟩ | exact ⟨rfl, fnEnv_bkt_vec_index_mut⟩
  · refine ⟨_, rfl, lift_bc bkt_fold_max_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bktFoldMaxDecl).body.calledFuns,
        f = "bkt_vec_len" ∨ f = "bkt_vec_index" := by decide
    rcases hc fn hfn with rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_bkt_vec_len⟩ | exact ⟨rfl, fnEnv_bkt_vec_index⟩
  · refine ⟨_, rfl, lift_bc hm_fold_max_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmFoldMaxDecl).body.calledFuns,
        f = "hm_vec_len" ∨ f = "hm_vec_index" ∨ f = "bkt_fold_max" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_hm_vec_len⟩ | exact ⟨rfl, fnEnv_hm_vec_index⟩
  · refine ⟨_, rfl, lift_bc hm_free_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmFreeDecl).body.calledFuns,
        f = "hm_vec_pop" ∨ f = "bkt_vec_free" ∨ f = "hm_vec_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_hm_vec_pop⟩ | exact ⟨rfl, fnEnv_bkt_vec_free⟩ | exact ⟨rfl, fnEnv_hm_vec_free⟩
  · refine ⟨_, rfl, lift_bc hm_max_and_free_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl hmMaxAndFreeDecl).body.calledFuns,
        f = "hm_fold_max" ∨ f = "hm_free" := by decide
    rcases hc fn hfn with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc step_cw_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl stepCwDecl).body.calledFuns,
        f = "deque_is_empty" ∨ f = "deque_swap" ∨ f = "deque_pop_front" ∨ f = "deque_push_back" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_deque_is_empty⟩ | exact ⟨rfl, fnEnv_deque_swap⟩ |
        exact ⟨rfl, fnEnv_deque_pop_front⟩ | exact ⟨rfl, fnEnv_deque_push_back⟩
  · refine ⟨_, rfl, lift_bc step_ccw_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl stepCcwDecl).body.calledFuns,
        f = "deque_is_empty" ∨ f = "deque_swap" ∨ f = "deque_pop_back" ∨ f = "deque_push_front" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, fnEnv_deque_is_empty⟩ | exact ⟨rfl, fnEnv_deque_swap⟩ |
        exact ⟨rfl, fnEnv_deque_pop_back⟩ | exact ⟨rfl, fnEnv_deque_push_front⟩
  · refine ⟨_, rfl, lift_bc step_ccw7_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl stepCcw7Decl).body.calledFuns, f = "step_ccw" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, rfl⟩
  · refine ⟨_, rfl, lift_bc play_round_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl playRoundDecl).body.calledFuns,
        f = "int_mod" ∨ f = "step_ccw7" ∨ f = "deque_pop_front" ∨
        f = "hm_entry_or_default" ∨ f = "step_cw" ∨ f = "deque_push_front" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_deque_pop_front⟩ | exact ⟨rfl, fnEnv_deque_push_front⟩
  · refine ⟨_, rfl, lift_bc play_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl playDecl).body.calledFuns,
        f = "deque_new" ∨ f = "hm_new" ∨ f = "deque_push_front" ∨ f = "play_round" ∨
        f = "int_mod" ∨ f = "hm_max_and_free" ∨ f = "deque_free" := by decide
    rcases hc fn hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, fnEnv_deque_new⟩ |
        exact ⟨rfl, fnEnv_deque_push_front⟩ | exact ⟨rfl, fnEnv_deque_free⟩
  · refine ⟨_, rfl, lift_bc main_borrow_checks.to_borrowChecksSem fun fn hfn => ?_⟩
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns, f = "play" := by decide
    rcases hc fn hfn with rfl; exact ⟨rfl, rfl⟩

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

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2018 Day 09 (`play`):
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` never panics, never unwraps
    `None` on `VecDeque::pop_front` / `VecDeque::pop_back`, never accesses out-of-bounds memory,
    allocates and frees both `VecDeque<Int>` zipper buffers plus all 16 inner `Vec<Int × Int>`
    hash-map buckets and the outer `Vec<Vec<Int × Int>>` bucket vector across both runs
    (`play(9, 25) == 32` and `play(10, 25) == 32`), and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2018_day09_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp (lp := linkedProg)
    linkedProg_allSigNames_nodup ?_ safe_borrowChecksSem ?_
    (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl)
      (f_main := main) rfl rfl rfl HEq.rfl)
    wp_main
  · intro ef hef; simp only [linkedProg, externFuns, List.mem_append] at hef
    rcases hef with (hdeq | hbkt) | hhm
    · simp only [dequeExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hdeq
      rcases hdeq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecDequeLib.dequeNew_wellFormed .int "deque_new"
      · exact VecDequeLib.dequeIsEmpty_wellFormed .int "deque_is_empty"
      · exact VecDequeLib.dequePushBack_wellFormed .int "deque_push_back"
      · exact VecDequeLib.dequePushFront_wellFormed .int "deque_push_front"
      · exact VecDequeLib.dequePopFront_wellFormed .int "deque_pop_front"
      · exact VecDequeLib.dequePopBack_wellFormed .int "deque_pop_back"
      · exact VecDequeLib.dequeFree_wellFormed .int "deque_free"
      · exact VecDequeLib.dequeSwap_wellFormed .int "deque_swap"
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef hbkt
    · exact vecExternFunsOf_wf _ _ _ _ _ _ _ _ ef hhm
  · intro _ ef hef; simp only [linkedProg, externFuns, List.mem_append] at hef
    rcases hef with (hdeq | hbkt) | hhm
    · simp only [dequeExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hdeq
      rcases hdeq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecDequeLib.dequeNew_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequeIsEmpty_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequePushBack_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequePushFront_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequePopFront_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequePopBack_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequeFree_externFnBodySound .int validVecElem_int VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequeSwap_externFnBodySound_empty .int validVecElem_int rfl
    · simp only [bktExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at hbkt
      rcases hbkt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound kvTy validVecElem_kvTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
    · simp only [hmExternFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil, _root_.or_false] at hhm
      rcases hhm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound bucketTy validVecElem_bucketTy VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def aoc2018Day09ExternSigs : List FunSig :=
  [ VecDequeLib.dequeNewSigOf .int "deque_new", VecDequeLib.dequeIsEmptySigOf .int "deque_is_empty",
    VecDequeLib.dequePushBackSigOf .int "deque_push_back", VecDequeLib.dequePushFrontSigOf .int "deque_push_front",
    VecDequeLib.dequePopFrontSigOf .int "deque_pop_front", VecDequeLib.dequePopBackSigOf .int "deque_pop_back",
    VecDequeLib.dequeFreeSigOf .int "deque_free", MemSwapLib.memSwapSigOf dequeIntTy "deque_swap",
    VecLib.vecNewSigOf kvTy "bkt_vec_new", VecLib.vecLenSigOf kvTy "bkt_vec_len",
    VecLib.vecPushSigOf kvTy "bkt_vec_push", VecLib.vecPopSigOf kvTy "bkt_vec_pop",
    VecLib.vecIndexSigOf kvTy "bkt_vec_index", VecLib.vecIndexMutSigOf kvTy "bkt_vec_index_mut",
    VecLib.vecFreeSigOf kvTy "bkt_vec_free",
    VecLib.vecNewSigOf bucketTy "hm_vec_new", VecLib.vecLenSigOf bucketTy "hm_vec_len",
    VecLib.vecPushSigOf bucketTy "hm_vec_push", VecLib.vecPopSigOf bucketTy "hm_vec_pop",
    VecLib.vecIndexSigOf bucketTy "hm_vec_index", VecLib.vecIndexMutSigOf bucketTy "hm_vec_index_mut",
    VecLib.vecFreeSigOf bucketTy "hm_vec_free" ]

def aoc2018Day09Decls : LLBC.Prog :=
  [hmNewDecl, bktFindKeyDecl, hmEntryOrDefaultDecl,
   bktFoldMaxDecl, hmFoldMaxDecl, hmFreeDecl, hmMaxAndFreeDecl,
   stepCwDecl, stepCcwDecl, stepCcw7Decl, playRoundDecl, playDecl, mainDecl]

def example_aoc2018_day09 : IO Unit := do
  IO.println "=== aoc_2018_day09 ==="
  let externStr := "\n".intercalate (aoc2018Day09ExternSigs.map externSigToStr)
  IO.println s!"LLBC:\n{externStr}\n\n{aoc2018Day09Decls.toStr}\n"
  IO.println s!"Worked examples: play(9, 25) = {marbleGameMaxScore 9 25}, play(10, 25) = {marbleGameMaxScore 10 25}"

end LeanDev.LLBC.Aoc2018Day09
