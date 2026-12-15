import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Lib.VecDequeSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2024Day18Spec

/-!
# Advent of Code 2024 Day 18 (`bfs` & `first_blocking`) in Safe Borrow-Checked `LLBC`

End-to-end verified `LLBC` implementation of AoC 2024 Day 18 ("RAM Run",
`adventofcode-rust/2024/day18/src/main.rs`) combining three heap-allocated containers under
`VecDequeLib.vecAndDequeAdtEnv`:
1. **Three Container Instantiations**:
   - `Vec<Bool>` (`vecBoolTy`, extern prefix `"grid_vec_*"`) for the mutable `side × side` visited/obstacle grid.
   - `Vec<Int × Int>` (`vecCoordTy`, extern prefix `"byte_vec_*"`) for the falling byte coordinate list.
   - `VecDeque<Int × (Int × Int)>` (`dequeNodeTy`, extern prefix `"node_deque_*"`) for the FIFO BFS frontier queue.
2. **Modular Safe Borrow-Checked `LLBC` Functions**:
   `alloc_false_grid`, `fill_false_grid`, `dir_delta`, `bfs`, `bfs_71`,
   `first_blocking`, `first_blocking_71`, `push_coord`, and `main`.
3. **Universal `wpPure` Shortest-Path & Binary-Search Cutoff Proofs**:
   `wp_bfs`, `wp_bfs_71`, `wp_first_blocking`, `wp_first_blocking_71`, and `wp_main`.
4. **Closed End-to-End `PL.Iris` `.NotStuck` Adequacy (`main_aoc2024_day18_adequate`)**:
   Verifies the official 25-byte `7×7` AoC worked example (`bfs` at `12` bytes `→ 22`,
   `first_blocking` `→ 21` / `(6, 1)`) with clean heap deallocation and zero extra axioms.
-/

namespace LeanDev.LLBC.Aoc2024Day18

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Three Container Instantiations Under `VecDequeLib.vecAndDequeAdtEnv` -/

section ContainerSetup

/-- `LLBC` type for `Vec<Bool>` (`grid: Vec<bool>`). -/
abbrev vecBoolTy : LLBC.Ty := .adt (VecLib.vecSpec .bool)

/-- `LLBC` type for 2D grid coordinates `Coord = Int × Int`. -/
abbrev coordTy : LLBC.Ty := .pair .int .int

/-- `LLBC` type for `Vec<Coord>` (`bytes: Vec<(i32, i32)>`). -/
abbrev vecCoordTy : LLBC.Ty := .adt (VecLib.vecSpec coordTy)

/-- `LLBC` type for BFS frontier entries `BfsNode = Int × (Int × Int)` (`(x, (y, steps))`). -/
abbrev nodeTy : LLBC.Ty := .pair .int (.pair .int .int)

/-- `LLBC` type for `VecDeque<BfsNode>` (`queue: VecDeque<(i32, i32, usize)>`). -/
abbrev dequeNodeTy : LLBC.Ty := .adt (VecDequeLib.vecDequeSpec nodeTy)

/-- `Option<Int>` encoded as `Unit + Int` (`Left () = None`, `Right steps = Some(steps)`). -/
abbrev optIntTy : LLBC.Ty := .sum .unit .int

/-- `Option<BfsNode>` encoded as `Unit + BfsNode` (`Left () = None`, `Right node = Some(node)`). -/
abbrev optNodeTy : LLBC.Ty := .sum .unit nodeTy

theorem eraseTy_vecBoolTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecBoolTy) = List Bool := rfl

theorem eraseTy_vecCoordTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecCoordTy) = List Coord := rfl

theorem eraseTy_dequeNodeTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy dequeNodeTy) = List BfsNode := rfl

theorem validVecElem_bool : VecLib.ValidVecElem .bool = Bool.true := rfl
theorem validVecElem_coordTy : VecLib.ValidVecElem coordTy = Bool.true := rfl
theorem validVecElem_nodeTy : VecLib.ValidVecElem nodeTy = Bool.true := rfl

@[simp] theorem elemToModel_coordTy (c : Coord) : VecLib.elemToModel coordTy c = c := rfl
@[simp] theorem modelToElem_coordTy (c : Coord) : VecLib.modelToElem coordTy c = c := rfl
@[simp] theorem elemToModel_nodeTy (n : BfsNode) : VecLib.elemToModel nodeTy n = n := rfl
@[simp] theorem modelToElem_nodeTy (n : BfsNode) : VecLib.modelToElem nodeTy n = n := rfl

/-- All linked low-level `PL` externs for `Vec<Bool>`, `Vec<Coord>`, and `VecDeque<BfsNode>`. -/
def externFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf .bool
    "grid_vec_new" "grid_vec_len" "grid_vec_push" "grid_vec_pop"
    "grid_vec_index" "grid_vec_index_mut" "grid_vec_free" ++
  VecLib.vecExternFunsOf coordTy
    "byte_vec_new" "byte_vec_len" "byte_vec_push" "byte_vec_pop"
    "byte_vec_index" "byte_vec_index_mut" "byte_vec_free" ++
  [ VecDequeLib.dequeNewExternOf nodeTy "node_deque_new",
    VecDequeLib.dequePushBackExternOf nodeTy "node_deque_push_back",
    VecDequeLib.dequePopFrontExternOf nodeTy "node_deque_pop_front",
    VecDequeLib.dequeFreeExternOf nodeTy "node_deque_free" ]

/-! ### `Vec<Bool>` (`grid_vec_*`) Concrete `ITree` Models & `@[simp]` Unfolding Lemmas -/

def gridVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Bool) :=
  fun _ => .ret []

def gridVecLenFn : List Bool → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def gridVecPushFn :
    List Bool × Bool →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Bool))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def gridVecIndexFn : List Bool × Int → ITree (BaseE ⊕ₑ EmptyE) Bool :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def gridVecIndexMutFn :
    List Bool × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Bool × (Bool → ITree (BaseE ⊕ₑ EmptyE) (List Bool))) ⊕
         (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Bool))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (x, fun x' => .ret (p.1.set i x'))))

def gridVecFreeFn : List Bool → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem gridVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind gridVecNewFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem gridVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind gridVecLenFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem gridVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind gridVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem gridVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind gridVecFreeFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp]
theorem vecNewFnOf_bool (u : Unit) :
    VecLib.vecNewFnOf .bool "grid_vec_new" u = .ret ([] : List Bool) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]
  exact cast_eq _ _

theorem vecNewFnOf_bool_eq :
    VecLib.vecNewFnOf .bool "grid_vec_new" = gridVecNewFn := by
  funext u; exact vecNewFnOf_bool u

@[simp]
theorem vecLenFnOf_bool (xs : List Bool) :
    VecLib.vecLenFnOf .bool "grid_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  rw [dite_eq_left validVecElem_bool]
  exact cast_eq _ _

theorem vecLenFnOf_bool_eq :
    VecLib.vecLenFnOf .bool "grid_vec_len" = gridVecLenFn := by
  funext xs; exact vecLenFnOf_bool xs

@[simp]
theorem vecPushFnOf_bool (xs : List Bool) (x : Bool) :
    VecLib.vecPushFnOf .bool "grid_vec_push" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  rw [dite_eq_left validVecElem_bool]
  exact cast_eq _ _

theorem vecPushFnOf_bool_eq :
    VecLib.vecPushFnOf .bool "grid_vec_push" = gridVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_bool xs x

@[simp]
theorem vecIndexFnOf_bool (xs : List Bool) (idx : Int) :
    VecLib.vecIndexFnOf .bool "grid_vec_index" (xs, idx) =
      if idx < 0 then ITree.unwind
      else Option.casesOn xs[idx.toNat]? ITree.unwind (fun x => .ret x) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  rw [dite_eq_left validVecElem_bool]
  exact cast_eq _ _

theorem vecIndexFnOf_bool_eq :
    VecLib.vecIndexFnOf .bool "grid_vec_index" = gridVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_bool xs idx

@[simp]
theorem vecIndexMutFnOf_bool (xs : List Bool) (idx : Int) :
    VecLib.vecIndexMutFnOf .bool "grid_vec_index_mut" (xs, idx) =
      if idx < 0 then .ret (.inr (fun _ => .ret xs))
      else
        Option.casesOn xs[idx.toNat]?
          (.ret (.inr (fun _ => .ret xs)))
          (fun x => .ret (.inl (x, fun x' => .ret (xs.set idx.toNat x')))) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore]
  rw [dite_eq_left validVecElem_bool]
  exact cast_eq _ _

theorem vecIndexMutFnOf_bool_eq :
    VecLib.vecIndexMutFnOf .bool "grid_vec_index_mut" = gridVecIndexMutFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_bool xs idx

@[simp]
theorem vecFreeFnOf_bool (xs : List Bool) :
    VecLib.vecFreeFnOf .bool "grid_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]
  exact cast_eq _ _

theorem vecFreeFnOf_bool_eq :
    VecLib.vecFreeFnOf .bool "grid_vec_free" = gridVecFreeFn := by
  funext xs; exact vecFreeFnOf_bool xs

theorem gridVecIndexMutFn_ok {xs : List Bool} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    gridVecIndexMutFn (xs, idx) =
      .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [gridVecIndexMutFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

/-! ### `Vec<Coord>` (`byte_vec_*`) Concrete `ITree` Models & `@[simp]` Unfolding Lemmas -/

def byteVecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Coord) :=
  fun _ => .ret []

def byteVecLenFn : List Coord → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def byteVecPushFn :
    List Coord × Coord →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Coord))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def byteVecIndexFn : List Coord × Int → ITree (BaseE ⊕ₑ EmptyE) Coord :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def byteVecFreeFn : List Coord → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem byteVecNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind byteVecNewFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem byteVecLenFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind byteVecLenFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem byteVecPushFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind byteVecPushFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem byteVecFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind byteVecFreeFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp]
theorem vecNewFnOf_coordTy (u : Unit) :
    VecLib.vecNewFnOf coordTy "byte_vec_new" u = .ret ([] : List Coord) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]
  exact cast_eq _ _

theorem vecNewFnOf_coordTy_eq :
    VecLib.vecNewFnOf coordTy "byte_vec_new" = byteVecNewFn := by
  funext u; exact vecNewFnOf_coordTy u

@[simp]
theorem vecLenFnOf_coordTy (xs : List Coord) :
    VecLib.vecLenFnOf coordTy "byte_vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  rw [dite_eq_left validVecElem_coordTy]
  exact cast_eq _ _

theorem vecLenFnOf_coordTy_eq :
    VecLib.vecLenFnOf coordTy "byte_vec_len" = byteVecLenFn := by
  funext xs; exact vecLenFnOf_coordTy xs

@[simp]
theorem vecPushFnOf_coordTy (xs : List Coord) (x : Coord) :
    VecLib.vecPushFnOf coordTy "byte_vec_push" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  rw [dite_eq_left validVecElem_coordTy]
  exact cast_eq _ _

theorem vecPushFnOf_coordTy_eq :
    VecLib.vecPushFnOf coordTy "byte_vec_push" = byteVecPushFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_coordTy xs x

@[simp]
theorem vecIndexFnOf_coordTy (xs : List Coord) (idx : Int) :
    VecLib.vecIndexFnOf coordTy "byte_vec_index" (xs, idx) =
      if idx < 0 then ITree.unwind
      else Option.casesOn xs[idx.toNat]? ITree.unwind (fun x => .ret x) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  rw [dite_eq_left validVecElem_coordTy]
  exact cast_eq _ _

theorem vecIndexFnOf_coordTy_eq :
    VecLib.vecIndexFnOf coordTy "byte_vec_index" = byteVecIndexFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_coordTy xs idx

@[simp]
theorem vecFreeFnOf_coordTy (xs : List Coord) :
    VecLib.vecFreeFnOf coordTy "byte_vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]
  exact cast_eq _ _

theorem vecFreeFnOf_coordTy_eq :
    VecLib.vecFreeFnOf coordTy "byte_vec_free" = byteVecFreeFn := by
  funext xs; exact vecFreeFnOf_coordTy xs

theorem byteVecIndexFn_ok {xs : List Coord} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    byteVecIndexFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [byteVecIndexFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

/-! ### `VecDeque<BfsNode>` (`node_deque_*`) Concrete `ITree` Models & `@[simp]` Unfolding Lemmas -/

def nodeDequeNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List BfsNode) :=
  fun _ => .ret []

def nodeDequePushBackFn :
    List BfsNode × BfsNode →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List BfsNode))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def nodeDequePopFrontFn :
    List BfsNode →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Unit ⊕ BfsNode) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List BfsNode))) :=
  fun xs =>
    match xs with
    | [] => .ret (.inl (), fun _ => .ret [])
    | x :: xs' => .ret (.inr x, fun _ => .ret xs')

def nodeDequeFreeFn : List BfsNode → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem gridVecIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind gridVecIndexMutFn := by
  intro ⟨xs, idx⟩
  dsimp only [gridVecIndexMutFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem nodeDequeNewFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind nodeDequeNewFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem nodeDequePushBackFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind nodeDequePushBackFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem nodeDequePopFrontFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind nodeDequePopFrontFn := by
  intro xs
  cases xs with
  | nil => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  | cons _ _ =>
    exact LLBCSharp.noUnwindWith_ret ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
      fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

@[simp]
theorem dequeNewFnOf_nodeTy (u : Unit) :
    VecDequeLib.dequeNewFnOf nodeTy "node_deque_new" u = .ret ([] : List BfsNode) := by
  rw [VecDequeLib.dequeNewFnOf_eq]
  exact congrArg ITree.ret (cast_eq _ _)

theorem dequeNewFnOf_nodeTy_eq :
    VecDequeLib.dequeNewFnOf nodeTy "node_deque_new" = nodeDequeNewFn := by
  funext u; exact dequeNewFnOf_nodeTy u

@[simp]
theorem dequePushBackFnOf_nodeTy (xs : List BfsNode) (x : BfsNode) :
    VecDequeLib.dequePushBackFnOf nodeTy "node_deque_push_back" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecDequeLib.dequePushBackFnOf, VecDequeLib.dequePushBackCore]
  rw [dite_eq_left validVecElem_nodeTy]
  exact cast_eq _ _

theorem dequePushBackFnOf_nodeTy_eq :
    VecDequeLib.dequePushBackFnOf nodeTy "node_deque_push_back" = nodeDequePushBackFn := by
  funext ⟨xs, x⟩; exact dequePushBackFnOf_nodeTy xs x

@[simp]
theorem dequePopFrontFnOf_nodeTy (xs : List BfsNode) :
    VecDequeLib.dequePopFrontFnOf nodeTy "node_deque_pop_front" xs =
      nodeDequePopFrontFn xs := by
  cases xs with
  | nil =>
    rw [VecDequeLib.dequePopFrontFnOf_nil_eq validVecElem_nodeTy]
    exact congrArg ITree.ret (cast_eq _ _)
  | cons y ys =>
    rw [VecDequeLib.dequePopFrontFnOf_cons_eq validVecElem_nodeTy]
    exact congrArg ITree.ret (cast_eq _ _)

theorem dequePopFrontFnOf_nodeTy_eq :
    VecDequeLib.dequePopFrontFnOf nodeTy "node_deque_pop_front" = nodeDequePopFrontFn := by
  funext xs; exact dequePopFrontFnOf_nodeTy xs

@[simp]
theorem dequeFreeFnOf_nodeTy (xs : List BfsNode) :
    VecDequeLib.dequeFreeFnOf nodeTy "node_deque_free" xs = .ret () := by
  rw [VecDequeLib.dequeFreeFnOf_eq]
  exact congrArg ITree.ret (cast_eq _ _)

theorem dequeFreeFnOf_nodeTy_eq :
    VecDequeLib.dequeFreeFnOf nodeTy "node_deque_free" = nodeDequeFreeFn := by
  funext xs; exact dequeFreeFnOf_nodeTy xs

end ContainerSetup

/-! ## Section 2: Modular Safe Borrow-Checked `LLBC` Declarations & Compilation -/

section Declarations

-- 1. `alloc_false_grid(sz: Int) -> Vec<Bool>`
private def SZ_AFG : TypedVar := Var.of "sz" .int
private def GRID_AFG : TypedVar := Var.of "grid" vecBoolTy
private def GRID_TMP_AFG : TypedVar := Var.of "grid_tmp" vecBoolTy
private def M_GRID_AFG : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def IDX_AFG : TypedVar := Var.of "idx" .int
private def COND_AFG : TypedVar := Var.of "cond" .bool
private def U_AFG : TypedVar := Var.of "u_tmp" .unit
private def RET_AFG : TypedVar := Var.of "ret" vecBoolTy

/-- `fn alloc_false_grid(sz: Int) -> Vec<Bool>`:
    allocates `grid = grid_vec_new()` and pushes `false` `sz` times (`vec![false; sz]`). -/
def allocFalseGridDecl : LLBC.FunDecl := {
  name := "alloc_false_grid"
  regions := []
  params := [SZ_AFG.decl]
  locals := [GRID_AFG.decl, GRID_TMP_AFG.decl, M_GRID_AFG.decl, IDX_AFG.decl, COND_AFG.decl, U_AFG.decl]
  retVar := RET_AFG
  retTy := vecBoolTy
  body := seq [
    call GRID_AFG "grid_vec_new" [],
    IDX_AFG.assign_to (i 0),
    looping (seq [
      COND_AFG.assign_to (SZ_AFG.copied.le IDX_AFG.copied),
      ifthen COND_AFG.copied
        (break_n 0)
        (seq [
          M_GRID_AFG.assign_to (GRID_AFG.borrowed Mut),
          call U_AFG "grid_vec_push" [M_GRID_AFG.moved, b false],
          GRID_TMP_AFG.assign_to GRID_AFG.moved,
          GRID_AFG.assign_to GRID_TMP_AFG.moved,
          IDX_AFG.assign_to (IDX_AFG.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_AFG.assign_to GRID_AFG.moved,
    ret
  ]
}

-- 2. `fill_false_grid<'0>(grid: &'0 mut Vec<Bool>) -> Unit`
private def GRID_FFG : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def R_GRID_FFG : TypedVar := Var.of "r_grid" (.ref 0 vecBoolTy)
private def M_GRID_FFG : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def CELL_FFG : TypedVar := Var.of "cell" (.refMut 0 .bool)
private def N_FFG : TypedVar := Var.of "n" .int
private def IDX_FFG : TypedVar := Var.of "idx" .int
private def COND_FFG : TypedVar := Var.of "cond" .bool
private def RET_FFG : TypedVar := Var.of "ret" .unit

/-- `fn fill_false_grid<'0>(grid: &'0 mut Vec<Bool>) -> Unit`:
    in-place `grid.fill(false)` over `0..grid_vec_len(&*grid)`. -/
def fillFalseGridDecl : LLBC.FunDecl := {
  name := "fill_false_grid"
  regions := [0]
  params := [GRID_FFG.decl]
  locals := [R_GRID_FFG.decl, M_GRID_FFG.decl, CELL_FFG.decl, N_FFG.decl, IDX_FFG.decl, COND_FFG.decl]
  retVar := RET_FFG
  retTy := .unit
  body := seq [
    R_GRID_FFG.assign_to (GRID_FFG.deref.borrowed Shr),
    call N_FFG "grid_vec_len" [R_GRID_FFG.moved],
    M_GRID_FFG.assign_to (GRID_FFG.deref.borrowed Mut),
    IDX_FFG.assign_to (i 0),
    looping (seq [
      COND_FFG.assign_to (N_FFG.copied.le IDX_FFG.copied),
      ifthen COND_FFG.copied
        (break_n 0)
        (seq [
          M_GRID_FFG.assign_to (GRID_FFG.deref.borrowed Mut),
          callUnwind CELL_FFG "grid_vec_index_mut" [M_GRID_FFG.moved, IDX_FFG.copied] abort,
          CELL_FFG.deref.assign_to (b false),
          M_GRID_FFG.assign_to (GRID_FFG.deref.borrowed Mut),
          IDX_FFG.assign_to (IDX_FFG.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_FFG.assign_to u,
    ret
  ]
}

-- 3. `dir_delta(d: Int) -> Int × Int`
private def D_DD : TypedVar := Var.of "d" .int
private def COND_DD : TypedVar := Var.of "cond" .bool
private def RET_DD : TypedVar := Var.of "ret" coordTy

/-- `fn dir_delta(d: Int) -> Int × Int`:
    cardinal step vector `[(1, 0), (0, 1), (-1, 0), (0, -1)][d]` matching `bfsDirs`. -/
def dirDeltaDecl : LLBC.FunDecl := {
  name := "dir_delta"
  regions := []
  params := [D_DD.decl]
  locals := [COND_DD.decl]
  retVar := RET_DD
  retTy := coordTy
  body := seq [
    COND_DD.assign_to (D_DD.copied.eq (i 0)),
    ifthen COND_DD.copied
      (seq [RET_DD.assign_to (p (i 1) (i 0)), ret])
      (seq [
        COND_DD.assign_to (D_DD.copied.eq (i 1)),
        ifthen COND_DD.copied
          (seq [RET_DD.assign_to (p (i 0) (i 1)), ret])
          (seq [
            COND_DD.assign_to (D_DD.copied.eq (i 2)),
            ifthen COND_DD.copied
              (seq [RET_DD.assign_to (p (i (-1)) (i 0)), ret])
              (seq [RET_DD.assign_to (p (i 0) (i (-1))), ret])
          ])
      ])
  ]
}

-- 3b. `mark_obstacles<'0>(side: Int, grid: &'0 mut Vec<Bool>, max_bytes: Int, bytes: &'0 Vec<Coord>) -> Unit`
private def SIDE_MO : TypedVar := Var.of "side" .int
private def GRID_MO : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def MAXB_MO : TypedVar := Var.of "max_bytes" .int
private def BYTES_MO : TypedVar := Var.of "bytes" (.ref 0 vecCoordTy)
private def M_GRID_MO : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def R_BYTES_MO : TypedVar := Var.of "r_bytes" (.ref 0 vecCoordTy)
private def REF_C_MO : TypedVar := Var.of "ref_c" (.ref 0 coordTy)
private def COORD_MO : TypedVar := Var.of "c" coordTy
private def CELL_MO : TypedVar := Var.of "cell" (.refMut 0 .bool)
private def I_MO : TypedVar := Var.of "i" .int
private def SI_MO : TypedVar := Var.of "si" .int
private def COND_MO : TypedVar := Var.of "cond" .bool
private def RET_MO : TypedVar := Var.of "ret" .unit

/-- `fn mark_obstacles<'0>(side: Int, grid: &'0 mut Vec<Bool>, max_bytes: Int, bytes: &'0 Vec<Coord>) -> Unit`:
    marks origin `grid[0] = true` and `grid[bytes[i].1 * side + bytes[i].0] = true` for `i ∈ 0..max_bytes`. -/
def markObstaclesDecl : LLBC.FunDecl := {
  name := "mark_obstacles"
  regions := [0]
  params := [SIDE_MO.decl, GRID_MO.decl, MAXB_MO.decl, BYTES_MO.decl]
  locals := [M_GRID_MO.decl, R_BYTES_MO.decl, REF_C_MO.decl, COORD_MO.decl,
             CELL_MO.decl, I_MO.decl, SI_MO.decl, COND_MO.decl]
  retVar := RET_MO
  retTy := .unit
  body := seq [
    M_GRID_MO.assign_to (GRID_MO.deref.borrowed Mut),
    callUnwind CELL_MO "grid_vec_index_mut" [M_GRID_MO.moved, i 0] abort,
    CELL_MO.deref.assign_to (b true),
    M_GRID_MO.assign_to (GRID_MO.deref.borrowed Mut),
    I_MO.assign_to (i 0),
    looping (seq [
      COND_MO.assign_to (MAXB_MO.copied.le I_MO.copied),
      ifthen COND_MO.copied
        (break_n 0)
        (seq [
          R_BYTES_MO.assign_to (BYTES_MO.deref.borrowed Shr),
          callUnwind REF_C_MO "byte_vec_index" [R_BYTES_MO.moved, I_MO.copied] abort,
          COORD_MO.assign_to REF_C_MO.deref.copied,
          SI_MO.assign_to ((COORD_MO.field Snd).copied.mul SIDE_MO.copied),
          SI_MO.assign_to (SI_MO.copied.add (COORD_MO.field Fst).copied),
          M_GRID_MO.assign_to (GRID_MO.deref.borrowed Mut),
          callUnwind CELL_MO "grid_vec_index_mut" [M_GRID_MO.moved, SI_MO.copied] abort,
          CELL_MO.deref.assign_to (b true),
          M_GRID_MO.assign_to (GRID_MO.deref.borrowed Mut),
          I_MO.assign_to (I_MO.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_MO.assign_to u,
    ret
  ]
}

-- 3c. `explore_one_dir<'0, '1>(side: Int, cur: BfsNode, d: Int, grid: &'0 mut Vec<Bool>, queue: &'1 mut VecDeque<BfsNode>) -> Unit`
private def SIDE_EOD : TypedVar := Var.of "side" .int
private def CUR_EOD : TypedVar := Var.of "cur" nodeTy
private def D_EOD : TypedVar := Var.of "d" .int
private def GRID_EOD : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def QUEUE_EOD : TypedVar := Var.of "queue" (.refMut 1 dequeNodeTy)
private def M_GRID_EOD : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def M_QUEUE_EOD : TypedVar := Var.of "m_queue" (.refMut 1 dequeNodeTy)
private def CELL_EOD : TypedVar := Var.of "cell" (.refMut 0 .bool)
private def NB_EOD : TypedVar := Var.of "nb" coordTy
private def NX_EOD : TypedVar := Var.of "nx" .int
private def NY_EOD : TypedVar := Var.of "ny" .int
private def SI_EOD : TypedVar := Var.of "si" .int
private def NEXT_NODE_EOD : TypedVar := Var.of "next_node" nodeTy
private def COND_EOD : TypedVar := Var.of "cond" .bool
private def RET_EOD : TypedVar := Var.of "ret" .unit

/-- Single-direction BFS step matching Rust lines 22-32:
    `let (dx, dy) = dir_delta(d); let nx = x + dx; let ny = y + dy;
     if 0 <= nx && 0 <= ny && nx < side && ny < side {
       let si = ny * side + nx; let cell = &mut grid[si];
       if !*cell { *cell = true; queue.push_back((nx, (ny, steps + 1))); } }`. -/
def exploreOneDirDecl : LLBC.FunDecl := {
  name := "explore_one_dir"
  regions := [0, 1]
  params := [SIDE_EOD.decl, CUR_EOD.decl, D_EOD.decl, GRID_EOD.decl, QUEUE_EOD.decl]
  locals := [M_GRID_EOD.decl, M_QUEUE_EOD.decl, CELL_EOD.decl, NB_EOD.decl,
             NX_EOD.decl, NY_EOD.decl, SI_EOD.decl, NEXT_NODE_EOD.decl, COND_EOD.decl]
  retVar := RET_EOD
  retTy := .unit
  body := seq [
    call NB_EOD "dir_delta" [D_EOD.copied],
    NX_EOD.assign_to ((CUR_EOD.field Fst).copied.add (NB_EOD.field Fst).copied),
    NY_EOD.assign_to (((CUR_EOD.field Snd).field Fst).copied.add (NB_EOD.field Snd).copied),
    COND_EOD.assign_to ((i 0).le NX_EOD.copied),
    ifthen COND_EOD.copied
      (seq [
        COND_EOD.assign_to ((i 0).le NY_EOD.copied),
        ifthen COND_EOD.copied
          (seq [
            COND_EOD.assign_to (SIDE_EOD.copied.le NX_EOD.copied),
            ifthen COND_EOD.copied
              (COND_EOD.assign_to (b false))
              (seq [
                COND_EOD.assign_to (SIDE_EOD.copied.le NY_EOD.copied),
                ifthen COND_EOD.copied
                  (COND_EOD.assign_to (b false))
                  (COND_EOD.assign_to (b true))
              ])
          ])
          (COND_EOD.assign_to (b false))
      ])
      (COND_EOD.assign_to (b false)),
    ifthen COND_EOD.copied
      (seq [
        SI_EOD.assign_to (NY_EOD.copied.mul SIDE_EOD.copied),
        SI_EOD.assign_to (SI_EOD.copied.add NX_EOD.copied),
        M_GRID_EOD.assign_to (GRID_EOD.deref.borrowed Mut),
        callUnwind CELL_EOD "grid_vec_index_mut" [M_GRID_EOD.moved, SI_EOD.copied] abort,
        COND_EOD.assign_to (not CELL_EOD.deref.copied),
        ifthen COND_EOD.copied
          (seq [
            CELL_EOD.deref.assign_to (b true),
            SI_EOD.assign_to (((CUR_EOD.field Snd).field Snd).copied.add (i 1)),
            NEXT_NODE_EOD.assign_to (p NX_EOD.copied (p NY_EOD.copied SI_EOD.copied)),
            M_QUEUE_EOD.assign_to (QUEUE_EOD.deref.borrowed Mut),
            call RET_EOD "node_deque_push_back" [M_QUEUE_EOD.moved, NEXT_NODE_EOD.moved],
            ret
          ])
          (seq [RET_EOD.assign_to u, ret])
      ])
      (seq [RET_EOD.assign_to u, ret])
  ]
}

-- 3c. `explore_neighbors<'0, '1>(side: Int, cur: BfsNode, grid: &'0 mut Vec<Bool>, queue: &'1 mut VecDeque<BfsNode>) -> Unit`
private def SIDE_EN : TypedVar := Var.of "side" .int
private def CUR_EN : TypedVar := Var.of "cur" nodeTy
private def GRID_EN : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def QUEUE_EN : TypedVar := Var.of "queue" (.refMut 1 dequeNodeTy)
private def M_GRID_EN : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def M_QUEUE_EN : TypedVar := Var.of "m_queue" (.refMut 1 dequeNodeTy)
private def U_EN : TypedVar := Var.of "u_tmp" .unit
private def RET_EN : TypedVar := Var.of "ret" .unit

private def exploreDirEnStmt (d : Int) : LLBC.Stmt :=
  seq [
    M_GRID_EN.assign_to (GRID_EN.deref.borrowed Mut),
    M_QUEUE_EN.assign_to (QUEUE_EN.deref.borrowed Mut),
    call U_EN "explore_one_dir" [SIDE_EN.copied, CUR_EN.copied, i d, M_GRID_EN.moved, M_QUEUE_EN.moved]
  ]

/-- Explore all 4 cardinal directions `0, 1, 2, 3` around `cur`. -/
def exploreNeighborsDecl : LLBC.FunDecl := {
  name := "explore_neighbors"
  regions := [0, 1]
  params := [SIDE_EN.decl, CUR_EN.decl, GRID_EN.decl, QUEUE_EN.decl]
  locals := [M_GRID_EN.decl, M_QUEUE_EN.decl, U_EN.decl]
  retVar := RET_EN
  retTy := .unit
  body := seq [
    exploreDirEnStmt 0,
    exploreDirEnStmt 1,
    exploreDirEnStmt 2,
    exploreDirEnStmt 3,
    RET_EN.assign_to u,
    ret
  ]
}

-- 3d. `bfs_loop<'0>(side: Int, grid: &'0 mut Vec<Bool>, queue: VecDeque<BfsNode>) -> (Unit + Int) × VecDeque<BfsNode>`
private def SIDE_BL : TypedVar := Var.of "side" .int
private def GRID_BL : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def QUEUE_BL : TypedVar := Var.of "queue" dequeNodeTy
private def QUEUE_TMP_BL : TypedVar := Var.of "queue_tmp" dequeNodeTy
private def M_GRID_BL : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def M_QUEUE_BL : TypedVar := Var.of "m_queue" (.refMut 1 dequeNodeTy)
private def POP_BL : TypedVar := Var.of "pop_res" optNodeTy
private def Z_TARGET_BL : TypedVar := Var.of "z_target" .int
private def COND_BL : TypedVar := Var.of "cond" .bool
private def DONE_BL : TypedVar := Var.of "done" .bool
private def ANS_BL : TypedVar := Var.of "ans" optIntTy
private def U_BL : TypedVar := Var.of "u_tmp" .unit
private def RET_BL : TypedVar := Var.of "ret" (.pair optIntTy dequeNodeTy)

private def exploreNeighborsLoopStmt : LLBC.Stmt :=
  seq [
    M_GRID_BL.assign_to (GRID_BL.deref.borrowed Mut),
    M_QUEUE_BL.assign_to (QUEUE_BL.borrowed Mut),
    call U_BL "explore_neighbors"
      [SIDE_BL.copied, (POP_BL.field Right).copied, M_GRID_BL.moved, M_QUEUE_BL.moved],
    M_GRID_BL.assign_to (GRID_BL.deref.borrowed Mut),
    QUEUE_TMP_BL.assign_to QUEUE_BL.moved,
    QUEUE_BL.assign_to QUEUE_TMP_BL.moved,
    continue_n 0
  ]

/-- Outer FIFO BFS frontier loop `while let Some((x, (y, steps))) = queue.pop_front()`
    matching Rust lines 17-36, returning `(ans, queue)` so `bfs` frees `queue`. -/
def bfsLoopDecl : LLBC.FunDecl := {
  name := "bfs_loop"
  regions := [0]
  params := [SIDE_BL.decl, GRID_BL.decl, QUEUE_BL.decl]
  locals := [QUEUE_TMP_BL.decl, M_GRID_BL.decl, M_QUEUE_BL.decl, POP_BL.decl,
             Z_TARGET_BL.decl, COND_BL.decl, DONE_BL.decl, ANS_BL.decl, U_BL.decl]
  retVar := RET_BL
  retTy := .pair optIntTy dequeNodeTy
  body := seq [
    M_GRID_BL.assign_to (GRID_BL.deref.borrowed Mut),
    DONE_BL.assign_to (b false),
    ANS_BL.assign_to (l u .int),
    looping (seq [
      ifthen DONE_BL.copied
        (seq [
          RET_BL.assign_to (p ANS_BL.moved QUEUE_BL.moved),
          break_n 0
        ])
        (seq [
          M_QUEUE_BL.assign_to (QUEUE_BL.borrowed Mut),
          call POP_BL "node_deque_pop_front" [M_QUEUE_BL.moved],
          QUEUE_TMP_BL.assign_to QUEUE_BL.moved,
          QUEUE_BL.assign_to QUEUE_TMP_BL.moved,
          matchon POP_BL
            (seq [
              ANS_BL.assign_to (l u .int),
              DONE_BL.assign_to (b true),
              continue_n 0
            ])
            (seq [
              Z_TARGET_BL.assign_to (SIDE_BL.copied.sub (i 1)),
              COND_BL.assign_to (((POP_BL.field Right).field Fst).copied.eq Z_TARGET_BL.copied),
              ifthen COND_BL.copied
                (seq [
                  COND_BL.assign_to ((((POP_BL.field Right).field Snd).field Fst).copied.eq Z_TARGET_BL.copied),
                  ifthen COND_BL.copied
                    (seq [
                      ANS_BL.assign_to (r (((POP_BL.field Right).field Snd).field Snd).copied .unit),
                      DONE_BL.assign_to (b true),
                      continue_n 0
                    ])
                    exploreNeighborsLoopStmt
                ])
                exploreNeighborsLoopStmt
            ])
        ])
    ]),
    ret
  ]
}

-- 4. `bfs<'0>(side: Int, grid: &'0 mut Vec<Bool>, max_bytes: Int, bytes: &'0 Vec<Coord>) -> Unit + Int`
private def SIDE_BFS : TypedVar := Var.of "side" .int
private def GRID_BFS : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def MAXB_BFS : TypedVar := Var.of "max_bytes" .int
private def BYTES_BFS : TypedVar := Var.of "bytes" (.ref 0 vecCoordTy)
private def M_GRID_BFS : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def R_BYTES_BFS : TypedVar := Var.of "r_bytes" (.ref 0 vecCoordTy)
private def QUEUE_BFS : TypedVar := Var.of "queue" dequeNodeTy
private def M_QUEUE_BFS : TypedVar := Var.of "m_queue" (.refMut 1 dequeNodeTy)
private def NODE_BFS : TypedVar := Var.of "node" nodeTy
private def LOOP_OUT_BFS : TypedVar := Var.of "loop_out" (.pair optIntTy dequeNodeTy)
private def U_BFS : TypedVar := Var.of "u_tmp" .unit
private def RET_BFS : TypedVar := Var.of "ret" optIntTy

/-- Imperative translation of `fn bfs(grid: &mut [bool], max_bytes: usize, bytes: &[(i32, i32)]) -> Option<usize>`
    from `adventofcode-rust/2024/day18/src/main.rs:4-37`, parameterized by `side: Int`. -/
def bfsDecl : LLBC.FunDecl := {
  name := "bfs"
  regions := [0]
  params := [SIDE_BFS.decl, GRID_BFS.decl, MAXB_BFS.decl, BYTES_BFS.decl]
  locals := [M_GRID_BFS.decl, R_BYTES_BFS.decl,
             QUEUE_BFS.decl, M_QUEUE_BFS.decl, NODE_BFS.decl, LOOP_OUT_BFS.decl, U_BFS.decl]
  retVar := RET_BFS
  retTy := optIntTy
  body := seq [
    M_GRID_BFS.assign_to (GRID_BFS.deref.borrowed Mut),
    call U_BFS "fill_false_grid" [M_GRID_BFS.moved],
    M_GRID_BFS.assign_to (GRID_BFS.deref.borrowed Mut),
    R_BYTES_BFS.assign_to (BYTES_BFS.deref.borrowed Shr),
    call U_BFS "mark_obstacles" [SIDE_BFS.copied, M_GRID_BFS.moved, MAXB_BFS.copied, R_BYTES_BFS.moved],
    call QUEUE_BFS "node_deque_new" [],
    M_QUEUE_BFS.assign_to (QUEUE_BFS.borrowed Mut),
    NODE_BFS.assign_to (p (i 0) (p (i 0) (i 0))),
    call U_BFS "node_deque_push_back" [M_QUEUE_BFS.moved, NODE_BFS.moved],
    M_GRID_BFS.assign_to (GRID_BFS.deref.borrowed Mut),
    call LOOP_OUT_BFS "bfs_loop" [SIDE_BFS.copied, M_GRID_BFS.moved, QUEUE_BFS.moved],
    RET_BFS.assign_to (LOOP_OUT_BFS.field Fst).moved,
    QUEUE_BFS.assign_to (LOOP_OUT_BFS.field Snd).moved,
    call U_BFS "node_deque_free" [QUEUE_BFS.moved],
    ret
  ]
}

-- 5. `bfs_71<'0>(grid: &'0 mut Vec<Bool>, max_bytes: Int, bytes: &'0 Vec<Coord>) -> Unit + Int`
private def GRID_B71 : TypedVar := Var.of "grid" (.refMut 0 vecBoolTy)
private def MAXB_B71 : TypedVar := Var.of "max_bytes" .int
private def BYTES_B71 : TypedVar := Var.of "bytes" (.ref 0 vecCoordTy)
private def M_GRID_B71 : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def R_BYTES_B71 : TypedVar := Var.of "r_bytes" (.ref 0 vecCoordTy)
private def RET_B71 : TypedVar := Var.of "ret" optIntTy

/-- Full `71×71` AoC specialization of `bfs`. -/
def bfs71Decl : LLBC.FunDecl := {
  name := "bfs_71"
  regions := [0]
  params := [GRID_B71.decl, MAXB_B71.decl, BYTES_B71.decl]
  locals := [M_GRID_B71.decl, R_BYTES_B71.decl]
  retVar := RET_B71
  retTy := optIntTy
  body := seq [
    M_GRID_B71.assign_to (GRID_B71.deref.borrowed Mut),
    R_BYTES_B71.assign_to (BYTES_B71.deref.borrowed Shr),
    call RET_B71 "bfs" [i 71, M_GRID_B71.moved, MAXB_B71.copied, R_BYTES_B71.moved],
    ret
  ]
}

-- 6. `first_blocking<'0>(side: Int, bytes: &'0 Vec<Coord>, min_init: Int) -> Int`
private def SIDE_FB : TypedVar := Var.of "side" .int
private def BYTES_FB : TypedVar := Var.of "bytes" (.ref 0 vecCoordTy)
private def MIN_INIT_FB : TypedVar := Var.of "min_init" .int
private def SZ_FB : TypedVar := Var.of "sz" .int
private def GRID_FB : TypedVar := Var.of "grid" vecBoolTy
private def GRID_TMP_FB : TypedVar := Var.of "grid_tmp" vecBoolTy
private def M_GRID_FB : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def R_BYTES_FB : TypedVar := Var.of "r_bytes" (.ref 0 vecCoordTy)
private def LO_FB : TypedVar := Var.of "lo" .int
private def HI_FB : TypedVar := Var.of "hi" .int
private def SUM_FB : TypedVar := Var.of "sum" .int
private def MID_FB : TypedVar := Var.of "mid" .int
private def RES_FB : TypedVar := Var.of "bfs_res" optIntTy
private def COND_FB : TypedVar := Var.of "cond" .bool
private def U_FB : TypedVar := Var.of "u_tmp" .unit
private def RET_FB : TypedVar := Var.of "ret" .int

/-- Imperative translation of `fn first_blocking(bytes: &[(i32, i32)], min_init: usize) -> usize`
    from `adventofcode-rust/2024/day18/src/main.rs:39-52`, parameterized by `side: Int`. -/
def firstBlockingDecl : LLBC.FunDecl := {
  name := "first_blocking"
  regions := [0]
  params := [SIDE_FB.decl, BYTES_FB.decl, MIN_INIT_FB.decl]
  locals := [SZ_FB.decl, GRID_FB.decl, GRID_TMP_FB.decl, M_GRID_FB.decl, R_BYTES_FB.decl,
             LO_FB.decl, HI_FB.decl, SUM_FB.decl, MID_FB.decl, RES_FB.decl, COND_FB.decl, U_FB.decl]
  retVar := RET_FB
  retTy := .int
  body := seq [
    SZ_FB.assign_to (SIDE_FB.copied.mul SIDE_FB.copied),
    call GRID_FB "alloc_false_grid" [SZ_FB.copied],
    LO_FB.assign_to MIN_INIT_FB.copied,
    R_BYTES_FB.assign_to (BYTES_FB.deref.borrowed Shr),
    call HI_FB "byte_vec_len" [R_BYTES_FB.moved],
    looping (seq [
      COND_FB.assign_to (LO_FB.copied.eq HI_FB.copied),
      ifthen COND_FB.copied
        (break_n 0)
        (seq [
          SUM_FB.assign_to (LO_FB.copied.add HI_FB.copied),
          callUnwind MID_FB "div2" [SUM_FB.moved] abort,
          M_GRID_FB.assign_to (GRID_FB.borrowed Mut),
          R_BYTES_FB.assign_to (BYTES_FB.deref.borrowed Shr),
          call RES_FB "bfs" [SIDE_FB.copied, M_GRID_FB.moved, MID_FB.copied, R_BYTES_FB.moved],
          GRID_TMP_FB.assign_to GRID_FB.moved,
          GRID_FB.assign_to GRID_TMP_FB.moved,
          matchon RES_FB
            (HI_FB.assign_to MID_FB.copied)
            (LO_FB.assign_to (MID_FB.copied.add (i 1))),
          continue_n 0
        ])
    ]),
    call U_FB "grid_vec_free" [GRID_FB.moved],
    RET_FB.assign_to HI_FB.copied,
    ret
  ]
}

-- 7. `first_blocking_71<'0>(bytes: &'0 Vec<Coord>, min_init: Int) -> Int`
private def BYTES_FB71 : TypedVar := Var.of "bytes" (.ref 0 vecCoordTy)
private def MIN_INIT_FB71 : TypedVar := Var.of "min_init" .int
private def R_BYTES_FB71 : TypedVar := Var.of "r_bytes" (.ref 0 vecCoordTy)
private def RET_FB71 : TypedVar := Var.of "ret" .int

/-- Full `71×71` AoC specialization of `first_blocking`. -/
def firstBlocking71Decl : LLBC.FunDecl := {
  name := "first_blocking_71"
  regions := [0]
  params := [BYTES_FB71.decl, MIN_INIT_FB71.decl]
  locals := [R_BYTES_FB71.decl]
  retVar := RET_FB71
  retTy := .int
  body := seq [
    R_BYTES_FB71.assign_to (BYTES_FB71.deref.borrowed Shr),
    call RET_FB71 "first_blocking" [i 71, R_BYTES_FB71.moved, MIN_INIT_FB71.copied],
    ret
  ]
}

-- 8. `fill_example_bytes<'0>(bytes: &'0 mut Vec<Coord>) -> Unit` and `main() -> Unit`
private def BYTES_FEB : TypedVar := Var.of "bytes" (.refMut 0 vecCoordTy)
private def M_BYTES_FEB : TypedVar := Var.of "m_bytes" (.refMut 0 vecCoordTy)
private def U_FEB : TypedVar := Var.of "u_tmp" .unit
private def RET_FEB : TypedVar := Var.of "ret" .unit

private def coordLit (c : Coord) : LLBC.Operand := p (i c.1) (i c.2)

private def pushCoordFebStmt (c : Coord) : LLBC.Stmt :=
  seq [
    M_BYTES_FEB.assign_to (BYTES_FEB.deref.borrowed Mut),
    call U_FEB "byte_vec_push" [M_BYTES_FEB.moved, coordLit c]
  ]

/-- Populate `bytes` with the 25 falling-byte coordinates of `exampleBytes2024Day18`. -/
def fillExampleBytesDecl : LLBC.FunDecl := {
  name := "fill_example_bytes"
  regions := [0]
  params := [BYTES_FEB.decl]
  locals := [M_BYTES_FEB.decl, U_FEB.decl]
  retVar := RET_FEB
  retTy := .unit
  body := seq ((exampleBytes2024Day18.map pushCoordFebStmt) ++ [
    RET_FEB.assign_to u,
    ret
  ])
}

private def BYTES_M : TypedVar := Var.of "bytes" vecCoordTy
private def BYTES_TMP_M : TypedVar := Var.of "bytes_tmp" vecCoordTy
private def M_BYTES_M : TypedVar := Var.of "m_bytes" (.refMut 0 vecCoordTy)
private def R_BYTES_M : TypedVar := Var.of "r_bytes" (.ref 0 vecCoordTy)
private def GRID_M : TypedVar := Var.of "grid" vecBoolTy
private def M_GRID_M : TypedVar := Var.of "m_grid" (.refMut 0 vecBoolTy)
private def P1_M : TypedVar := Var.of "p1" optIntTy
private def P2_M : TypedVar := Var.of "p2" .int
private def IDX_M : TypedVar := Var.of "idx" .int
private def REF_C_M : TypedVar := Var.of "ref_c" (.ref 0 coordTy)
private def ANS_C_M : TypedVar := Var.of "ans_c" coordTy
private def COND_M : TypedVar := Var.of "cond" .bool
private def U_M : TypedVar := Var.of "u_tmp" .unit
private def RET_M : TypedVar := Var.of "ret" .unit

/-- Worked-example entry point constructing `exampleBytes2024Day18` (25 falling bytes on `7×7`)
    on the `PL` heap, asserting `bfs(7, &mut grid, 12, &bytes) == Right 22`,
    asserting `first_blocking(7, &bytes, 12) == 21` and `bytes[21 - 1] == (6, 1)`,
    and freeing `grid` and `bytes`. -/
def mainDecl : LLBC.FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [BYTES_M.decl, BYTES_TMP_M.decl, M_BYTES_M.decl, R_BYTES_M.decl, GRID_M.decl,
             M_GRID_M.decl, P1_M.decl, P2_M.decl, IDX_M.decl, REF_C_M.decl, ANS_C_M.decl,
             COND_M.decl, U_M.decl]
  retVar := RET_M
  retTy := .unit
  body := seq [
    call BYTES_M "byte_vec_new" [],
    M_BYTES_M.assign_to (BYTES_M.borrowed Mut),
    call U_M "fill_example_bytes" [M_BYTES_M.moved],
    BYTES_TMP_M.assign_to BYTES_M.moved,
    BYTES_M.assign_to BYTES_TMP_M.moved,
    call GRID_M "alloc_false_grid" [i 49],
    M_GRID_M.assign_to (GRID_M.borrowed Mut),
    R_BYTES_M.assign_to (BYTES_M.borrowed Shr),
    call P1_M "bfs" [i 7, M_GRID_M.moved, i 12, R_BYTES_M.moved],
    matchon P1_M
      panic
      (seq [
        COND_M.assign_to ((P1_M.field Right).copied.eq (i 22)),
        assert_ COND_M.copied
      ]),
    R_BYTES_M.assign_to (BYTES_M.borrowed Shr),
    call P2_M "first_blocking" [i 7, R_BYTES_M.moved, i 12],
    COND_M.assign_to (P2_M.copied.eq (i 21)),
    assert_ COND_M.copied,
    IDX_M.assign_to (P2_M.copied.sub (i 1)),
    R_BYTES_M.assign_to (BYTES_M.borrowed Shr),
    call REF_C_M "byte_vec_index" [R_BYTES_M.moved, IDX_M.copied],
    ANS_C_M.assign_to REF_C_M.deref.copied,
    COND_M.assign_to ((ANS_C_M.field Fst).copied.eq (i 6)),
    assert_ COND_M.copied,
    COND_M.assign_to ((ANS_C_M.field Snd).copied.eq (i 1)),
    assert_ COND_M.copied,
    call U_M "grid_vec_free" [GRID_M.moved],
    call U_M "byte_vec_free" [BYTES_M.moved],
    RET_M.assign_to u,
    ret
  ]
}

def safeFuns : LLBC.Prog :=
  Aoc.IntArith.intArithDecls ++
  [allocFalseGridDecl, fillFalseGridDecl, dirDeltaDecl,
   markObstaclesDecl, exploreOneDirDecl, exploreNeighborsDecl, bfsLoopDecl, bfsDecl, bfs71Decl,
   firstBlockingDecl, firstBlocking71Decl, fillExampleBytesDecl, mainDecl]

def symExternStubs : LLBCSharp.Prog :=
  [ (VecLib.vecNewSigOf .bool "grid_vec_new").toSymbolicStub,
    (VecLib.vecLenSigOf .bool "grid_vec_len").toSymbolicStub,
    (VecLib.vecPushSigOf .bool "grid_vec_push").toSymbolicStub,
    (VecLib.vecPopSigOf .bool "grid_vec_pop").toSymbolicStub,
    (VecLib.vecIndexSigOf .bool "grid_vec_index").toSymbolicStub,
    (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub,
    (VecLib.vecFreeSigOf .bool "grid_vec_free").toSymbolicStub,
    (VecLib.vecNewSigOf coordTy "byte_vec_new").toSymbolicStub,
    (VecLib.vecLenSigOf coordTy "byte_vec_len").toSymbolicStub,
    (VecLib.vecPushSigOf coordTy "byte_vec_push").toSymbolicStub,
    (VecLib.vecPopSigOf coordTy "byte_vec_pop").toSymbolicStub,
    (VecLib.vecIndexSigOf coordTy "byte_vec_index").toSymbolicStub,
    (VecLib.vecIndexMutSigOf coordTy "byte_vec_index_mut").toSymbolicStub,
    (VecLib.vecFreeSigOf coordTy "byte_vec_free").toSymbolicStub,
    (VecDequeLib.dequeNewSigOf nodeTy "node_deque_new").toSymbolicStub,
    (VecDequeLib.dequePushBackSigOf nodeTy "node_deque_push_back").toSymbolicStub,
    (VecDequeLib.dequePopFrontSigOf nodeTy "node_deque_pop_front").toSymbolicStub,
    (VecDequeLib.dequeFreeSigOf nodeTy "node_deque_free").toSymbolicStub ]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ symExternStubs

private def allocFalseGridProg : LLBCSharp.Prog :=
  [ (VecLib.vecNewSigOf .bool "grid_vec_new").toSymbolicStub,
    (VecLib.vecPushSigOf .bool "grid_vec_push").toSymbolicStub ]

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("grid_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .bool "grid_vec_new").toSymbolicStub gridVecNewFn),
      ("grid_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .bool "grid_vec_push").toSymbolicStub gridVecPushFn) ]
    fun _ => none)
  allocFalseGridProg (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl)

private def fillFalseGridProg : LLBCSharp.Prog :=
  [ (VecLib.vecLenSigOf .bool "grid_vec_len").toSymbolicStub,
    (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub ]

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("grid_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf .bool "grid_vec_len").toSymbolicStub gridVecLenFn),
      ("grid_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub gridVecIndexMutFn) ]
    fun _ => none)
  fillFalseGridProg (LLBCSharp.toSymbolicFunDecl fillFalseGridDecl)

private def emptySymProg : LLBCSharp.Prog := []

#compile_llbc (eff := EmptyE)
  (fnEnv := fun _ => none)
  emptySymProg (LLBCSharp.toSymbolicFunDecl dirDeltaDecl)

private def markObstaclesProg : LLBCSharp.Prog :=
  [ (VecLib.vecIndexSigOf coordTy "byte_vec_index").toSymbolicStub,
    (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub ]

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("byte_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf coordTy "byte_vec_index").toSymbolicStub byteVecIndexFn),
      ("grid_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub gridVecIndexMutFn) ]
    fun _ => none)
  markObstaclesProg (LLBCSharp.toSymbolicFunDecl markObstaclesDecl)

private def exploreOneDirProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl dirDeltaDecl,
    (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub,
    (VecDequeLib.dequePushBackSigOf nodeTy "node_deque_push_back").toSymbolicStub ]

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("dir_delta", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl dirDeltaDecl) dir_delta),
      ("grid_vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub gridVecIndexMutFn),
      ("node_deque_push_back", LLBCSharp.wrapFnToSem (VecDequeLib.dequePushBackSigOf nodeTy "node_deque_push_back").toSymbolicStub nodeDequePushBackFn) ]
    fun _ => none)
  exploreOneDirProg (LLBCSharp.toSymbolicFunDecl exploreOneDirDecl)

private def exploreNeighborsProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl exploreOneDirDecl ]

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("explore_one_dir", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl exploreOneDirDecl) explore_one_dir) ]
    fun _ => none)
  exploreNeighborsProg (LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl)

local instance : LLBCSharp.HasDeepNoUnwind
    (LLBCSharp.eraseTy (.sum .unit .int)) :=
  inferInstanceAs (LLBCSharp.HasDeepNoUnwind (PUnit ⊕ Int))

local instance : LLBCSharp.PureDeepNoUnwind
    (LLBCSharp.eraseTy (.sum .unit .int)) :=
  inferInstanceAs (LLBCSharp.PureDeepNoUnwind (PUnit ⊕ Int))

local instance : LLBCSharp.HasDeepNoUnwind
    (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy optIntTy)) :=
  inferInstanceAs (LLBCSharp.HasDeepNoUnwind (PUnit ⊕ Int))

local instance : LLBCSharp.PureDeepNoUnwind
    (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy optIntTy)) :=
  inferInstanceAs (LLBCSharp.PureDeepNoUnwind (PUnit ⊕ Int))

theorem nodeDequeFreeFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind nodeDequeFreeFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

private def bfsLoopProg : LLBCSharp.Prog :=
  [ (VecDequeLib.dequePopFrontSigOf nodeTy "node_deque_pop_front").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl ]

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("node_deque_pop_front", LLBCSharp.wrapFnToSem (VecDequeLib.dequePopFrontSigOf nodeTy "node_deque_pop_front").toSymbolicStub nodeDequePopFrontFn),
      ("explore_neighbors", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl) explore_neighbors) ]
    fun _ => none)
  bfsLoopProg (LLBCSharp.toSymbolicFunDecl bfsLoopDecl)

private def bfsProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl fillFalseGridDecl,
    LLBCSharp.toSymbolicFunDecl markObstaclesDecl,
    LLBCSharp.toSymbolicFunDecl bfsLoopDecl,
    (VecDequeLib.dequeNewSigOf nodeTy "node_deque_new").toSymbolicStub,
    (VecDequeLib.dequePushBackSigOf nodeTy "node_deque_push_back").toSymbolicStub,
    (VecDequeLib.dequeFreeSigOf nodeTy "node_deque_free").toSymbolicStub ]

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("fill_false_grid", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fillFalseGridDecl) fill_false_grid),
      ("mark_obstacles", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl markObstaclesDecl) mark_obstacles),
      ("bfs_loop", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsLoopDecl) bfs_loop),
      ("node_deque_new", LLBCSharp.wrapFnToSem (VecDequeLib.dequeNewSigOf nodeTy "node_deque_new").toSymbolicStub nodeDequeNewFn),
      ("node_deque_push_back", LLBCSharp.wrapFnToSem (VecDequeLib.dequePushBackSigOf nodeTy "node_deque_push_back").toSymbolicStub nodeDequePushBackFn),
      ("node_deque_free", LLBCSharp.wrapFnToSem (VecDequeLib.dequeFreeSigOf nodeTy "node_deque_free").toSymbolicStub nodeDequeFreeFn) ]
    fun _ => none)
  bfsProg (LLBCSharp.toSymbolicFunDecl bfsDecl)

private def bfs71Prog : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl bfsDecl ]

set_option synthInstance.maxSize 512 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("bfs", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsDecl) bfs) ]
    fun _ => none)
  bfs71Prog (LLBCSharp.toSymbolicFunDecl bfs71Decl)

private def firstBlockingProg : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl allocFalseGridDecl,
    (VecLib.vecLenSigOf coordTy "byte_vec_len").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl,
    LLBCSharp.toSymbolicFunDecl bfsDecl,
    (VecLib.vecFreeSigOf .bool "grid_vec_free").toSymbolicStub ]

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("alloc_false_grid", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl) alloc_false_grid),
      ("byte_vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf coordTy "byte_vec_len").toSymbolicStub byteVecLenFn),
      ("div2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl) Aoc.IntArith.div2),
      ("bfs", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsDecl) bfs),
      ("grid_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .bool "grid_vec_free").toSymbolicStub gridVecFreeFn) ]
    fun _ => none)
  firstBlockingProg (LLBCSharp.toSymbolicFunDecl firstBlockingDecl)

private def firstBlocking71Prog : LLBCSharp.Prog :=
  [ LLBCSharp.toSymbolicFunDecl firstBlockingDecl ]

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("first_blocking", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl firstBlockingDecl) first_blocking) ]
    fun _ => none)
  firstBlocking71Prog (LLBCSharp.toSymbolicFunDecl firstBlocking71Decl)

private def fillExampleBytesProg : LLBCSharp.Prog :=
  [ (VecLib.vecPushSigOf coordTy "byte_vec_push").toSymbolicStub ]

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("byte_vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf coordTy "byte_vec_push").toSymbolicStub byteVecPushFn) ]
    fun _ => none)
  fillExampleBytesProg (LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl)

private def mainProg : LLBCSharp.Prog :=
  [ (VecLib.vecNewSigOf coordTy "byte_vec_new").toSymbolicStub,
    LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl,
    LLBCSharp.toSymbolicFunDecl allocFalseGridDecl,
    LLBCSharp.toSymbolicFunDecl bfsDecl,
    LLBCSharp.toSymbolicFunDecl firstBlockingDecl,
    (VecLib.vecIndexSigOf coordTy "byte_vec_index").toSymbolicStub,
    (VecLib.vecFreeSigOf .bool "grid_vec_free").toSymbolicStub,
    (VecLib.vecFreeSigOf coordTy "byte_vec_free").toSymbolicStub ]

set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("byte_vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf coordTy "byte_vec_new").toSymbolicStub byteVecNewFn),
      ("fill_example_bytes", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl) fill_example_bytes),
      ("alloc_false_grid", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl) alloc_false_grid),
      ("bfs", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsDecl) bfs),
      ("first_blocking", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl firstBlockingDecl) first_blocking),
      ("byte_vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf coordTy "byte_vec_index").toSymbolicStub byteVecIndexFn),
      ("grid_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .bool "grid_vec_free").toSymbolicStub gridVecFreeFn),
      ("byte_vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf coordTy "byte_vec_free").toSymbolicStub byteVecFreeFn) ]
    fun _ => none)
  mainProg (LLBCSharp.toSymbolicFunDecl mainDecl)

end Declarations

/-! ## Section 3: Universal `wpPure` Shortest-Path & Binary-Search Cutoff Proofs -/

section WPSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private theorem wpPure_later_intro {R : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]
  imodintro
  inext
  exact h

private theorem wpPure_later_step {R : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF} :
    wpPure ⊤ t Φ ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]
  iintro H; imodintro; inext; iexact H

private theorem wpPure_bind {A B : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) A} {k : A → ITree (BaseE ⊕ₑ EmptyE) B}
    {Φ₁ : A → IProp GF} {Φ₂ : B → IProp GF}
    (ht : ⊢ wpPure ⊤ t Φ₁) :
    (∀ a, Φ₁ a -∗ wpPure ⊤ (k a) Φ₂) ⊢ wpPure ⊤ (ITree.bind t k) Φ₂ := by
  iintro Hk
  wp_bind
  iapply (wpWith_wand (Φ₁ := Φ₁)) $$ [Hk] []
  · iintro %a Ha; iapply Hk; iexact Ha
  · istop; exact ht

private theorem wpPure_bind_back_prop {α R : Type}
    {back : Unit → ITree (BaseE ⊕ₑ EmptyE) α}
    {k : α → ITree (BaseE ⊕ₑ EmptyE) R}
    {P : α → Prop} {Φ : R → IProp GF} :
    (∀ u : Unit, wpPure ⊤ (back u) (fun z => iprop(⌜P z⌝))) -∗
    (∀ z, ⌜P z⌝ -∗ wpPure ⊤ (k z) Φ) -∗
    wpPure ⊤ (ITree.bind (back ()) k) Φ := by
  iintro Hback Hk
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun z => iprop(⌜P z⌝))) $$ [Hk] [Hback]
  · iintro %z %hz; iapply Hk; ipureintro; exact hz
  · iapply Hback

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

private theorem wp_loop_inv_apply {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ EmptyE) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF)
    (hstep : ⊢ ∀ a, I a -∗ wpPure ⊤ (body a)
      (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : ⊢ I a₀) :
    ⊢ wpPure ⊤ (ITree.loop body a₀) Φ := by
  iapply (ITree.Iris.wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I body a₀ Φ)
  · iintro !>; istop; exact hstep
  · iapply hinit

private theorem wpPure_back_id_init {α : Type} :
    ⊢@{IProp GF} □ ∀ y : α, wpPure ⊤ (.ret y) (fun z => iprop(⌜z = y⌝)) := by
  iintro !> %y
  erw [wpPure_ret]
  imodintro; ipureintro; rfl

private theorem replicate_append_singleton {α : Type} (v : α) :
    ∀ n, List.replicate n v ++ [v] = List.replicate (n + 1) v
  | 0 => rfl
  | n + 1 => congrArg (v :: ·) (replicate_append_singleton v n)

private theorem list_set_comm_same {α : Type} (xs : List α) (i j : Nat) (v : α) :
    (xs.set i v).set j v = (xs.set j v).set i v := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.getElem_set]
  split <;> split <;> rfl

theorem wp_alloc_false_grid (sz : Int) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (alloc_false_grid sz)
      (fun r => iprop(⌜r = List.replicate sz.toNat false⌝)) := by
  delta alloc_false_grid
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  dsimp only [gridVecNewFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b => iprop(⌜b.2.1 = List.replicate sz.toNat false⌝)))
  · iintro %b %hb
    erw [wpPure_ret]
    imodintro; ipureintro; exact hb
  · istop
    refine wp_loop_inv_apply
      (fun a => iprop(⌜0 ≤ a.2.1 ∧ a.2.2.1 = sz ∧ a.2.1.toNat ≤ sz.toNat ∧
        a.1 = List.replicate a.2.1.toNat false⌝)) _ _ _ ?_ ?_
    · iintro %a ⟨%hi0, %hsz, %hile, %hrep⟩
      by_cases hcond : a.2.2.1 ≤ a.2.1
      · simp only [hcond, ↓reduceIte]
        erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have heq : a.2.1.toNat = sz.toNat := by omega
        rw [hrep, heq]
      · simp only [hcond, ↓reduceIte]
        iapply wpPure_later_intro
        dsimp only [gridVecPushFn]
        erw [ITree.bind_ret, ITree.bind_ret, wpPure_ret]
        imodintro; inext; ipureintro; dsimp only
        have htoNat : (a.2.1 + 1).toNat = a.2.1.toNat + 1 := by omega
        refine ⟨by omega, hsz, by omega, ?_⟩
        rw [hrep, htoNat, replicate_append_singleton]
    · ipureintro; dsimp only
      exact ⟨by omega, rfl, Nat.zero_le _, rfl⟩

theorem wp_fill_false_grid (grid : List Bool) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (fill_false_grid grid)
      (fun (_, back) =>
        iprop(∀ u : Unit, ITree.Iris.wpPure ⊤ (back u)
          (fun grid' => iprop(⌜grid' = List.replicate grid.length false⌝)))) := by
  delta fill_false_grid
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  dsimp only [gridVecLenFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b =>
    iprop(⌜b.1.2.2.2.2.2.2.2.1 = List.replicate grid.length false⌝ ∗
      □ ∀ y : List Bool, wpPure ⊤ (b.2 y) (fun z => iprop(⌜z = y⌝)))))
  · iintro %b ⟨%hb, #Hback⟩
    erw [wpPure_ret]
    imodintro
    iintro %_
    iapply (wpWith_wand (Φ₁ := fun z => iprop(⌜z = b.1.2.2.2.2.2.2.2.1⌝)))
    · iintro %z %hz; ipureintro; rw [hz, hb]
    · iapply Hback
  · istop
    refine wp_loop_inv_apply
      (fun aClean =>
        iprop(⌜0 ≤ aClean.1.2.1 ∧ aClean.1.2.1.toNat ≤ grid.length ∧
          aClean.1.2.2.2.1 = (grid.length : Int) ∧
          aClean.1.2.2.2.2.2.1.length = grid.length ∧
          (∀ k (hk : k < aClean.1.2.2.2.2.2.1.length),
            k < aClean.1.2.1.toNat → aClean.1.2.2.2.2.2.1[k]'hk = false)⌝ ∗
          □ ∀ y : List Bool, wpPure ⊤ (aClean.2 y) (fun z => iprop(⌜z = y⌝))))
      _ _ _ ?_ ?_
    · iintro %aClean ⟨⟨%hi0, %hile, %hn, %hlen, %hpref⟩, #Hback⟩
      by_cases hcond : aClean.1.2.2.2.1 ≤ aClean.1.2.1
      · simp only [hcond, ↓reduceIte]
        erw [wpPure_ret]
        imodintro
        isplitr
        · ipureintro; dsimp only
          have hi_eq : aClean.1.2.1.toNat = grid.length := by omega
          refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
          rw [hpref k hk1 (by omega), List.getElem_replicate]
        · iexact Hback
      · simp only [hcond, ↓reduceIte]
        have hilt : aClean.1.2.1.toNat < aClean.1.2.2.2.2.2.1.length := by omega
        iapply wpPure_later_step
        erw [gridVecIndexMutFn_ok hi0 hilt, ITree.bind_ret]
        dsimp only
        erw [ITree.bind_ret, wpPure_ret]
        imodintro; inext
        isplitr
        · ipureintro; dsimp only
          have htoNat : (aClean.1.2.1 + 1).toNat = aClean.1.2.1.toNat + 1 := by omega
          refine ⟨by omega, by omega, hn, by simp [hlen], fun k hk hk_lt => ?_⟩
          rw [htoNat] at hk_lt
          rw [List.getElem_set]
          split
          · rfl
          · next hne =>
            exact hpref k (by simpa using hk) (by omega)
        · dsimp only; iexact Hback
    · isplitr
      · ipureintro; dsimp only
        exact ⟨by omega, Nat.zero_le _, rfl, rfl, fun _ _ hk => by omega⟩
      · iapply wpPure_back_id_init

theorem wp_dir_delta (d : Int) (hd0 : 0 ≤ d) (hd4 : d < 4) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (dir_delta d)
      (fun r => iprop(⌜r = bfsDirs[d.toNat]'(by simp [bfsDirs]; omega)⌝)) := by
  delta dir_delta
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [↓reduceIte, bfsDirs];
     erw [wpPure_ret]; imodintro; ipureintro; rfl)

theorem wp_mark_obstacles (side : Int) (grid : List Bool) (max_bytes : Int) (bytes : List Coord)
    (hside : 1 ≤ side)
    (hmax_nn : 0 ≤ max_bytes)
    (hmax_le : max_bytes.toNat ≤ bytes.length)
    (hvalid : ValidBytes side.toNat bytes)
    (hinv0 : GridObstacleInv side.toNat bytes 0 grid) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (mark_obstacles (side, grid, max_bytes, bytes))
      (fun (_, back) =>
        iprop(∃ g_obs, ⌜GridObstacleInv side.toNat bytes max_bytes.toNat g_obs⌝ ∗
          ∀ u : Unit, ITree.Iris.wpPure ⊤ (back u)
            (fun grid' => iprop(⌜grid' = g_obs.set 0 true⌝)))) := by
  delta mark_obstacles
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  have h0_lt : (0 : Int).toNat < grid.length := by
    rw [hinv0.grid_len]
    simpa using grid_index_lt (inBounds_zero_zero (show 1 ≤ side.toNat by omega))
  apply wpPure_later_intro
  erw [gridVecIndexMutFn_ok (by omega) h0_lt, ITree.bind_ret]
  dsimp only
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b =>
    iprop((∃ g_obs, ⌜GridObstacleInv side.toNat bytes max_bytes.toNat g_obs ∧
        b.1.2.2.2.2.2.2.2.2.2.1 = g_obs.set 0 true⌝) ∗
      □ ∀ y : List Bool, wpPure ⊤ (b.2 y) (fun z => iprop(⌜z = y⌝)))))
  · iintro %b ⟨⟨%g_obs, %hg_obs, %hb_eq⟩, #Hback⟩
    erw [wpPure_ret]
    imodintro
    iexists g_obs
    isplitr
    · ipureintro; exact hg_obs
    · iintro %_
      dsimp only
      iapply (wpWith_wand (Φ₁ := fun z => iprop(⌜z = b.1.2.2.2.2.2.2.2.2.2.1⌝)))
      · iintro %z %hz; ipureintro; rw [hz, hb_eq]
      · iapply Hback
  · istop
    refine wp_loop_inv_apply
      (fun aClean =>
        iprop((∃ g_obs,
          ⌜0 ≤ aClean.1.2.2.1 ∧ aClean.1.2.2.1.toNat ≤ max_bytes.toNat ∧
            aClean.1.1 = bytes ∧
            aClean.1.2.2.2.2.1 = max_bytes ∧
            aClean.1.2.2.2.2.2.1 = side ∧
            aClean.1.2.2.2.2.2.2.2.1 = g_obs.set 0 true ∧
            GridObstacleInv side.toNat bytes aClean.1.2.2.1.toNat g_obs⌝) ∗
          □ ∀ y : List Bool, wpPure ⊤ (aClean.2 y) (fun z => iprop(⌜z = y⌝))))
      _ _ _ ?_ ?_
    · iintro %aClean ⟨⟨%g_obs, %hi0, %hile, %hbytes_eq, %hmax_eq, %hside_eq, %hg_eq, %hginv⟩, #Hback⟩
      by_cases hcond : aClean.1.2.2.2.2.1 ≤ aClean.1.2.2.1
      · simp only [hcond, ↓reduceIte]
        erw [wpPure_ret]
        imodintro
        isplitr
        · iexists g_obs; ipureintro; dsimp only
          have hi_eq : aClean.1.2.2.1.toNat = max_bytes.toNat := by omega
          rw [← hi_eq]; exact ⟨hginv, hg_eq⟩
        · dsimp only; iexact Hback
      · simp only [hcond, ↓reduceIte]
        have hi_lt : aClean.1.2.2.1.toNat < bytes.length := by omega
        iapply wpPure_later_step
        have hb_idx : byteVecIndexFn (aClean.1.1, aClean.1.2.2.1) =
            .ret (bytes[aClean.1.2.2.1.toNat]'hi_lt) := by
          rw [hbytes_eq]; exact byteVecIndexFn_ok hi0 hi_lt
        erw [hb_idx, LeanDev.ITree.catchUnwind_ret, ITree.bind_ret]
        dsimp only
        iapply wpPure_later_step
        have hside_cast : ((side.toNat : Nat) : Int) = side := Int.toNat_of_nonneg (by omega)
        have hp := hvalid (bytes[aClean.1.2.2.1.toNat]'hi_lt) (List.getElem_mem hi_lt)
        have hidx_b := int_grid_index_bounds (side := side.toNat) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
        rw [hside_cast] at hidx_b
        have hsi_nn : 0 ≤ (bytes[aClean.1.2.2.1.toNat]'hi_lt).2 * aClean.1.2.2.2.2.2.1 +
            (bytes[aClean.1.2.2.1.toNat]'hi_lt).1 := by rw [hside_eq]; exact hidx_b.1
        have hsi_lt : ((bytes[aClean.1.2.2.1.toNat]'hi_lt).2 * aClean.1.2.2.2.2.2.1 +
            (bytes[aClean.1.2.2.1.toNat]'hi_lt).1).toNat < aClean.1.2.2.2.2.2.2.2.1.length := by
          rw [hg_eq, List.length_set, hginv.grid_len, hside_eq]; omega
        erw [gridVecIndexMutFn_ok hsi_nn hsi_lt, ITree.bind_ret]
        dsimp only
        erw [ITree.bind_ret, wpPure_ret]
        imodintro; inext
        isplitr
        · let si := ((bytes[aClean.1.2.2.1.toNat]'hi_lt).2 * side +
            (bytes[aClean.1.2.2.1.toNat]'hi_lt).1).toNat
          iexists (g_obs.set si true)
          ipureintro; dsimp only
          have htoNat : (aClean.1.2.2.1 + 1).toNat = aClean.1.2.2.1.toNat + 1 := by omega
          refine ⟨by omega, by omega, hbytes_eq, hmax_eq, hside_eq, ?_, ?_⟩
          · rw [hg_eq, hside_eq]; exact list_set_comm_same g_obs 0 si true
          · rw [htoNat]
            have hstep := gridObstacleInv_step_validBytes hginv hvalid hi_lt
            rwa [hside_cast] at hstep
        · dsimp only; iexact Hback
    · isplitr
      · iexists grid; ipureintro; dsimp only
        exact ⟨by omega, Nat.zero_le _, rfl, rfl, rfl, rfl, hinv0⟩
      · iapply wpPure_back_id_init

theorem wp_explore_one_dir (side : Int) (cur : BfsNode) (d : Int)
    (grid : List Bool) (queue : List BfsNode)
    (obs : Nat → Nat → Bool)
    (hside : 1 ≤ side)
    (hd_nn : 0 ≤ d) (hd_lt : d < 4)
    (hinv : BfsInnerInv side.toNat obs cur.1 cur.2.1 cur.2.2 d.toNat grid queue) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (explore_one_dir (side, cur, d, grid, queue))
      (fun (_, back_g, back_q) =>
        iprop(∃ grid' queue',
          ⌜BfsInnerInv side.toNat obs cur.1 cur.2.1 cur.2.2 (d.toNat + 1) grid' queue'⌝ ∗
          (∀ u : Unit, ITree.Iris.wpPure ⊤ (back_g u) (fun g => iprop(⌜g = grid'⌝))) ∗
          (∀ u : Unit, ITree.Iris.wpPure ⊤ (back_q u) (fun q => iprop(⌜q = queue'⌝))))) := by
  delta explore_one_dir
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  have hside_cast : ((side.toNat : Nat) : Int) = side := Int.toNat_of_nonneg (by omega)
  apply wpPure_later_intro
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r =>
    iprop(⌜r = bfsDirs[d.toNat]'(by simp [bfsDirs]; omega)⌝)))
  · iintro %nb %hdir_eq
    rcases nb with ⟨dx, dy⟩
    have hd_nat_lt : d.toNat < 4 := by omega
    have hdir_bang : bfsDirs[d.toNat]! = (dx, dy) := by
      rw [getElem!_pos bfsDirs d.toNat (by simp [bfsDirs]; omega), ← hdir_eq]
    have hoob_close :
        (cur.1 + dx < 0 ∨ cur.2.1 + dy < 0 ∨
          (side.toNat : Int) ≤ cur.1 + dx ∨ (side.toNat : Int) ≤ cur.2.1 + dy) →
        ⊢@{IProp GF} wpPure ⊤
          (pure ((), (fun _ : Unit => pure grid), (fun _ : Unit => pure queue)))
          (fun x =>
            iprop(∃ grid' queue',
              ⌜BfsInnerInv side.toNat obs cur.1 cur.2.1 cur.2.2 (d.toNat + 1) grid' queue'⌝ ∗
              (∀ u : Unit, wpPure ⊤ (x.2.1 u) (fun g => iprop(⌜g = grid'⌝))) ∗
              (∀ u : Unit, wpPure ⊤ (x.2.2 u) (fun q => iprop(⌜q = queue'⌝))))) := by
      intro hoob
      erw [wpPure_ret]
      imodintro
      iexists grid, queue
      isplitr
      · ipureintro; exact bfsInnerInv_step_oob hinv hd_nat_lt hdir_bang hoob
      · isplitl
        · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rfl
        · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rfl
    dsimp only
    by_cases h1 : 0 ≤ cur.1 + dx
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 0 ≤ cur.2.1 + dy
      · simp only [h2, ↓reduceIte]
        by_cases h3 : side ≤ cur.1 + dx
        · simp only [h3, ↓reduceIte]
          istop; exact hoob_close (Or.inr (Or.inr (Or.inl (by omega))))
        · simp only [h3, ↓reduceIte]
          by_cases h4 : side ≤ cur.2.1 + dy
          · simp only [h4, ↓reduceIte]
            istop; exact hoob_close (Or.inr (Or.inr (Or.inr (by omega))))
          · simp only [h4, ↓reduceIte]
            have hnx1 : cur.1 + dx < (side.toNat : Int) := by omega
            have hny1 : cur.2.1 + dy < (side.toNat : Int) := by omega
            have hidx_b := int_grid_index_bounds (side := side.toNat) h1 hnx1 h2 hny1
            rw [hside_cast] at hidx_b
            have hsi_lt : ((cur.2.1 + dy) * side + (cur.1 + dx)).toNat < grid.length := by
              rw [hinv.grid_len]; omega
            iapply wpPure_later_intro
            erw [gridVecIndexMutFn_ok hidx_b.1 hsi_lt, ITree.bind_ret]
            dsimp only
            cases hcell : grid[((cur.2.1 + dy) * side + (cur.1 + dx)).toNat]'hsi_lt with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              iapply wpPure_later_intro
              dsimp only [nodeDequePushBackFn]
              erw [ITree.bind_ret, ITree.bind_ret, ITree.bind_ret, wpPure_ret]
              imodintro
              have hcell_bang : grid[(cur.2.1 + dy).toNat * side.toNat + (cur.1 + dx).toNat]! = false := by
                rw [← hidx_b.2.2, getElem!_pos grid _ hsi_lt]; exact hcell
              iexists (grid.set ((cur.2.1 + dy).toNat * side.toNat + (cur.1 + dx).toNat) true),
                (queue ++ [(cur.1 + dx, (cur.2.1 + dy, cur.2.2 + 1))])
              isplitr
              · ipureintro
                exact (bfsInnerInv_step_push hinv hd_nat_lt hdir_bang h1 hnx1 h2 hny1 hcell_bang).2.2.1
              · isplitl
                · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rw [hidx_b.2.2]
                · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              erw [ITree.bind_ret, wpPure_ret]
              imodintro
              have hcell_bang : grid[(cur.2.1 + dy).toNat * side.toNat + (cur.1 + dx).toNat]! = true := by
                rw [← hidx_b.2.2, getElem!_pos grid _ hsi_lt]; exact hcell
              iexists grid, queue
              isplitr
              · ipureintro
                exact bfsInnerInv_step_visited hinv hd_nat_lt hdir_bang h1 hnx1 h2 hny1 hcell_bang
              · isplitl
                · iintro %_; erw [wpPure_ret]; imodintro; ipureintro
                  rw [← hcell]; exact List.set_getElem_self hsi_lt
                · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rfl
      · simp only [h2, ↓reduceIte]
        istop; exact hoob_close (Or.inr (Or.inl (by omega)))
    · simp only [h1, ↓reduceIte]
      istop; exact hoob_close (Or.inl (by omega))
  · exact wp_dir_delta d hd_nn hd_lt

private theorem wp_explore_one_dir_bind {P : IProp GF} (side cx cy cs d : Int)
    (grid : List Bool) (queue : List BfsNode) (obs : Nat → Nat → Bool)
    {R : Type} (k : List Bool → List BfsNode → ITree (BaseE ⊕ₑ EmptyE) R)
    (Φ : R → IProp GF)
    (hside : 1 ≤ side) (hd_nn : 0 ≤ d) (hd_lt : d < 4)
    (hinv : BfsInnerInv side.toNat obs cx cy cs d.toNat grid queue)
    (hk : ∀ grid' queue',
      BfsInnerInv side.toNat obs cx cy cs (d.toNat + 1) grid' queue' →
      (P ⊢ wpPure ⊤ (k grid' queue') Φ)) :
    P ⊢ wpPure ⊤
      (ITree.later do
        let (_, back, back_1) ← explore_one_dir (side, (cx, cy, cs), d, grid, queue)
        let x ← back ()
        let x_1 ← back_1 ()
        k x x_1)
      Φ := by
  iintro HP
  iapply wpPure_later_step
  iapply (wpPure_bind (wp_explore_one_dir side (cx, cy, cs) d grid queue obs hside hd_nn hd_lt hinv))
  iintro %r ⟨%grid', %queue', %hinv', Hbg, Hbq⟩
  rcases r with ⟨_, back_g, back_q⟩
  iapply wpPure_bind_back_prop $$ [Hbg]
  · iexact Hbg
  iintro %g %hg
  iapply wpPure_bind_back_prop $$ [Hbq]
  · iexact Hbq
  iintro %q %hq
  subst hg hq
  iapply (hk g q hinv')
  iexact HP

private theorem wp_explore_4_dirs_bind {P : IProp GF} (side cx cy cs : Int)
    (grid : List Bool) (queue : List BfsNode) (obs : Nat → Nat → Bool)
    {R : Type} (k : List Bool → List BfsNode → ITree (BaseE ⊕ₑ EmptyE) R)
    (Φ : R → IProp GF)
    (hside : 1 ≤ side)
    (hinv : BfsInnerInv side.toNat obs cx cy cs 0 grid queue)
    (hk : ∀ grid' queue',
      BfsInv side.toNat obs grid' queue' →
      (P ⊢ wpPure ⊤ (k grid' queue') Φ)) :
    P ⊢ wpPure ⊤
      (ITree.later do
        let (_, back, back_1) ← explore_one_dir (side, (cx, cy, cs), 0, grid, queue)
        let x ← back ()
        let x_1 ← back_1 ()
        ITree.later do
          let (_, back, back_2) ← explore_one_dir (side, (cx, cy, cs), 1, x, x_1)
          let x ← back ()
          let x_2 ← back_2 ()
          ITree.later do
            let (_, back, back_3) ← explore_one_dir (side, (cx, cy, cs), 2, x, x_2)
            let x ← back ()
            let x_3 ← back_3 ()
            ITree.later do
              let (_, back, back_4) ← explore_one_dir (side, (cx, cy, cs), 3, x, x_3)
              let x ← back ()
              let x_4 ← back_4 ()
              k x x_4)
      Φ :=
  wp_explore_one_dir_bind side cx cy cs 0 grid queue obs _ _ hside (by omega) (by omega) hinv
    fun g1 q1 h1 =>
  wp_explore_one_dir_bind side cx cy cs 1 g1 q1 obs _ _ hside (by omega) (by omega) h1
    fun g2 q2 h2 =>
  wp_explore_one_dir_bind side cx cy cs 2 g2 q2 obs _ _ hside (by omega) (by omega) h2
    fun g3 q3 h3 =>
  wp_explore_one_dir_bind side cx cy cs 3 g3 q3 obs _ _ hside (by omega) (by omega) h3
    fun g4 q4 h4 =>
  hk g4 q4 (bfsInv_of_bfsInnerInv h4)

theorem wp_explore_neighbors (side : Int) (cur : BfsNode)
    (grid : List Bool) (queue : List BfsNode)
    (obs : Nat → Nat → Bool)
    (hside : 1 ≤ side)
    (hinv : BfsInnerInv side.toNat obs cur.1 cur.2.1 cur.2.2 0 grid queue) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (explore_neighbors (side, cur, grid, queue))
      (fun (_, back_grid, back_queue) =>
        iprop(∃ grid' queue',
          ⌜BfsInv side.toNat obs grid' queue'⌝ ∗
          (∀ u : Unit, ITree.Iris.wpPure ⊤ (back_grid u) (fun g => iprop(⌜g = grid'⌝))) ∗
          (∀ u : Unit, ITree.Iris.wpPure ⊤ (back_queue u) (fun q => iprop(⌜q = queue'⌝))))) := by
  rcases cur with ⟨cx, cy, cs⟩
  delta explore_neighbors
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  refine wp_explore_4_dirs_bind (P := iprop(emp))
    side cx cy cs grid queue obs _ _ hside hinv fun g4 q4 hinv4 => ?_
  iintro _
  erw [wpPure_ret]
  imodintro
  iexists g4, q4
  isplitr; · ipureintro; exact hinv4
  isplitr
  · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rfl
  · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; rfl

private def BfsAnsOk (side : Nat) (obs : Nat → Nat → Bool) (res : Unit ⊕ Int) : Prop :=
  (∀ steps, res = .inr steps →
    0 ≤ steps ∧ steps < ((side * side : Nat) : Int) ∧
    IsShortestDist side obs (side - 1) (side - 1) steps.toNat) ∧
  (res = .inl () → Unreachable side obs (side - 1) (side - 1))

theorem wp_bfs_loop (side : Int) (grid : List Bool) (queue : List BfsNode)
    (obs : Nat → Nat → Bool)
    (hside : 1 ≤ side)
    (hinv : BfsInv side.toNat obs grid queue) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (bfs_loop (side, grid, queue))
      (fun ((res, _), back) =>
        iprop(⌜(∀ steps, res = .inr steps →
            0 ≤ steps ∧ steps < ((side.toNat * side.toNat : Nat) : Int) ∧
            IsShortestDist side.toNat obs (side.toNat - 1) (side.toNat - 1) steps.toNat) ∧
          (res = .inl () →
            Unreachable side.toNat obs (side.toNat - 1) (side.toNat - 1))⌝ ∗
        ∀ u : Unit, ITree.Iris.wpPure ⊤ (back u)
          (fun grid' => iprop(⌜grid'.length = side.toNat * side.toNat⌝)))) := by
  delta bfs_loop
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b =>
    iprop(⌜BfsAnsOk side.toNat obs b.1.2.2.2.1.1 ∧
        b.1.2.2.2.2.2.2.1.length = side.toNat * side.toNat⌝ ∗
      □ ∀ y : List Bool, wpPure ⊤ (b.2 y) (fun z => iprop(⌜z = y⌝)))))
  · iintro %b ⟨⟨%hans, %hglen⟩, #Hback⟩
    erw [wpPure_ret]
    imodintro
    isplitr
    · ipureintro; exact hans
    · iintro %_
      dsimp only
      iapply (wpWith_wand (Φ₁ := fun z => iprop(⌜z = b.1.2.2.2.2.2.2.1⌝)))
      · iintro %z %hz; ipureintro; rw [hz]; exact hglen
      · iapply Hback
  · istop
    refine wp_loop_inv_apply
      (fun aClean =>
        iprop(⌜aClean.1.2.2.2.2.2.1 = side ∧
          aClean.1.2.2.2.2.2.2.2.2.1.length = side.toNat * side.toNat ∧
          (if aClean.1.2.1 then
            BfsAnsOk side.toNat obs aClean.1.1
          else
            BfsInv side.toNat obs aClean.1.2.2.2.2.2.2.2.2.1 aClean.1.2.2.2.2.1)⌝ ∗
          □ ∀ y : List Bool, wpPure ⊤ (aClean.2 y) (fun z => iprop(⌜z = y⌝))))
      _ _ _ ?_ ?_
    · iintro %aClean ⟨⟨%hside_eq, %hglen, %hstate⟩, #Hback⟩
      cases hdone : aClean.1.2.1 with
      | true =>
        rw [hdone] at hstate
        simp only [↓reduceIte] at hstate ⊢
        erw [wpPure_ret]
        imodintro
        isplitr
        · ipureintro; dsimp only; exact ⟨hstate, hglen⟩
        · dsimp only; iexact Hback
      | false =>
        rw [hdone] at hstate
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate ⊢
        iapply wpPure_later_step
        cases hq : aClean.1.2.2.2.2.1 with
        | nil =>
          rw [hq] at hstate
          dsimp only [nodeDequePopFrontFn]
          erw [ITree.bind_ret, ITree.bind_ret, wpPure_ret]
          imodintro; inext
          isplitr
          · ipureintro; dsimp only
            refine ⟨hside_eq, hglen, ?_⟩
            exact ⟨by rintro _ ⟨⟩, fun _ => unreachable_of_bfsInv_nil hstate⟩
          · dsimp only; iexact Hback
        | cons hd rest =>
          rcases hd with ⟨cx, cy, cs⟩
          rw [hq] at hstate
          dsimp only [nodeDequePopFrontFn]
          erw [ITree.bind_ret, ITree.bind_ret]
          dsimp only
          have hside_cast : ((side.toNat : Nat) : Int) = side := Int.toNat_of_nonneg (by omega)
          by_cases hcx : cx = aClean.1.2.2.2.2.2.1 - 1
          · simp only [hcx, ↓reduceIte]
            by_cases hcy : cy = aClean.1.2.2.2.2.2.1 - 1
            · simp only [hcy, ↓reduceIte]
              erw [wpPure_ret]
              imodintro; inext
              isplitr
              · ipureintro; dsimp only
                refine ⟨hside_eq, hglen, ?_⟩
                have hsd := isShortestDist_of_bfsInv_head hstate
                  (by rw [hside_cast, ← hside_eq]; exact hcx)
                  (by rw [hside_cast, ← hside_eq]; exact hcy)
                refine ⟨fun steps hsteps => ?_, by rintro ⟨⟩⟩
                cases hsteps
                exact hsd
              · dsimp only; iexact Hback
            · simp only [hcy, ↓reduceIte]
              rw [← hcx]
              have hnt_int : ¬ (cx = (side.toNat : Int) - 1 ∧ cy = (side.toNat : Int) - 1) := by
                rintro ⟨_, h2⟩; exact hcy (by rw [hside_eq, ← hside_cast]; exact h2)
              have hinner0 : BfsInnerInv aClean.1.2.2.2.2.2.1.toNat obs cx cy cs 0
                  aClean.1.2.2.2.2.2.2.2.2.1 rest := by
                rw [hside_eq]; exact bfsInnerInv_of_bfsInv_int hstate hnt_int
              iapply wpPure_later_step
              iapply (wpPure_bind (wp_explore_neighbors aClean.1.2.2.2.2.2.1 (cx, cy, cs)
                aClean.1.2.2.2.2.2.2.2.2.1 rest obs (by omega) hinner0))
              iintro %r ⟨%g4, %q4, %hinv4, Hbg, Hbq⟩
              rcases r with ⟨_, back_g, back_q⟩
              iapply wpPure_bind_back_prop $$ [Hbg]
              · iexact Hbg
              iintro %g %hg
              iapply wpPure_bind_back_prop $$ [Hbq]
              · iexact Hbq
              iintro %q %hq
              subst hg hq
              erw [wpPure_ret]
              imodintro; inext
              isplitr
              · ipureintro; dsimp only
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hside_eq] at hinv4
                exact ⟨hside_eq, hinv4.grid_len, hinv4⟩
              · dsimp only; iexact Hback
          · simp only [hcx, ↓reduceIte]
            have hnt_int : ¬ (cx = (side.toNat : Int) - 1 ∧ cy = (side.toNat : Int) - 1) := by
              rintro ⟨h1, _⟩; exact hcx (by rw [hside_eq, ← hside_cast]; exact h1)
            have hinner0 : BfsInnerInv aClean.1.2.2.2.2.2.1.toNat obs cx cy cs 0
                aClean.1.2.2.2.2.2.2.2.2.1 rest := by
              rw [hside_eq]; exact bfsInnerInv_of_bfsInv_int hstate hnt_int
            iapply wpPure_later_step
            iapply (wpPure_bind (wp_explore_neighbors aClean.1.2.2.2.2.2.1 (cx, cy, cs)
              aClean.1.2.2.2.2.2.2.2.2.1 rest obs (by omega) hinner0))
            iintro %r ⟨%g4, %q4, %hinv4, Hbg, Hbq⟩
            rcases r with ⟨_, back_g, back_q⟩
            iapply wpPure_bind_back_prop $$ [Hbg]
            · iexact Hbg
            iintro %g %hg
            iapply wpPure_bind_back_prop $$ [Hbq]
            · iexact Hbq
            iintro %q %hq
            subst hg hq
            erw [wpPure_ret]
            imodintro; inext
            isplitr
            · ipureintro; dsimp only
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hside_eq] at hinv4
              exact ⟨hside_eq, hinv4.grid_len, hinv4⟩
            · dsimp only; iexact Hback
    · isplitr
      · ipureintro; dsimp only
        exact ⟨rfl, hinv.grid_len, hinv⟩
      · iapply wpPure_back_id_init

/-- Universal shortest-path & panic-freedom specification for `bfs(side, grid, max_bytes, bytes)`. -/
theorem wp_bfs (side : Int) (grid : List Bool) (max_bytes : Int) (bytes : List Coord)
    (hside : 1 ≤ side)
    (hgrid : grid.length = side.toNat * side.toNat)
    (hmax_nn : 0 ≤ max_bytes)
    (hmax_le : max_bytes.toNat ≤ bytes.length)
    (hvalid : ValidBytes side.toNat bytes)
    (horigin : blocked bytes max_bytes.toNat 0 0 = false) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (bfs (side, grid, max_bytes, bytes))
      (fun (res, back) =>
        iprop(⌜res = bfsSpec side.toNat max_bytes.toNat bytes ∧
          (∀ steps, res = .inr steps →
            0 ≤ steps ∧ steps < ((side.toNat * side.toNat : Nat) : Int) ∧
            IsShortestDist side.toNat (blocked bytes max_bytes.toNat)
              (side.toNat - 1) (side.toNat - 1) steps.toNat) ∧
          (res = .inl () →
            Unreachable side.toNat (blocked bytes max_bytes.toNat)
              (side.toNat - 1) (side.toNat - 1))⌝ ∗
        ∀ u : Unit, ITree.Iris.wpPure ⊤ (back u)
          (fun grid' => iprop(⌜grid'.length = side.toNat * side.toNat⌝)))) := by
  delta bfs
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun (_, back0) =>
    iprop(∀ u : Unit, wpPure ⊤ (back0 u)
      (fun grid' => iprop(⌜grid' = List.replicate grid.length false⌝)))))
  · iintro %r0 Hback0
    rcases r0 with ⟨_, back0⟩
    iapply wpPure_bind_back_prop $$ [Hback0]
    · iexact Hback0
    iintro %x0 %hx0
    dsimp only [VecLib.tyModel, ModelTy.LeanTy] at x0 hx0 ⊢
    have hinv0 : GridObstacleInv side.toNat bytes 0 x0 := by
      rw [hx0, hgrid]; exact gridObstacleInv_replicate_false side.toNat bytes
    iapply wpPure_later_step
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun (_, back1) =>
      iprop(∃ g_obs, ⌜GridObstacleInv side.toNat bytes max_bytes.toNat g_obs⌝ ∗
        ∀ u : Unit, wpPure ⊤ (back1 u)
          (fun grid' => iprop(⌜grid' = g_obs.set 0 true⌝)))))
    · iintro %r1 ⟨%g_obs, %hg_obs, Hback1⟩
      rcases r1 with ⟨_, back1⟩
      iapply wpPure_later_step
      dsimp only [nodeDequeNewFn]
      erw [ITree.bind_ret]
      iapply wpPure_later_step
      dsimp only [nodeDequePushBackFn]
      erw [ITree.bind_ret]
      iapply wpPure_bind_back_prop $$ [Hback1]
      · iexact Hback1
      iintro %x1 %hx1
      dsimp only
      erw [ITree.bind_ret]
      iapply wpPure_later_step
      have hbfs0 : BfsInv side.toNat (blocked bytes max_bytes.toNat) x1 [(0, (0, 0))] := by
        rw [hx1]; exact bfsInv_init (show 1 ≤ side.toNat by omega) hg_obs horigin
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun ((res, _), back_bl) =>
        iprop(⌜(∀ steps, res = .inr steps →
            0 ≤ steps ∧ steps < ((side.toNat * side.toNat : Nat) : Int) ∧
            IsShortestDist side.toNat (blocked bytes max_bytes.toNat)
              (side.toNat - 1) (side.toNat - 1) steps.toNat) ∧
          (res = .inl () →
            Unreachable side.toNat (blocked bytes max_bytes.toNat)
              (side.toNat - 1) (side.toNat - 1))⌝ ∗
        ∀ u : Unit, wpPure ⊤ (back_bl u)
          (fun grid' => iprop(⌜grid'.length = side.toNat * side.toNat⌝)))))
      · iintro %r_bl ⟨%hres, Hback_bl⟩
        rcases r_bl with ⟨⟨res, q_end⟩, back_bl⟩
        iapply wpPure_later_step
        dsimp only [nodeDequeFreeFn]
        erw [ITree.bind_ret]
        iapply wpPure_bind_back_prop $$ [Hback_bl]
        · iexact Hback_bl
        iintro %x2 %hx2
        erw [wpPure_ret]
        imodintro
        isplitr
        · ipureintro
          refine ⟨?_, hres.1, hres.2⟩
          cases res with
          | inl u =>
            cases u
            exact ((bfsSpec_eq_inl_iff (show 1 ≤ side.toNat by omega) hmax_le hvalid horigin).mpr
              (hres.2 rfl)).symm
          | inr steps =>
            have hs := hres.1 steps rfl
            have hcast : ((steps.toNat : Nat) : Int) = steps := Int.toNat_of_nonneg hs.1
            rw [← hcast]
            exact ((bfsSpec_eq_inr_iff (show 1 ≤ side.toNat by omega) hmax_le hvalid horigin
              steps.toNat).mpr hs.2.2).symm
        · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; exact hx2
      · istop; exact wp_bfs_loop side x1 [(0, (0, 0))] (blocked bytes max_bytes.toNat) hside hbfs0
    · istop; exact wp_mark_obstacles side x0 max_bytes bytes hside hmax_nn hmax_le hvalid hinv0
  · exact wp_fill_false_grid grid

/-- Full `71×71` AoC grid specialization of `wp_bfs`. -/
theorem wp_bfs_71 (grid : List Bool) (max_bytes : Int) (bytes : List Coord)
    (hgrid : grid.length = 71 * 71)
    (hmax_nn : 0 ≤ max_bytes)
    (hmax_le : max_bytes.toNat ≤ bytes.length)
    (hvalid : ValidBytes 71 bytes)
    (horigin : blocked bytes max_bytes.toNat 0 0 = false) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (bfs_71 (grid, max_bytes, bytes))
      (fun (res, back) =>
        iprop(⌜res = bfsSpec 71 max_bytes.toNat bytes ∧
          (∀ steps, res = .inr steps →
            0 ≤ steps ∧ steps < 71 * 71 ∧
            IsShortestDist 71 (blocked bytes max_bytes.toNat) 70 70 steps.toNat) ∧
          (res = .inl () →
            Unreachable 71 (blocked bytes max_bytes.toNat) 70 70)⌝ ∗
        ∀ u : Unit, ITree.Iris.wpPure ⊤ (back u)
          (fun grid' => iprop(⌜grid'.length = 71 * 71⌝)))) := by
  delta bfs_71
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun (res, back) =>
    iprop(⌜res = bfsSpec (71 : Int).toNat max_bytes.toNat bytes ∧
      (∀ steps, res = .inr steps →
        0 ≤ steps ∧ steps < (((71 : Int).toNat * (71 : Int).toNat : Nat) : Int) ∧
        IsShortestDist (71 : Int).toNat (blocked bytes max_bytes.toNat)
          ((71 : Int).toNat - 1) ((71 : Int).toNat - 1) steps.toNat) ∧
      (res = .inl () →
        Unreachable (71 : Int).toNat (blocked bytes max_bytes.toNat)
          ((71 : Int).toNat - 1) ((71 : Int).toNat - 1))⌝ ∗
    ∀ u : Unit, wpPure ⊤ (back u)
      (fun grid' => iprop(⌜grid'.length = (71 : Int).toNat * (71 : Int).toNat⌝)))))
  · iintro %r ⟨%hres, Hback⟩
    rcases r with ⟨res, back⟩
    iapply wpPure_bind_back_prop $$ [Hback]
    · iexact Hback
    iintro %g' %hg'
    erw [wpPure_ret]
    imodintro
    isplitr
    · ipureintro; exact hres
    · iintro %_; erw [wpPure_ret]; imodintro; ipureintro; exact hg'
  · exact wp_bfs 71 grid max_bytes bytes (by omega) hgrid hmax_nn hmax_le hvalid horigin

private theorem binSearchInv_exit_eq_spec {side : Nat} {bytes : List Coord}
    {min_init hi : Nat}
    (hside : 1 ≤ side)
    (hmin_le : min_init ≤ bytes.length)
    (hvalid : ValidBytes side bytes)
    (horigin : blocked bytes bytes.length 0 0 = false)
    (hunreach : Unreachable side (blocked bytes bytes.length) (side - 1) (side - 1))
    (hinv : BinSearchInv side bytes min_init hi hi) :
    hi = firstBlockingSpec side bytes min_init := by
  have hs := firstBlockingSpec_sound hside hmin_le hvalid horigin hunreach
  dsimp only at hs
  let k := firstBlockingSpec side bytes min_init
  by_cases hlt : hi < k
  · have hmk : min_init < k := Nat.lt_of_le_of_lt hinv.min_le_lo hlt
    obtain ⟨d, hd⟩ := hs.2.2.2 hmk
    exact False.elim (hinv.hi_unreachable d (hd.mono_blocked (by omega)))
  · by_cases hgt : k < hi
    · have hmhi : min_init < hi := Nat.lt_of_le_of_lt hs.1 hgt
      obtain ⟨d, hd⟩ := hinv.lo_reachable hmhi
      exact False.elim (hs.2.2.1 d (hd.mono_blocked (by omega)))
    · omega

/-- Universal binary-search cutoff & panic-freedom specification for `first_blocking`. -/
theorem wp_first_blocking (side : Int) (bytes : List Coord) (min_init : Int)
    (hside : 1 ≤ side)
    (hmin_nn : 0 ≤ min_init)
    (hmin_le : min_init.toNat ≤ bytes.length)
    (hvalid : ValidBytes side.toNat bytes)
    (horigin : blocked bytes bytes.length 0 0 = false)
    (hunreach : Unreachable side.toNat (blocked bytes bytes.length)
      (side.toNat - 1) (side.toNat - 1)) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (first_blocking (side, bytes, min_init))
      (fun r =>
        iprop(⌜r = (firstBlockingSpec side.toNat bytes min_init.toNat : Int) ∧
          min_init ≤ r ∧ r ≤ (bytes.length : Int) ∧
          Unreachable side.toNat (blocked bytes r.toNat)
            (side.toNat - 1) (side.toNat - 1) ∧
          (min_init.toNat < r.toNat →
            ∃ d, ReachableIn side.toNat (blocked bytes (r.toNat - 1))
              (side.toNat - 1) (side.toNat - 1) d)⌝)) := by
  delta first_blocking
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  iapply wpPure_later_step
  iapply (wpPure_bind (wp_alloc_false_grid (side * side)))
  iintro %g0 %hg0
  have hg0_len : g0.length = side.toNat * side.toNat := by
    rw [hg0, List.length_replicate, Int.toNat_mul (by omega) (by omega)]
  iapply wpPure_later_step
  dsimp only [byteVecLenFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b =>
    iprop(⌜b.1.2.2.2.1 = (firstBlockingSpec side.toNat bytes min_init.toNat : Int) ∧
      min_init ≤ b.1.2.2.2.1 ∧ b.1.2.2.2.1 ≤ (bytes.length : Int) ∧
      Unreachable side.toNat (blocked bytes b.1.2.2.2.1.toNat)
        (side.toNat - 1) (side.toNat - 1) ∧
      (min_init.toNat < b.1.2.2.2.1.toNat →
        ∃ d, ReachableIn side.toNat (blocked bytes (b.1.2.2.2.1.toNat - 1))
          (side.toNat - 1) (side.toNat - 1) d)⌝)))
  · iintro %b %hb
    iapply wpPure_later_step
    dsimp only [gridVecFreeFn]
    erw [ITree.bind_ret, wpPure_ret]
    imodintro; ipureintro; exact hb
  · istop
    refine wp_loop_inv_apply
      (fun a =>
        iprop(⌜a.1.1 = bytes ∧
          a.1.2.1.length = side.toNat * side.toNat ∧
          a.1.2.2.2.2.2.1 = side ∧
          0 ≤ a.1.2.2.2.1 ∧
          0 ≤ a.1.2.2.1 ∧
          BinSearchInv side.toNat bytes min_init.toNat a.1.2.2.2.1.toNat a.1.2.2.1.toNat⌝))
      _ _ _ ?_ ?_
    · iintro %a ⟨%hbytes_eq, %hglen, %hside_eq, %hlo0, %hhi0, %hbin⟩
      by_cases hcond : a.1.2.2.2.1 = a.1.2.2.1
      · simp only [hcond, ↓reduceIte]
        erw [wpPure_ret]
        imodintro; ipureintro; dsimp only
        have hlo_hi_nat : a.1.2.2.2.1.toNat = a.1.2.2.1.toNat := by omega
        have hbin_hi : BinSearchInv side.toNat bytes min_init.toNat
            a.1.2.2.1.toNat a.1.2.2.1.toNat := by
          rwa [hlo_hi_nat] at hbin
        have hexit := binSearchInv_exit hbin hlo_hi_nat
        have hspec_eq := binSearchInv_exit_eq_spec (show 1 ≤ side.toNat by omega)
          hmin_le hvalid horigin hunreach hbin_hi
        have hhi_cast : ((a.1.2.2.1.toNat : Nat) : Int) = a.1.2.2.1 := Int.toNat_of_nonneg hhi0
        have hmin_cast : ((min_init.toNat : Nat) : Int) = min_init := Int.toNat_of_nonneg hmin_nn
        refine ⟨?_, ?_, ?_, hexit.2.2.1, hexit.2.2.2⟩
        · rw [← hspec_eq, hhi_cast]
        · have := hexit.1; omega
        · have := hexit.2.1; omega
      · simp only [hcond, ↓reduceIte]
        have hlo_le_hi : a.1.2.2.2.1.toNat ≤ a.1.2.2.1.toNat := hbin.lo_le_hi
        have hlt_int : a.1.2.2.2.1 < a.1.2.2.1 := by omega
        have hlt_nat : a.1.2.2.2.1.toNat < a.1.2.2.1.toNat := by omega
        iapply wpPure_later_step
        wp_bind
        iapply (wpPure_catchUnwind _ _ (Aoc.IntArith.wp_div2 _ (by omega)))
        iintro %mid %hmid
        dsimp only
        have hdiv := int_div2_bounds_toNat hlo0 hlt_int
        rw [← hmid] at hdiv
        have hhi_len : a.1.2.2.1.toNat ≤ bytes.length := hbin.hi_le_len
        have hmid_le_len : mid.toNat ≤ bytes.length := by omega
        have horig_mid : blocked bytes mid.toNat 0 0 = false :=
          blocked_false_mono hmid_le_len horigin
        iapply wpPure_later_step
        have hbfs_call : bfs (a.1.2.2.2.2.2.1, a.1.2.1, mid, a.1.1) =
            bfs (side, a.1.2.1, mid, bytes) := by
          rw [hside_eq, hbytes_eq]
        erw [hbfs_call]
        iapply (wpPure_bind (wp_bfs side a.1.2.1 mid bytes hside hglen
          hdiv.1 hmid_le_len hvalid horig_mid))
        iintro %r_bfs ⟨⟨_, %hres_inr, %hres_inl⟩, Hback_g⟩
        rcases r_bfs with ⟨res, back_g⟩
        iapply wpPure_bind_back_prop $$ [Hback_g]
        · iexact Hback_g
        iintro %g' %hg'_len
        cases res with
        | inl u =>
          cases u
          dsimp only
          erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          have hunr_mid := hres_inl rfl
          rw [hdiv.2.2.2] at hunr_mid
          have hstep := (binSearchInv_step_none hbin hlt_nat hunr_mid).1
          rw [← hdiv.2.2.2] at hstep
          exact ⟨hbytes_eq, hg'_len, hside_eq, hlo0, hdiv.1, hstep⟩
        | inr steps =>
          dsimp only
          erw [wpPure_ret]
          imodintro; inext; ipureintro; dsimp only
          have hsd_mid := (hres_inr steps rfl).2.2
          rw [hdiv.2.2.2] at hsd_mid
          have hstep := (binSearchInv_step_shortest hbin hlt_nat hsd_mid).1
          have hmid1_toNat : (mid + 1).toNat = (a.1.2.2.2.1.toNat + a.1.2.2.1.toNat) / 2 + 1 := by
            omega
          rw [← hmid1_toNat] at hstep
          exact ⟨hbytes_eq, hg'_len, hside_eq, by omega, hhi0, hstep⟩
    · ipureintro; dsimp only
      refine ⟨rfl, hg0_len, rfl, hmin_nn, by omega, ?_⟩
      simpa using binSearchInv_init hmin_le hunreach

/-- Global cutoff corollary for `first_blocking` when `min_init = 0` or `min_init - 1` is reachable. -/
theorem wp_first_blocking_full_cutoff (side : Int) (bytes : List Coord) (min_init : Int)
    (hside : 1 ≤ side)
    (hmin_nn : 0 ≤ min_init)
    (hmin_le : min_init.toNat ≤ bytes.length)
    (hvalid : ValidBytes side.toNat bytes)
    (horigin : blocked bytes bytes.length 0 0 = false)
    (hunreach : Unreachable side.toNat (blocked bytes bytes.length)
      (side.toNat - 1) (side.toNat - 1))
    (hmin_ok : min_init.toNat = 0 ∨
      ∃ d, ReachableIn side.toNat (blocked bytes (min_init.toNat - 1))
        (side.toNat - 1) (side.toNat - 1) d) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (first_blocking (side, bytes, min_init))
      (fun r =>
        iprop(⌜r = (firstBlockingSpec side.toNat bytes min_init.toNat : Int) ∧
          1 ≤ r ∧ min_init ≤ r ∧ r ≤ (bytes.length : Int) ∧
          Unreachable side.toNat (blocked bytes r.toNat)
            (side.toNat - 1) (side.toNat - 1) ∧
          (∀ j < r.toNat, ∃ d, ReachableIn side.toNat (blocked bytes j)
            (side.toNat - 1) (side.toNat - 1) d) ∧
          (∀ j, r.toNat ≤ j → Unreachable side.toNat (blocked bytes j)
            (side.toNat - 1) (side.toNat - 1))⌝)) := by
  iapply (wpWith_wand (Φ₁ := fun r =>
    iprop(⌜r = (firstBlockingSpec side.toNat bytes min_init.toNat : Int) ∧
      min_init ≤ r ∧ r ≤ (bytes.length : Int) ∧
      Unreachable side.toNat (blocked bytes r.toNat) (side.toNat - 1) (side.toNat - 1) ∧
      (min_init.toNat < r.toNat →
        ∃ d, ReachableIn side.toNat (blocked bytes (r.toNat - 1))
          (side.toNat - 1) (side.toNat - 1) d)⌝)))
  · iintro %r ⟨%hr_eq, %hmin_r, %hr_le, _, _⟩
    ipureintro
    have hfc := firstBlockingSpec_full_cutoff (show 1 ≤ side.toNat by omega)
      hmin_le hvalid horigin hunreach hmin_ok
    have hr_toNat : r.toNat = firstBlockingSpec side.toNat bytes min_init.toNat := by
      rw [hr_eq]; exact Int.toNat_natCast _
    refine ⟨hr_eq, ?_, hmin_r, hr_le, ?_, ?_, ?_⟩
    · have := hfc.1; omega
    · rw [hr_toNat]; exact hfc.2.2.2.1
    · rw [hr_toNat]; exact hfc.2.2.2.2.2.1
    · rw [hr_toNat]; exact hfc.2.2.2.2.2.2
  · exact wp_first_blocking side bytes min_init hside hmin_nn hmin_le hvalid horigin hunreach

/-- Full `71×71` AoC grid specialization of `wp_first_blocking`. -/
theorem wp_first_blocking_71 (bytes : List Coord) (min_init : Int)
    (hmin_nn : 0 ≤ min_init)
    (hmin_le : min_init.toNat ≤ bytes.length)
    (hvalid : ValidBytes 71 bytes)
    (horigin : blocked bytes bytes.length 0 0 = false)
    (hunreach : Unreachable 71 (blocked bytes bytes.length) 70 70) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (first_blocking_71 (bytes, min_init))
      (fun r =>
        iprop(⌜r = (firstBlockingSpec 71 bytes min_init.toNat : Int) ∧
          min_init ≤ r ∧ r ≤ (bytes.length : Int) ∧
          Unreachable 71 (blocked bytes r.toNat) 70 70 ∧
          (min_init.toNat < r.toNat →
            ∃ d, ReachableIn 71 (blocked bytes (r.toNat - 1)) 70 70 d)⌝)) := by
  delta first_blocking_71
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  apply wpPure_later_intro
  erw [ITree.bind_ret_right]
  exact wp_first_blocking 71 bytes min_init (by omega) hmin_nn hmin_le hvalid horigin hunreach

theorem wp_fill_example_bytes :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (fill_example_bytes [])
      (fun (_, back) =>
        iprop(∀ u : Unit, ITree.Iris.wpPure ⊤ (back u)
          (fun bytes' => iprop(⌜bytes' = exampleBytes2024Day18⌝)))) := by
  delta fill_example_bytes
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, byteVecPushFn]
  iterate 25 (iapply wpPure_later_step; erw [ITree.bind_ret, ITree.bind_ret])
  erw [wpPure_ret]
  imodintro
  iintro %_
  erw [wpPure_ret]
  imodintro
  ipureintro
  rfl

theorem wp_main :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  delta main
  dsimp only [LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  iapply wpPure_later_step
  dsimp only [byteVecNewFn]
  erw [ITree.bind_ret]
  iapply wpPure_later_step
  iapply (wpPure_bind wp_fill_example_bytes)
  iintro %r_feb Hback_b
  rcases r_feb with ⟨_, back_b⟩
  iapply wpPure_bind_back_prop $$ [Hback_b]
  · iexact Hback_b
  iintro %b0 %hb0
  subst hb0
  iapply wpPure_later_step
  iapply (wpPure_bind (wp_alloc_false_grid 49))
  iintro %g0 %hg0
  iapply wpPure_later_step
  have hg0_len : g0.length = (7 : Int).toNat * (7 : Int).toNat := by
    rw [hg0, List.length_replicate]; rfl
  have horig12 : blocked exampleBytes2024Day18 (12 : Int).toNat 0 0 = false :=
    blocked_false_mono (k₂ := 25) (by decide) exampleBytes2024Day18_origin_unblocked
  iapply (wpPure_bind (wp_bfs 7 g0 12 exampleBytes2024Day18
    (by omega) hg0_len (by omega) (by decide) exampleBytes2024Day18_valid horig12))
  iintro %r_bfs ⟨⟨%hres_eq, _, _⟩, Hback_g⟩
  rcases r_bfs with ⟨res, back_g⟩
  have hres22 : res = .inr 22 :=
    hres_eq.trans bfsSpec_example_12
  rw [hres22]
  dsimp only
  simp only [↓reduceIte]
  iapply wpPure_later_step
  iapply (wpPure_bind (wp_first_blocking 7 exampleBytes2024Day18 12
    (by omega) (by omega) (by decide) exampleBytes2024Day18_valid
    exampleBytes2024Day18_origin_unblocked unreachable_example_25))
  iintro %p2 ⟨%hp2_eq, _, _, _, _⟩
  have hp2_21 : p2 = 21 :=
    hp2_eq.trans (by
      rw [show (7 : Int).toNat = 7 from rfl, show (12 : Int).toNat = 12 from rfl,
        firstBlockingSpec_example_12]
      rfl)
  rw [hp2_21]
  simp only [↓reduceIte]
  iapply wpPure_later_step
  have hidx20 : byteVecIndexFn (exampleBytes2024Day18, (21 : Int) - 1) = .ret (6, 1) := by
    rw [byteVecIndexFn_ok (by omega) (by decide)]
    exact congrArg ITree.ret exampleBytes2024Day18_get20
  erw [hidx20, LeanDev.ITree.catchUnwind_ret, ITree.bind_ret]
  dsimp only
  simp only [↓reduceIte]
  iapply wpPure_bind_back_prop $$ [Hback_g]
  · iexact Hback_g
  iintro %g1 _
  iapply wpPure_later_step
  dsimp only [gridVecFreeFn]
  erw [ITree.bind_ret]
  iapply wpPure_later_step
  dsimp only [byteVecFreeFn]
  erw [ITree.bind_ret, wpPure_ret]
  imodintro; ipureintro; trivial

end WPSpecs

/-! ## Section 4: Program Linking & End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("alloc_false_grid", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl) alloc_false_grid),
      ("fill_false_grid", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fillFalseGridDecl) fill_false_grid),
      ("dir_delta", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl dirDeltaDecl) dir_delta),
      ("mark_obstacles", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl markObstaclesDecl) mark_obstacles),
      ("explore_one_dir", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl exploreOneDirDecl) explore_one_dir),
      ("explore_neighbors", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl) explore_neighbors),
      ("bfs_loop", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsLoopDecl) bfs_loop),
      ("bfs", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsDecl) bfs),
      ("bfs_71", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfs71Decl) bfs_71),
      ("first_blocking", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl firstBlockingDecl) first_blocking),
      ("first_blocking_71", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl firstBlocking71Decl) first_blocking_71),
      ("fill_example_bytes", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl) fill_example_bytes),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    Aoc.IntArith.intArithDecls_fnEnv

def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv
    adtEnv := fun {_ _ _} => VecDequeLib.vecAndDequeAdtEnv
    adtEnv_wf := fun {_ _ _} => VecDequeLib.vecAndDequeAdtEnv_wf }

private theorem linkedProg_toSymbolicProg_eq :
    linkedProg.toSymbolicProg = symProg := rfl

private theorem lp_grid_vec_new :
    linkedProg.fnEnv "grid_vec_new" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf .bool "grid_vec_new").toSymbolicStub gridVecNewFn) := by
  change some (VecLib.vecNewExternOf .bool "grid_vec_new").fSem = _
  dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_bool_eq]

private theorem lp_grid_vec_len :
    linkedProg.fnEnv "grid_vec_len" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf .bool "grid_vec_len").toSymbolicStub gridVecLenFn) := by
  change some (VecLib.vecLenExternOf .bool "grid_vec_len").fSem = _
  dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [vecLenFnOf_bool_eq]

private theorem lp_grid_vec_push :
    linkedProg.fnEnv "grid_vec_push" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf .bool "grid_vec_push").toSymbolicStub gridVecPushFn) := by
  change some (VecLib.vecPushExternOf .bool "grid_vec_push").fSem = _
  dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_bool_eq]

private theorem lp_grid_vec_index_mut :
    linkedProg.fnEnv "grid_vec_index_mut" =
      some (LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf .bool "grid_vec_index_mut").toSymbolicStub gridVecIndexMutFn) := by
  change some (VecLib.vecIndexMutExternOf .bool "grid_vec_index_mut").fSem = _
  dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]; rw [vecIndexMutFnOf_bool_eq]

private theorem lp_grid_vec_free :
    linkedProg.fnEnv "grid_vec_free" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf .bool "grid_vec_free").toSymbolicStub gridVecFreeFn) := by
  change some (VecLib.vecFreeExternOf .bool "grid_vec_free").fSem = _
  dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_bool_eq]

private theorem lp_byte_vec_new :
    linkedProg.fnEnv "byte_vec_new" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf coordTy "byte_vec_new").toSymbolicStub byteVecNewFn) := by
  change some (VecLib.vecNewExternOf coordTy "byte_vec_new").fSem = _
  dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]; rw [vecNewFnOf_coordTy_eq]

private theorem lp_byte_vec_len :
    linkedProg.fnEnv "byte_vec_len" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf coordTy "byte_vec_len").toSymbolicStub byteVecLenFn) := by
  change some (VecLib.vecLenExternOf coordTy "byte_vec_len").fSem = _
  dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]; rw [vecLenFnOf_coordTy_eq]

private theorem lp_byte_vec_push :
    linkedProg.fnEnv "byte_vec_push" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf coordTy "byte_vec_push").toSymbolicStub byteVecPushFn) := by
  change some (VecLib.vecPushExternOf coordTy "byte_vec_push").fSem = _
  dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]; rw [vecPushFnOf_coordTy_eq]

private theorem lp_byte_vec_index :
    linkedProg.fnEnv "byte_vec_index" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf coordTy "byte_vec_index").toSymbolicStub byteVecIndexFn) := by
  change some (VecLib.vecIndexExternOf coordTy "byte_vec_index").fSem = _
  dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]; rw [vecIndexFnOf_coordTy_eq]

private theorem lp_byte_vec_free :
    linkedProg.fnEnv "byte_vec_free" =
      some (LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf coordTy "byte_vec_free").toSymbolicStub byteVecFreeFn) := by
  change some (VecLib.vecFreeExternOf coordTy "byte_vec_free").fSem = _
  dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]; rw [vecFreeFnOf_coordTy_eq]

private theorem lp_node_deque_new :
    linkedProg.fnEnv "node_deque_new" =
      some (LLBCSharp.wrapFnToSem (VecDequeLib.dequeNewSigOf nodeTy "node_deque_new").toSymbolicStub nodeDequeNewFn) := by
  change some (VecDequeLib.dequeNewExternOf nodeTy "node_deque_new").fSem = _
  dsimp only [VecDequeLib.dequeNewExternOf, ExternFun.ofFnLean]; rw [dequeNewFnOf_nodeTy_eq]

private theorem lp_node_deque_push_back :
    linkedProg.fnEnv "node_deque_push_back" =
      some (LLBCSharp.wrapFnToSem (VecDequeLib.dequePushBackSigOf nodeTy "node_deque_push_back").toSymbolicStub nodeDequePushBackFn) := by
  change some (VecDequeLib.dequePushBackExternOf nodeTy "node_deque_push_back").fSem = _
  dsimp only [VecDequeLib.dequePushBackExternOf, ExternFun.ofFnLean]; rw [dequePushBackFnOf_nodeTy_eq]

private theorem lp_node_deque_pop_front :
    linkedProg.fnEnv "node_deque_pop_front" =
      some (LLBCSharp.wrapFnToSem (VecDequeLib.dequePopFrontSigOf nodeTy "node_deque_pop_front").toSymbolicStub nodeDequePopFrontFn) := by
  change some (VecDequeLib.dequePopFrontExternOf nodeTy "node_deque_pop_front").fSem = _
  dsimp only [VecDequeLib.dequePopFrontExternOf, ExternFun.ofFnLean]; rw [dequePopFrontFnOf_nodeTy_eq]

private theorem lp_node_deque_free :
    linkedProg.fnEnv "node_deque_free" =
      some (LLBCSharp.wrapFnToSem (VecDequeLib.dequeFreeSigOf nodeTy "node_deque_free").toSymbolicStub nodeDequeFreeFn) := by
  change some (VecDequeLib.dequeFreeExternOf nodeTy "node_deque_free").fSem = _
  dsimp only [VecDequeLib.dequeFreeExternOf, ExternFun.ofFnLean]; rw [dequeFreeFnOf_nodeTy_eq]

theorem allocFalseGrid_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl) alloc_false_grid) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl allocFalseGridDecl).body.calledFuns,
      f = "grid_vec_new" ∨ f = "grid_vec_push" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    alloc_false_grid_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl
  · exact lp_grid_vec_new
  · exact lp_grid_vec_push

theorem fillFalseGrid_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl fillFalseGridDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fillFalseGridDecl) fill_false_grid) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fillFalseGridDecl).body.calledFuns,
      f = "grid_vec_len" ∨ f = "grid_vec_index_mut" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    fill_false_grid_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl
  · exact lp_grid_vec_len
  · exact lp_grid_vec_index_mut

theorem dirDelta_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl dirDeltaDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl dirDeltaDecl) dir_delta) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : (LLBCSharp.toSymbolicFunDecl dirDeltaDecl).body.calledFuns = [] := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun _ hmem => by rw [hc] at hmem; cases hmem)
    (fun _ hmem => by rw [hc] at hmem; cases hmem)
    dir_delta_borrow_checks.to_borrowChecksSem

theorem markObstacles_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl markObstaclesDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl markObstaclesDecl) mark_obstacles) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl markObstaclesDecl).body.calledFuns,
      f = "byte_vec_index" ∨ f = "grid_vec_index_mut" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    mark_obstacles_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl
  · exact lp_byte_vec_index
  · exact lp_grid_vec_index_mut

theorem exploreOneDir_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl exploreOneDirDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl exploreOneDirDecl) explore_one_dir) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl exploreOneDirDecl).body.calledFuns,
      f = "dir_delta" ∨ f = "grid_vec_index_mut" ∨ f = "node_deque_push_back" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    explore_one_dir_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl | rfl
  · rfl
  · exact lp_grid_vec_index_mut
  · exact lp_node_deque_push_back

theorem exploreNeighbors_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl) explore_neighbors) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl exploreNeighborsDecl).body.calledFuns,
      f = "explore_one_dir" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rw [hc fn hmem]; rfl)
    (fun fn hmem => by rw [hc fn hmem]; rfl)
    explore_neighbors_borrow_checks.to_borrowChecksSem

theorem bfsLoop_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bfsLoopDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsLoopDecl) bfs_loop) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bfsLoopDecl).body.calledFuns,
      f = "node_deque_pop_front" ∨ f = "explore_neighbors" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    bfs_loop_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl
  · exact lp_node_deque_pop_front
  · rfl

theorem bfs_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bfsDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfsDecl) bfs) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bfsDecl).body.calledFuns,
      f = "fill_false_grid" ∨ f = "mark_obstacles" ∨ f = "bfs_loop" ∨
      f = "node_deque_new" ∨ f = "node_deque_push_back" ∨
      f = "node_deque_free" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    bfs_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact lp_node_deque_new
  · exact lp_node_deque_push_back
  · exact lp_node_deque_free

theorem bfs71_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bfs71Decl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bfs71Decl) bfs_71) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl bfs71Decl).body.calledFuns,
      f = "bfs" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl; rfl)
    (fun fn hmem => by rcases hc fn hmem with rfl; rfl)
    bfs_71_borrow_checks.to_borrowChecksSem

theorem firstBlocking_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl firstBlockingDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl firstBlockingDecl) first_blocking) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl firstBlockingDecl).body.calledFuns,
      f = "alloc_false_grid" ∨ f = "byte_vec_len" ∨ f = "div2" ∨
      f = "bfs" ∨ f = "grid_vec_free" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    first_blocking_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact lp_byte_vec_len
  · rfl
  · rfl
  · exact lp_grid_vec_free

theorem firstBlocking71_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl firstBlocking71Decl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl firstBlocking71Decl) first_blocking_71) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl firstBlocking71Decl).body.calledFuns,
      f = "first_blocking" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl; rfl)
    (fun fn hmem => by rcases hc fn hmem with rfl; rfl)
    first_blocking_71_borrow_checks.to_borrowChecksSem

theorem fillExampleBytes_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl) fill_example_bytes) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl fillExampleBytesDecl).body.calledFuns,
      f = "byte_vec_push" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rw [hc fn hmem]; rfl)
    (fun fn hmem => by rw [hc fn hmem]; exact lp_byte_vec_push)
    fill_example_bytes_borrow_checks.to_borrowChecksSem

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  rw [linkedProg_toSymbolicProg_eq]
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      f = "byte_vec_new" ∨ f = "fill_example_bytes" ∨ f = "alloc_false_grid" ∨ f = "bfs" ∨
      f = "first_blocking" ∨ f = "byte_vec_index" ∨ f = "grid_vec_free" ∨
      f = "byte_vec_free" := by decide
  refine Aoc.IntArith.borrowChecksSem_congr_prog_fnEnv
    (fun fn hmem => by rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun fn hmem => ?_)
    main_borrow_checks.to_borrowChecksSem
  rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lp_byte_vec_new
  · rfl
  · rfl
  · rfl
  · rfl
  · exact lp_byte_vec_index
  · exact lp_grid_vec_free
  · exact lp_byte_vec_free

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
      (by
        intro fn hfn
        simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
          _root_.or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by
        intro fn hfn
        simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
          _root_.or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (LLBCSharp.toSymbolicFunDecl fd) (List.mem_map_of_mem hlib)
  · exact ⟨_, rfl, allocFalseGrid_borrowChecksSem⟩
  · exact ⟨_, rfl, fillFalseGrid_borrowChecksSem⟩
  · exact ⟨_, rfl, dirDelta_borrowChecksSem⟩
  · exact ⟨_, rfl, markObstacles_borrowChecksSem⟩
  · exact ⟨_, rfl, exploreOneDir_borrowChecksSem⟩
  · exact ⟨_, rfl, exploreNeighbors_borrowChecksSem⟩
  · exact ⟨_, rfl, bfsLoop_borrowChecksSem⟩
  · exact ⟨_, rfl, bfs_borrowChecksSem⟩
  · exact ⟨_, rfl, bfs71_borrowChecksSem⟩
  · exact ⟨_, rfl, firstBlocking_borrowChecksSem⟩
  · exact ⟨_, rfl, firstBlocking71_borrowChecksSem⟩
  · exact ⟨_, rfl, fillExampleBytes_borrowChecksSem⟩
  · exact ⟨_, rfl, main_borrowChecksSem⟩

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2024 Day 18:
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` under
    `VecDequeLib.vecAndDequeAdtEnv` never panics, never gets stuck or accesses out-of-bounds
    memory across `Vec<Bool>`, `Vec<Coord>`, and `VecDeque<BfsNode>`, verifies shortest path `22`
    at `12` bytes and first blocking byte `21` / `(6, 1)` on the `7×7` AoC worked example, frees
    all dynamic allocations, and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2024_day18_adequate :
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
  · intro ef hef
    simp only [linkedProg, externFuns, VecLib.vecExternFunsOf, List.mem_append, List.mem_cons,
      List.not_mem_nil, _root_.or_false] at hef
    rcases hef with (hgrid | hbyte) | hdeque
    · rcases hgrid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_wellFormed .bool "grid_vec_new"
      · exact VecLib.vecLen_wellFormed .bool "grid_vec_len"
      · exact VecLib.vecPush_wellFormed .bool "grid_vec_push"
      · exact VecLib.vecPop_wellFormed .bool "grid_vec_pop"
      · exact VecLib.vecIndex_wellFormed .bool "grid_vec_index"
      · exact VecLib.vecIndexMut_wellFormed .bool "grid_vec_index_mut"
      · exact VecLib.vecFree_wellFormed .bool "grid_vec_free"
    · rcases hbyte with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_wellFormed coordTy "byte_vec_new"
      · exact VecLib.vecLen_wellFormed coordTy "byte_vec_len"
      · exact VecLib.vecPush_wellFormed coordTy "byte_vec_push"
      · exact VecLib.vecPop_wellFormed coordTy "byte_vec_pop"
      · exact VecLib.vecIndex_wellFormed coordTy "byte_vec_index"
      · exact VecLib.vecIndexMut_wellFormed coordTy "byte_vec_index_mut"
      · exact VecLib.vecFree_wellFormed coordTy "byte_vec_free"
    · rcases hdeque with rfl | rfl | rfl | rfl
      · exact VecDequeLib.dequeNew_wellFormed nodeTy "node_deque_new"
      · exact VecDequeLib.dequePushBack_wellFormed nodeTy "node_deque_push_back"
      · exact VecDequeLib.dequePopFront_wellFormed nodeTy "node_deque_pop_front"
      · exact VecDequeLib.dequeFree_wellFormed nodeTy "node_deque_free"
  · intro _ ef hef
    simp only [linkedProg, externFuns, VecLib.vecExternFunsOf, List.mem_append, List.mem_cons,
      List.not_mem_nil, _root_.or_false] at hef
    rcases hef with (hgrid | hbyte) | hdeque
    · rcases hgrid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound .bool validVecElem_bool
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
    · rcases hbyte with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VecLib.vecNew_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecLen_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPush_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecPop_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndex_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecIndexMut_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
      · exact VecLib.vecFree_externFnBodySound coordTy validVecElem_coordTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecAdtEnv rfl
    · rcases hdeque with rfl | rfl | rfl | rfl
      · exact VecDequeLib.dequeNew_externFnBodySound nodeTy validVecElem_nodeTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequePushBack_externFnBodySound nodeTy validVecElem_nodeTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequePopFront_externFnBodySound nodeTy validVecElem_nodeTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl
      · exact VecDequeLib.dequeFree_externFnBodySound nodeTy validVecElem_nodeTy
          VecDequeLib.vecAndDequeAdtEnv_hasVecDequeAdtEnv rfl

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def aoc2024Day18Decls : LLBC.Prog :=
  [allocFalseGridDecl, fillFalseGridDecl, dirDeltaDecl,
   markObstaclesDecl, exploreOneDirDecl, exploreNeighborsDecl, bfsLoopDecl, bfsDecl, bfs71Decl,
   firstBlockingDecl, firstBlocking71Decl, fillExampleBytesDecl, mainDecl]

def example_aoc2024_day18 : IO Unit := do
  IO.println "=== aoc_2024_day18 ==="
  let externStr := "\n".intercalate (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{aoc2024Day18Decls.toStr}\n"
  let p1 := bfsSpec 7 12 exampleBytes2024Day18
  let p2 := firstBlockingSpec 7 exampleBytes2024Day18 12
  let c := exampleBytes2024Day18[p2 - 1]!
  IO.println s!"Worked example (7x7, 12 bytes): Part 1 = {repr p1}, Part 2 cutoff = {p2} -> ({c.1}, {c.2})"

end LeanDev.LLBC.Aoc2024Day18
