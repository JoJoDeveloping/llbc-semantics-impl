/-
  Leaf Cell, Address, Literal, and Flat Value (`PLVal := List Cell`) definitions for `PL` (`LeanDev.PL`).
  Kept free of `LeanDev.LLBC.*` dependencies so `LLBC.Syntax` can store `PL.PLVal` without cyclic imports.
-/

namespace LeanDev.PL

/-- Memory block identifier (`bi ∈ BlockId`). -/
abbrev BlockId := Nat

/-- Word offset within a memory block (`offset ∈ Nat`, Figure 25 of arXiv:2404.02680). -/
abbrev Offset := Nat

/-- Concrete memory address `(bi, offset)` (`addr ∈ Addr`, Figure 25 of arXiv:2404.02680). -/
structure Addr where
  blockId : BlockId
  offset : Offset := 0
  deriving DecidableEq, Repr, Inhabited

namespace Addr

/-- Advance an address by `k` cells within the same block (`(bi, n) + k = (bi, n + k)`). -/
def shift (a : Addr) (k : Nat) : Addr :=
  { a with offset := a.offset + k }

@[simp] theorem shift_blockId (a : Addr) (k : Nat) : (a.shift k).blockId = a.blockId := rfl
@[simp] theorem shift_offset (a : Addr) (k : Nat) : (a.shift k).offset = a.offset + k := rfl
@[simp] theorem shift_zero (a : Addr) : a.shift 0 = a := by cases a; simp [shift]

theorem shift_shift (a : Addr) (k₁ k₂ : Nat) :
    (a.shift k₁).shift k₂ = a.shift (k₁ + k₂) := by
  cases a; simp [shift, Nat.add_assoc]

end Addr

/-- Literal constants (`() | n`). Booleans are represented as integers (`0` for `false`, `1` for `true`). -/
inductive Lit where
  | int (n : Int)
  | unit
  deriving DecidableEq, Repr, Inhabited

/-! ## `PL` Cells, Flat Cell Arrays (`PLVal := List Cell`), and Slices -/

/-- Atomic memory cell in `PL` (`cell ∈ Cell`, Figure 25 of arXiv:2404.02680):
    either a literal constant (including boolean sum tags `Cell.false` for `Left`/`0` and `Cell.true` for `Right`/`1`),
    a concrete pointer address `ptr addr`, or uninitialized/poison `bot` (`⊥`). -/
inductive Cell where
  | lit (l : Lit)
  | ptr (addr : Addr)
  | bot
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Cell.true : Cell := .lit (.int 1)
@[match_pattern] abbrev Cell.false : Cell := .lit (.int 0)

/-- Runtime values and memory blocks in `PL` are flat cell arrays (`v⃗ : List Cell`, Figure 25). -/
abbrev PLVal := List Cell

@[match_pattern] abbrev PLVal.unit : PLVal := [.lit .unit]
@[match_pattern] abbrev PLVal.int (n : Int) : PLVal := [.lit (.int n)]

namespace Cell

end Cell

namespace PLVal

/-! ### Flat Array Slice Operations (`takeExact`, `getSlice`, `replacePrefix`, `setSlice`) -/

/-- Extract a prefix of exact length `sz` from `xs` (`none` if `xs.length < sz`). -/
def takeExact (xs : List Cell) (sz : Nat) : Option PLVal :=
  match sz with
  | 0 => some []
  | sz + 1 =>
    match xs with
    | [] => none
    | x :: xs => (takeExact xs sz).map (x :: ·)
termination_by structural sz

/-- Read a slice of length `sz` starting at offset `off` from `xs`. -/
def getSlice (xs : List Cell) (off sz : Nat) : Option PLVal :=
  match off with
  | 0 => takeExact xs sz
  | off + 1 =>
    match xs with
    | [] => none
    | _ :: xs => getSlice xs off sz
termination_by structural off

/-- Replace a prefix of length `w.length` in `xs` with `w` (`none` if `xs.length < w.length`). -/
def replacePrefix (xs w : List Cell) : Option PLVal :=
  match w with
  | [] => some xs
  | c :: w =>
    match xs with
    | [] => none
    | _ :: xs => (replacePrefix xs w).map (c :: ·)
termination_by structural w

/-- Write `w` at offset `off` in `xs`, replacing `w.length` cells. -/
def setSlice (xs : List Cell) (off : Nat) (w : List Cell) : Option PLVal :=
  match off with
  | 0 => replacePrefix xs w
  | off + 1 =>
    match xs with
    | [] => none
    | x :: xs => (setSlice xs off w).map (x :: ·)
termination_by structural off

@[simp] theorem getSlice_zero (xs : List Cell) (sz : Nat) : getSlice xs 0 sz = takeExact xs sz := rfl
@[simp] theorem getSlice_cons_succ (c : Cell) (xs : List Cell) (off sz : Nat) :
    getSlice (c :: xs) (off + 1) sz = getSlice xs off sz := rfl
@[simp] theorem setSlice_zero (xs w : List Cell) : setSlice xs 0 w = replacePrefix xs w := rfl
@[simp] theorem setSlice_cons_succ (c : Cell) (xs : List Cell) (off : Nat) (w : List Cell) :
    setSlice (c :: xs) (off + 1) w = (setSlice xs off w).map (c :: ·) := rfl

theorem takeExact_self (v : List Cell) :
    takeExact v v.length = some v := by
  induction v <;> simp_all [takeExact]

@[simp]
theorem getSlice_zero_self (v : List Cell) :
    getSlice v 0 v.length = some v :=
  takeExact_self v

end PLVal

end LeanDev.PL
