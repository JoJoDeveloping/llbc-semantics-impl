/-
  Syntax, Values, and Flat-Array Memory Model for the Pointer Language (`PL`)
  (Section 3.3 and Appendix B, Figures 25–26 & 34 of arXiv:2404.02680).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances
import LeanDev.LLBC.Syntax

namespace LeanDev.PL

/-! ## Program Syntax and Basic Identifiers -/

/-- Program variable identifier (`x ∈ Var`). -/
abbrev Var := String

/-- Scoped program variable identifier `(frame, name)`. -/
abbrev ScopedVar := LeanDev.LLBC.ScopedVar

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

/-- Places in `PL` (`p ::= x | *p | p + offset`). -/
inductive Place where
  | var (x : Var)
  | deref (p : Place)
  | proj (p : Place) (offset : Offset)
  deriving DecidableEq, Repr, Inhabited

/-- Literal constants (`() | n`). Booleans are represented as integers (`0` for `false`, `1` for `true`). -/
inductive Lit where
  | int (n : Int)
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- Operands (`op ::= copy p [sz] | true | false | () | n | Left op [sz₁] | Right op [sz₀] | (op₀, op₁)`).
    `copy` carries the slice size `sz` to read.
    `left` and `right` carry the sibling branch payload size (`sz₁` and `sz₀`, respectively) so that the
    resulting sum value can be padded with `.bot` cells to `1 + max payload_sz sibling_sz`. -/
inductive Operand where
  | copy (p : Place) (sz : Nat := 1)
  | lit (l : Lit)
  | left (op : Operand) (sz₁ : Nat := 1)
  | right (op : Operand) (sz₀ : Nat := 1)
  | pair (op₀ op₁ : Operand)
  deriving DecidableEq, Repr, Inhabited

/-- Unary operators (`uop ::= - | ¬`). -/
inductive UnOp where
  | neg
  | not
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators (`bop ::= + | - | × | ≤ | =`). -/
inductive BinOp where
  | add
  | sub
  | mul
  | le
  | eq
  deriving DecidableEq, Repr, Inhabited

/-- Assignable rvalues in `PL` (`rv ::= op | uop op | op₀ bop op₁ | &raw p`). -/
inductive Rval where
  | op (o : Operand)
  | unop (uop : UnOp) (o : Operand)
  | binop (bop : BinOp) (o₀ o₁ : Operand)
  | rawPtr (p : Place)
  deriving DecidableEq, Repr, Inhabited

/-- Function identifier (`f ∈ FunName`). -/
abbrev FunName := String

/-- Statements in `PL` (Figures 29–30 of arXiv:2404.02680). -/
inductive Stmt where
  | skip
  | seq (s₀ s₁ : Stmt)
  | assign (p : Place) (rv : Rval)
  | ite (cond : Operand) (s₀ s₁ : Stmt)
  | output (p : Place)
  | ret
  | panic
  | loop (s : Stmt)
  | brk (i : Nat)
  | cont (i : Nat)
  | call (dest : Place) (fnName : FunName) (args : List Operand)
  | alloc (dest : Place) (sz : Nat)
  | allocDyn (dest : Place) (sz : Operand)
  | free (ptr : Operand)
  deriving DecidableEq, Repr, Inhabited

/-- Top-level function declaration in `PL`. -/
structure FunDecl where
  name : FunName
  params : List Var
  locals : List (Var × Nat)
  retVar : Var
  retSz : Nat := 1
  body : Stmt
  deriving DecidableEq, Repr, Inhabited

/-- A `PL` program is a list of function declarations (`Prog`). -/
abbrev Prog := List FunDecl

/-- Look up a function declaration by name in a `PL` program. -/
def Prog.findFun? (prog : Prog) (f : FunName) : Option FunDecl :=
  prog.find? (fun d => d.name == f)

/-- Statement evaluation outcomes (`r ::= () | return | panic | break i | continue i`). -/
inductive Outcome where
  | unit
  | ret
  | panic
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## `PL` Cells, Flat Cell Arrays (`PLVal := List Cell`), Slices, and Refinement (`≤`) -/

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

/-! ## `PL` Memory State (`env` and `mem`) -/

/-- Finite map container from `ScopedVar` to `V`. -/
abbrev EnvF := fun V => Std.ExtTreeMap ScopedVar V compare

/-- Finite map container from `BlockId` to `V`. -/
abbrev MemF := fun V => Std.ExtTreeMap BlockId V compare

/-- Environment mapping scoped variables to block identifiers (`env : ScopedVar ⇀_fin BlockId`). -/
abbrev Env := EnvF BlockId

/-- Memory mapping block identifiers to flat cell arrays (`mem : BlockId ⇀_fin List Cell`). -/
abbrev Mem := MemF PLVal

/-- Runtime state in `PL` (`Ω = (env, mem)`, Figure 25 of arXiv:2404.02680). -/
structure State where
  env : Env
  mem : Mem

namespace State

/-- Look up the flat cell array stored at block `bi` in `Ω.mem`. -/
def getMem? (Ω : State) (bi : BlockId) : Option PLVal :=
  Iris.Std.PartialMap.get? (M := MemF) Ω.mem bi

/-- Update the flat cell array stored at block `bi` in `Ω.mem`. -/
def setMem (Ω : State) (bi : BlockId) (v : PLVal) : State :=
  { Ω with mem := Iris.Std.PartialMap.insert (M := MemF) Ω.mem bi v }

/-- Remove block `bi` from `Ω.mem`. -/
def eraseMem (Ω : State) (bi : BlockId) : State :=
  { Ω with mem := Iris.Std.PartialMap.delete (M := MemF) Ω.mem bi }

@[simp]
theorem getMem?_setMem (Ω : State) (bi bi' : BlockId) (v : PLVal) :
    (Ω.setMem bi v).getMem? bi' = if bi' == bi then some v else Ω.getMem? bi' := by
  change Iris.Std.PartialMap.get? (M := MemF) (Iris.Std.PartialMap.insert (M := MemF) Ω.mem bi v) bi' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := MemF)]
  by_cases h : bi = bi'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), State.getMem?]

@[simp]
theorem getMem?_eraseMem (Ω : State) (bi bi' : BlockId) :
    (Ω.eraseMem bi).getMem? bi' = if bi' == bi then none else Ω.getMem? bi' := by
  change Iris.Std.PartialMap.get? (M := MemF) (Iris.Std.PartialMap.delete (M := MemF) Ω.mem bi) bi' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := MemF)]
  by_cases h : bi = bi'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), State.getMem?]

/-! ### Deterministic Fresh Block Allocation -/

private def listMaxBlock : List (BlockId × PLVal) → BlockId
  | [] => 0
  | (bi, _) :: xs => max (bi + 1) (listMaxBlock xs)

private theorem block_lt_listMaxBlock {xs : List (BlockId × PLVal)} {bi : BlockId} {v : PLVal}
    (hmem : (bi, v) ∈ xs) :
    bi < listMaxBlock xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self bi) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)

/-- Deterministic fresh block identifier for state `Ω`. -/
def freshBlock (Ω : State) : BlockId :=
  listMaxBlock (Iris.Std.FiniteMap.toList (M := MemF) Ω.mem)

/-- `Ω.freshBlock` is always unbound in `Ω.mem`. -/
theorem getMem?_freshBlock (Ω : State) :
    Ω.getMem? Ω.freshBlock = none := by
  cases h : Ω.getMem? Ω.freshBlock with
  | none => rfl
  | some v =>
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := MemF) (m := Ω.mem) (k := Ω.freshBlock) (v := v)).mpr h
    exact False.elim (Nat.lt_irrefl _ (block_lt_listMaxBlock hmem))

/-! ### Stack Frame Shifting (`State.shiftFrame`, `pushFrame`, `popFrame`) -/

end State

end LeanDev.PL
