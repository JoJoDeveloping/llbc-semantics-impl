/-
  Syntax, Values, and Flat-Array Memory Model for the Pointer Language (`PL`)
  (Section 3.3 and Appendix B, Figures 25–26 & 34 of arXiv:2404.02680).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances
import LeanDev.PL.Cell
import LeanDev.LLBC.Syntax

namespace LeanDev.PL

/-! ## Program Syntax and Basic Identifiers -/

/-- Program variable identifier (`x ∈ Var`). -/
abbrev Var := String

/-- Scoped program variable identifier `(frame, name)`. -/
abbrev ScopedVar := LeanDev.LLBC.ScopedVar

/-- Places in `PL` (`p ::= x | *p | p + offset`). -/
inductive Place where
  | var (x : Var)
  | deref (p : Place)
  | proj (p : Place) (offset : Offset)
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
  | abort
  | loop (s : Stmt)
  | brk (i : Nat)
  | cont (i : Nat)
  | callUnwind (dest : Place) (fnName : FunName) (args : List Operand) (onUnwind : Stmt)
  | alloc (dest : Place) (sz : Nat)
  | allocDyn (dest : Place) (sz : Operand)
  | free (ptr : Operand)
  | atomicLoad (dest : Place) (ptr : Operand)
  | atomicStore (ptr : Operand) (val : Operand)
  | cas (dest : Place) (ptr : Operand) (expected : Operand) (desired : Operand)
  | fork (fnName : FunName) (args : List Operand) (chan : Option Operand := none)
  deriving DecidableEq, Repr, Inhabited

/-- Alias for unwinding panic (`UnwindResume`). -/
@[match_pattern] abbrev Stmt.unwind : Stmt := .panic

/-- Function call statement with an explicit unwind-edge statement defaulting to `.panic`. -/
@[match_pattern] abbrev Stmt.call (dest : Place) (fnName : FunName) (args : List Operand)
    (onUnwind : Stmt := .panic) : Stmt :=
  .callUnwind dest fnName args onUnwind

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

/-- Statement evaluation outcomes (`r ::= () | return | panic | abort | break i | continue i`). -/
inductive Outcome where
  | unit
  | ret
  | panic
  | abort
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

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
