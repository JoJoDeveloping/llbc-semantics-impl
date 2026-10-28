/-
  Syntax, Values, and Flat-Array Memory Model for the Pointer Language (`PL`)
  (Section 3.3 and Appendix B, Figures 25–26 & 34 of arXiv:2404.02680).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances

namespace LeanDev.PL

/-! ## Program Syntax and Basic Identifiers -/

/-- Program variable identifier (`x ∈ Var`). -/
abbrev Var := String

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

@[match_pattern] abbrev Operand.true : Operand := .lit (.int 1)
@[match_pattern] abbrev Operand.false : Operand := .lit (.int 0)
@[match_pattern] abbrev Operand.unit : Operand := .lit .unit
@[match_pattern] abbrev Operand.int (n : Int) : Operand := .lit (.int n)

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

/-! ## Call-Site Variable Renaming (`shiftVar`, `renameVars`, `shiftVars`) -/

/-- Shift a program variable name `x` by prepending `k` copies of `'$'`. -/
def shiftVar (k : Nat) (x : Var) : Var :=
  match k with
  | 0 => x
  | k + 1 => String.ofList (List.replicate (k + 1) '$' ++ x.toList)

@[simp] theorem shiftVar_zero (x : Var) : shiftVar 0 x = x := rfl

@[simp] theorem shiftVar_toList (k : Nat) (x : Var) :
    (shiftVar k x).toList = List.replicate k '$' ++ x.toList := by
  cases k <;> simp [shiftVar]

@[simp] theorem shiftVar_length (k : Nat) (x : Var) :
    (shiftVar k x).toList.length = k + x.toList.length := by
  rw [shiftVar_toList, List.length_append, List.length_replicate]

theorem shiftVar_inj (k : Nat) {x y : Var} :
    shiftVar k x = shiftVar k y ↔ x = y := by
  refine ⟨fun h => String.ext_iff.mpr ?_, fun h => h ▸ rfl⟩
  simpa using congrArg String.toList h

/-- Rename program variables in a `PL.Place`. -/
def Place.renameVars (ren : Var → Var) : Place → Place
  | .var x => .var (ren x)
  | .deref p => .deref (p.renameVars ren)
  | .proj p off => .proj (p.renameVars ren) off

@[simp] theorem Place.renameVars_id (p : Place) : p.renameVars (fun x => x) = p := by
  induction p <;> simp_all [Place.renameVars]

/-- Rename program variables in a `PL.Operand`. -/
def Operand.renameVars (ren : Var → Var) : Operand → Operand
  | .copy p sz => .copy (p.renameVars ren) sz
  | .lit l => .lit l
  | .left op sz₁ => .left (op.renameVars ren) sz₁
  | .right op sz₀ => .right (op.renameVars ren) sz₀
  | .pair op₀ op₁ => .pair (op₀.renameVars ren) (op₁.renameVars ren)

@[simp] theorem Operand.renameVars_id (op : Operand) : op.renameVars (fun x => x) = op := by
  induction op <;> simp_all [Operand.renameVars]

/-- Rename program variables in a `PL.Rval`. -/
def Rval.renameVars (ren : Var → Var) : Rval → Rval
  | .op o => .op (o.renameVars ren)
  | .unop uop o => .unop uop (o.renameVars ren)
  | .binop bop o₀ o₁ => .binop bop (o₀.renameVars ren) (o₁.renameVars ren)
  | .rawPtr p => .rawPtr (p.renameVars ren)

@[simp] theorem Rval.renameVars_id (rv : Rval) : rv.renameVars (fun x => x) = rv := by
  cases rv <;> simp [Rval.renameVars]

/-- Rename program variables in a `PL.Stmt`. -/
def Stmt.renameVars (ren : Var → Var) : Stmt → Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (s₀.renameVars ren) (s₁.renameVars ren)
  | .assign p rv => .assign (p.renameVars ren) (rv.renameVars ren)
  | .ite cond s₀ s₁ => .ite (cond.renameVars ren) (s₀.renameVars ren) (s₁.renameVars ren)
  | .output p => .output (p.renameVars ren)
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (s.renameVars ren)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args =>
    .call (dest.renameVars ren) fnName (args.map (Operand.renameVars ren))

@[simp] theorem Stmt.renameVars_id (s : Stmt) : s.renameVars (fun x => x) = s := by
  induction s with
  | call _ _ args => simp only [Stmt.renameVars, Place.renameVars_id, call.injEq, true_and]; induction args <;> simp_all
  | _ => simp_all [Stmt.renameVars]

/-- Rename all declared variables (`params`, `locals`, `retVar`) and body occurrences in `fd`. -/
def FunDecl.renameVars (ren : Var → Var) (fd : FunDecl) : FunDecl :=
  { fd with
    params := fd.params.map ren
    locals := fd.locals.map (fun (x, sz) => (ren x, sz))
    retVar := ren fd.retVar
    body := fd.body.renameVars ren }

@[simp] theorem FunDecl.renameVars_id (fd : FunDecl) : fd.renameVars (fun x => x) = fd := by
  cases fd; simp [FunDecl.renameVars]

/-- Shift all variables in `fd` by `k` (identity when `k = 0`). -/
def FunDecl.shiftVars (k : Nat) (fd : FunDecl) : FunDecl :=
  match k with
  | 0 => fd
  | k + 1 => fd.renameVars (shiftVar (k + 1))

@[simp] theorem FunDecl.shiftVars_zero (fd : FunDecl) : fd.shiftVars 0 = fd := rfl

theorem FunDecl.shiftVars_eq_renameVars (k : Nat) (fd : FunDecl) :
    fd.shiftVars k = fd.renameVars (shiftVar k) := by
  cases k with | zero => exact (FunDecl.renameVars_id fd).symm | succ _ => rfl

@[simp] theorem FunDecl.shiftVars_name (k : Nat) (fd : FunDecl) : (fd.shiftVars k).name = fd.name := by cases k <;> rfl
@[simp] theorem FunDecl.shiftVars_retSz (k : Nat) (fd : FunDecl) : (fd.shiftVars k).retSz = fd.retSz := by cases k <;> rfl
theorem FunDecl.shiftVars_retVar (k : Nat) (fd : FunDecl) : (fd.shiftVars k).retVar = shiftVar k fd.retVar := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
theorem FunDecl.shiftVars_params (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params = fd.params.map (shiftVar k) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
theorem FunDecl.shiftVars_locals (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).locals = fd.locals.map (fun (x, sz) => (shiftVar k x, sz)) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
theorem FunDecl.shiftVars_body (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).body = fd.body.renameVars (shiftVar k) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl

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
@[match_pattern] abbrev Cell.unit : Cell := .lit .unit
@[match_pattern] abbrev Cell.int (n : Int) : Cell := .lit (.int n)

/-- Runtime values and memory blocks in `PL` are flat cell arrays (`v⃗ : List Cell`, Figure 25). -/
abbrev PLVal := List Cell
abbrev Val := PLVal

@[match_pattern] abbrev PLVal.true : PLVal := [.lit (.int 1)]
@[match_pattern] abbrev PLVal.false : PLVal := [.lit (.int 0)]
@[match_pattern] abbrev PLVal.unit : PLVal := [.lit .unit]
@[match_pattern] abbrev PLVal.int (n : Int) : PLVal := [.lit (.int n)]

namespace Cell

/-- Whether a `Cell` is initialized (`c ≠ .bot`). -/
def noBot : Cell → Bool
  | .bot => Bool.false
  | _ => Bool.true

/-- Refinement relation `c₁ ≤ c₂` on `PL` cells (Figure 34 of arXiv:2404.02680):
    `c₁ ≤ c₂` holds when `c₁ = c₂` or `c₂ = .bot`. -/
inductive le : Cell → Cell → Prop where
  | bot (c : Cell) : le c .bot
  | refl (c : Cell) : le c c

attribute [refl] le.refl

theorem le.trans {c₁ c₂ c₃ : Cell} (h₁ : c₁.le c₂) (h₂ : c₂.le c₃) : c₁.le c₃ := by
  cases h₂ with | bot => exact .bot c₁ | refl => exact h₁

theorem le_eq_of_ne_bot {c₁ c₂ : Cell} (hle : c₁.le c₂) (hne : c₂ ≠ .bot) : c₁ = c₂ := by
  cases hle with | bot => exact absurd rfl hne | refl => rfl

theorem le_eq_of_noBot {c₁ c₂ : Cell} (hle : c₁.le c₂) (hno : c₂.noBot = Bool.true) : c₁ = c₂ := by
  cases hle <;> simp_all [noBot]

end Cell

namespace PLVal

/-- Whether a flat cell array `v` contains no `.bot` cell. -/
def noBot (v : PLVal) : Bool :=
  v.all Cell.noBot

/-- Refinement relation `v₁ ≤ v₂` on flat cell arrays (Figure 34 of arXiv:2404.02680):
    `v₁` and `v₂` have the same length and satisfy `Cell.le` pointwise. -/
def le (v₁ v₂ : PLVal) : Prop :=
  List.Forall₂ Cell.le v₁ v₂

@[refl]
theorem le.refl (v : PLVal) : PLVal.le v v := by
  induction v with
  | nil => exact .nil
  | cons c _ ih => exact .cons (.refl c) ih

theorem le.trans {v₁ v₂ v₃ : PLVal} (h₁ : PLVal.le v₁ v₂) (h₂ : PLVal.le v₂ v₃) :
    PLVal.le v₁ v₃ := by
  induction h₁ generalizing v₃ with
  | nil => cases h₂; exact .nil
  | cons hc _ ih => cases h₂ with | cons hc₂ hcs₂ => exact .cons (hc.trans hc₂) (ih hcs₂)

theorem le.length_eq {v₁ v₂ : PLVal} (h : PLVal.le v₁ v₂) : v₁.length = v₂.length :=
  List.Forall₂.length_eq h

theorem le.append {a₁ a₂ b₁ b₂ : PLVal}
    (ha : PLVal.le a₁ a₂) (hb : PLVal.le b₁ b₂) :
    PLVal.le (a₁ ++ b₁) (a₂ ++ b₂) := by
  induction ha with
  | nil => exact hb
  | cons hc _ ih => exact .cons hc ih

theorem le_replicate_bot {v : PLVal} {n : Nat} (hlen : v.length = n) :
    PLVal.le v (List.replicate n .bot) := by
  subst hlen; induction v with
  | nil => exact .nil
  | cons c _ ih => exact .cons (.bot c) ih

theorem le_eq_of_noBot {v₁ v₂ : PLVal} (hle : PLVal.le v₁ v₂) (hno : noBot v₂ = Bool.true) :
    v₁ = v₂ := by
  induction hle with
  | nil => rfl
  | cons hc _ ih =>
    simp only [noBot, List.all_cons, Bool.and_eq_true] at hno
    rw [Cell.le_eq_of_noBot hc hno.1, ih hno.2]

theorem le_singleton_of_ne_bot {v : PLVal} {c : Cell}
    (hle : PLVal.le v [c]) (hne : c ≠ .bot) :
    v = [c] := by
  cases hle with | cons hc hnil => cases hnil; rw [Cell.le_eq_of_ne_bot hc hne]

theorem le_cons_of_ne_bot {v w : PLVal} {c : Cell}
    (hle : PLVal.le v (c :: w)) (hne : c ≠ .bot) :
    ∃ v', v = c :: v' ∧ PLVal.le v' w := by
  cases hle with | cons hc hrest => exact ⟨_, by rw [Cell.le_eq_of_ne_bot hc hne], hrest⟩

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

theorem takeExact_length {xs v : List Cell} {sz : Nat}
    (h : takeExact xs sz = some v) : v.length = sz := by
  induction sz generalizing xs v with
  | zero => cases h; rfl
  | succ sz ih =>
    cases xs with
    | nil => cases h
    | cons _ xs => obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; simp [ih h']

theorem getSlice_length {xs v : List Cell} {off sz : Nat}
    (h : getSlice xs off sz = some v) : v.length = sz := by
  induction off generalizing xs with
  | zero => exact takeExact_length h
  | succ off ih => cases xs with | nil => cases h | cons _ xs => exact ih h

theorem getSlice_one_of_cons {xs : List Cell} {off sz : Nat} {c : Cell} {rest : List Cell}
    (h : getSlice xs off sz = some (c :: rest)) :
    getSlice xs off 1 = some [c] := by
  induction off generalizing xs with
  | zero =>
    cases sz with
    | zero => cases h
    | succ sz =>
      cases xs with
      | nil => cases h
      | cons _ _ => obtain ⟨_, _, ⟨⟩⟩ := Option.map_eq_some_iff.mp h; rfl
  | succ off ih => cases xs with | nil => cases h | cons _ xs => exact ih h

theorem takeExact_le_length {xs v : List Cell} {sz : Nat}
    (h : takeExact xs sz = some v) : sz ≤ xs.length := by
  induction sz generalizing xs v with
  | zero => exact Nat.zero_le _
  | succ sz ih =>
    cases xs with
    | nil => cases h
    | cons _ xs => obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; exact Nat.succ_le_succ (ih h')

theorem getSlice_bounds {xs v : List Cell} {off sz : Nat}
    (h : getSlice xs off sz = some v) : off + sz ≤ xs.length := by
  induction off generalizing xs with
  | zero => simpa using takeExact_le_length h
  | succ off ih =>
    cases xs with
    | nil => cases h
    | cons _ xs => have := ih h; simp; omega

theorem takeExact_self (v : List Cell) :
    takeExact v v.length = some v := by
  induction v <;> simp_all [takeExact]

@[simp]
theorem getSlice_zero_self (v : List Cell) :
    getSlice v 0 v.length = some v :=
  takeExact_self v

theorem takeExact_append_left {a b : List Cell} {sz : Nat} (h : sz ≤ a.length) :
    takeExact (a ++ b) sz = takeExact a sz := by
  induction a generalizing sz <;> cases sz <;> simp_all [takeExact]

theorem getSlice_append_left {a b : List Cell} {off sz : Nat} (h : off + sz ≤ a.length) :
    getSlice (a ++ b) off sz = getSlice a off sz := by
  induction a generalizing off with
  | nil =>
    obtain ⟨rfl, rfl⟩ : off = 0 ∧ sz = 0 := by simpa using h
    rfl
  | cons _ _ ih =>
    cases off with
    | zero => exact takeExact_append_left (by simpa using h)
    | succ off => exact ih (by simp at h; omega)

theorem getSlice_append_right (a b : List Cell) (off sz : Nat) :
    getSlice (a ++ b) (a.length + off) sz = getSlice b off sz := by
  induction a <;> simp_all [Nat.succ_add]

theorem replacePrefix_self (v w : List Cell) (hlen : w.length = v.length) :
    replacePrefix v w = some w := by
  induction v generalizing w <;> cases w <;> simp_all [replacePrefix]

theorem setSlice_zero_self (v w : List Cell) (hlen : w.length = v.length) :
    setSlice v 0 w = some w :=
  replacePrefix_self v w hlen

theorem replacePrefix_length {xs w xs' : List Cell}
    (h : replacePrefix xs w = some xs') : xs'.length = xs.length := by
  induction w generalizing xs xs' with
  | nil => cases h; rfl
  | cons _ _ ih =>
    cases xs with
    | nil => cases h
    | cons _ xs => obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; simp [ih h']

theorem setSlice_length {xs w xs' : List Cell} {off : Nat}
    (h : setSlice xs off w = some xs') : xs'.length = xs.length := by
  induction off generalizing xs xs' with
  | zero => exact replacePrefix_length h
  | succ off ih =>
    cases xs with
    | nil => cases h
    | cons _ xs => obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; simp [ih h']

theorem replacePrefix_append_left {a b w : List Cell} (h : w.length ≤ a.length) :
    replacePrefix (a ++ b) w = (replacePrefix a w).map (· ++ b) := by
  induction a generalizing w with
  | nil => cases w with | nil => rfl | cons _ _ => simp at h
  | cons _ _ ih =>
    cases w with
    | nil => rfl
    | cons _ _ =>
      simp only [List.cons_append, replacePrefix, ih (Nat.le_of_succ_le_succ h), Option.map_map]
      rfl

theorem setSlice_append_left {a b w : List Cell} {off : Nat} (h : off + w.length ≤ a.length) :
    setSlice (a ++ b) off w = (setSlice a off w).map (· ++ b) := by
  induction a generalizing off with
  | nil =>
    obtain rfl : off = 0 := by simp at h; omega
    cases w with | nil => rfl | cons _ _ => simp at h
  | cons _ _ ih =>
    cases off with
    | zero => exact replacePrefix_append_left (by simpa using h)
    | succ off =>
      simp only [List.cons_append, setSlice, ih (off := off) (by simp at h; omega), Option.map_map]
      rfl

theorem setSlice_append_right (a b : List Cell) (off : Nat) (w : List Cell) :
    setSlice (a ++ b) (a.length + off) w = (setSlice b off w).map (a ++ ·) := by
  induction a with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]; cases setSlice b off w <;> rfl
  | cons _ _ ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add]
    simp only [setSlice, ih, Option.map_map]; rfl

theorem replacePrefix_isSome_of_takeExact {xs u w : List Cell} {sz : Nat}
    (htake : takeExact xs sz = some u) (hw : w.length = sz) :
    ∃ xs', replacePrefix xs w = some xs' ∧ takeExact xs' sz = some w := by
  induction sz generalizing xs u w with
  | zero => cases w with | nil => exact ⟨xs, rfl, rfl⟩ | cons _ _ => cases hw
  | succ sz ih =>
    cases xs with
    | nil => cases htake
    | cons _ xs =>
      cases w with
      | nil => cases hw
      | cons c ws =>
        obtain ⟨_, htake', rfl⟩ := Option.map_eq_some_iff.mp htake
        obtain ⟨xs', hrep, htake''⟩ := ih htake' (Nat.succ.inj hw)
        exact ⟨c :: xs', by simp [replacePrefix, hrep], by simp [takeExact, htake'']⟩

theorem setSlice_isSome_of_getSlice {xs u w : List Cell} {off sz : Nat}
    (hget : getSlice xs off sz = some u) (hw : w.length = sz) :
    ∃ xs', setSlice xs off w = some xs' ∧ getSlice xs' off sz = some w := by
  induction off generalizing xs with
  | zero => exact replacePrefix_isSome_of_takeExact hget hw
  | succ off ih =>
    cases xs with
    | nil => cases hget
    | cons x xs =>
      obtain ⟨xs', hset, hget'⟩ := ih hget
      exact ⟨x :: xs', by simp [setSlice, hset], by simp [getSlice, hget']⟩

theorem setSlice_isSome_of_bounds {xs w : List Cell} {off : Nat}
    (h : off + w.length ≤ xs.length) :
    ∃ xs', setSlice xs off w = some xs' := by
  induction off generalizing xs with
  | zero =>
    simp only [Nat.zero_add] at h
    induction w generalizing xs with
    | nil => exact ⟨xs, rfl⟩
    | cons c _ ihw =>
      cases xs with
      | nil => simp at h
      | cons _ xs =>
        obtain ⟨xs', hrep⟩ := ihw (xs := xs) (Nat.le_of_succ_le_succ h)
        exact ⟨c :: xs', by simpa [setSlice, replacePrefix] using hrep⟩
  | succ off ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨xs', hset⟩ := ih (xs := xs) (by simp at h; omega)
      exact ⟨x :: xs', by simp [setSlice, hset]⟩

theorem le_takeExact {xs₁ xs₂ u₂ : PLVal} {sz : Nat}
    (hle : PLVal.le xs₁ xs₂) (htake : takeExact xs₂ sz = some u₂) :
    ∃ u₁, takeExact xs₁ sz = some u₁ ∧ PLVal.le u₁ u₂ := by
  induction sz generalizing xs₁ xs₂ u₂ with
  | zero => cases htake; exact ⟨[], rfl, .nil⟩
  | succ sz ih =>
    cases hle with
    | nil => cases htake
    | cons hc hcs =>
      simp only [takeExact, Option.map_eq_some_iff] at htake
      obtain ⟨u₂', htake', rfl⟩ := htake
      obtain ⟨u₁', htake₁, hle'⟩ := ih hcs htake'
      exact ⟨_, by simp [takeExact, htake₁], .cons hc hle'⟩

theorem le_getSlice {xs₁ xs₂ u₂ : PLVal} {off sz : Nat}
    (hle : PLVal.le xs₁ xs₂) (hget : getSlice xs₂ off sz = some u₂) :
    ∃ u₁, getSlice xs₁ off sz = some u₁ ∧ PLVal.le u₁ u₂ := by
  induction off generalizing xs₁ xs₂ with
  | zero => exact le_takeExact hle hget
  | succ off ih => cases hle with | nil => cases hget | cons _ hcs => exact ih hcs hget

theorem le_replacePrefix {xs₁ xs₂ w₁ w₂ xs₂' : PLVal}
    (hxs : PLVal.le xs₁ xs₂) (hw : PLVal.le w₁ w₂)
    (hrep : replacePrefix xs₂ w₂ = some xs₂') :
    ∃ xs₁', replacePrefix xs₁ w₁ = some xs₁' ∧ PLVal.le xs₁' xs₂' := by
  induction hw generalizing xs₁ xs₂ xs₂' with
  | nil => cases hrep; exact ⟨xs₁, rfl, hxs⟩
  | cons hc _ ih =>
    cases hxs with
    | nil => cases hrep
    | cons _ hcxs =>
      simp only [replacePrefix, Option.map_eq_some_iff] at hrep
      obtain ⟨xs₂'', hrep', rfl⟩ := hrep
      obtain ⟨xs₁'', hrep₁, hle'⟩ := ih hcxs hrep'
      exact ⟨_, by simp [replacePrefix, hrep₁], .cons hc hle'⟩

theorem le_setSlice {xs₁ xs₂ w₁ w₂ xs₂' : PLVal} {off : Nat}
    (hxs : PLVal.le xs₁ xs₂) (hw : PLVal.le w₁ w₂)
    (hset : setSlice xs₂ off w₂ = some xs₂') :
    ∃ xs₁', setSlice xs₁ off w₁ = some xs₁' ∧ PLVal.le xs₁' xs₂' := by
  induction off generalizing xs₁ xs₂ xs₂' with
  | zero => exact le_replacePrefix hxs hw hset
  | succ off ih =>
    cases hxs with
    | nil => cases hset
    | cons hcx hcxs =>
      simp only [setSlice, Option.map_eq_some_iff] at hset
      obtain ⟨xs₂'', hset', rfl⟩ := hset
      obtain ⟨xs₁'', hset₁, hle'⟩ := ih hcxs hset'
      exact ⟨_, by simp [setSlice, hset₁], .cons hcx hle'⟩

end PLVal

/-! ## `PL` Memory State (`env` and `mem`) -/

/-- Finite map container from `Var` to `V`. -/
abbrev EnvF := fun V => Std.ExtTreeMap Var V compare

/-- Finite map container from `BlockId` to `V`. -/
abbrev MemF := fun V => Std.ExtTreeMap BlockId V compare

/-- Environment mapping variables to block identifiers (`env : Var ⇀_fin BlockId`). -/
abbrev Env := EnvF BlockId

/-- Memory mapping block identifiers to flat cell arrays (`mem : BlockId ⇀_fin List Cell`). -/
abbrev Mem := MemF PLVal

/-- Runtime state in `PL` (`Ω = (env, mem)`, Figure 25 of arXiv:2404.02680). -/
structure State where
  env : Env
  mem : Mem

namespace State

/-- Empty `PL` state. -/
def empty : State where
  env := Iris.Std.PartialMap.empty (M := EnvF)
  mem := Iris.Std.PartialMap.empty (M := MemF)

/-- Look up the block identifier of variable `x` in `Ω.env`. -/
def getEnv? (Ω : State) (x : Var) : Option BlockId :=
  Iris.Std.PartialMap.get? (M := EnvF) Ω.env x

/-- Bind variable `x` to block identifier `bi` in `Ω.env`. -/
def setEnv (Ω : State) (x : Var) (bi : BlockId) : State :=
  { Ω with env := Iris.Std.PartialMap.insert (M := EnvF) Ω.env x bi }

/-- Look up the flat cell array stored at block `bi` in `Ω.mem`. -/
def getMem? (Ω : State) (bi : BlockId) : Option PLVal :=
  Iris.Std.PartialMap.get? (M := MemF) Ω.mem bi

/-- Update the flat cell array stored at block `bi` in `Ω.mem`. -/
def setMem (Ω : State) (bi : BlockId) (v : PLVal) : State :=
  { Ω with mem := Iris.Std.PartialMap.insert (M := MemF) Ω.mem bi v }

/-- Remove variable `x` from `Ω.env`. -/
def eraseEnv (Ω : State) (x : Var) : State :=
  { Ω with env := Iris.Std.PartialMap.delete (M := EnvF) Ω.env x }

/-- Remove block `bi` from `Ω.mem`. -/
def eraseMem (Ω : State) (bi : BlockId) : State :=
  { Ω with mem := Iris.Std.PartialMap.delete (M := MemF) Ω.mem bi }

/-- Deallocate variable `x` and its block `bi` (`PL-E-PopStack`, Figure 30). -/
def deallocVar (Ω : State) (x : Var) (bi : BlockId) : State :=
  (Ω.eraseEnv x).eraseMem bi

@[ext]
theorem ext {Ω₁ Ω₂ : State}
    (henv : ∀ x, Ω₁.getEnv? x = Ω₂.getEnv? x)
    (hmem : ∀ bi, Ω₁.getMem? bi = Ω₂.getMem? bi) :
    Ω₁ = Ω₂ := by
  cases Ω₁; cases Ω₂
  congr
  · exact (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := EnvF)).mp henv
  · exact (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := MemF)).mp hmem

@[simp] theorem getEnv?_empty (x : Var) : State.empty.getEnv? x = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := EnvF) x

@[simp] theorem getMem?_empty (bi : BlockId) : State.empty.getMem? bi = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := MemF) bi

@[simp]
theorem getEnv?_setEnv (Ω : State) (x x' : Var) (bi : BlockId) :
    (Ω.setEnv x bi).getEnv? x' = if x' == x then some bi else Ω.getEnv? x' := by
  change Iris.Std.PartialMap.get? (M := EnvF) (Iris.Std.PartialMap.insert (M := EnvF) Ω.env x bi) x' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := EnvF)]
  by_cases h : x = x'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), State.getEnv?]

@[simp] theorem getMem?_setEnv (Ω : State) (x : Var) (bi bi' : BlockId) :
    (Ω.setEnv x bi).getMem? bi' = Ω.getMem? bi' := rfl

@[simp]
theorem getMem?_setMem (Ω : State) (bi bi' : BlockId) (v : PLVal) :
    (Ω.setMem bi v).getMem? bi' = if bi' == bi then some v else Ω.getMem? bi' := by
  change Iris.Std.PartialMap.get? (M := MemF) (Iris.Std.PartialMap.insert (M := MemF) Ω.mem bi v) bi' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := MemF)]
  by_cases h : bi = bi'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), State.getMem?]

@[simp] theorem getEnv?_setMem (Ω : State) (bi : BlockId) (v : PLVal) (x : Var) :
    (Ω.setMem bi v).getEnv? x = Ω.getEnv? x := rfl

@[simp]
theorem getEnv?_eraseEnv (Ω : State) (x x' : Var) :
    (Ω.eraseEnv x).getEnv? x' = if x' == x then none else Ω.getEnv? x' := by
  change Iris.Std.PartialMap.get? (M := EnvF) (Iris.Std.PartialMap.delete (M := EnvF) Ω.env x) x' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := EnvF)]
  by_cases h : x = x'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), State.getEnv?]

@[simp] theorem getMem?_eraseEnv (Ω : State) (x : Var) (bi : BlockId) :
    (Ω.eraseEnv x).getMem? bi = Ω.getMem? bi := rfl

@[simp]
theorem getMem?_eraseMem (Ω : State) (bi bi' : BlockId) :
    (Ω.eraseMem bi).getMem? bi' = if bi' == bi then none else Ω.getMem? bi' := by
  change Iris.Std.PartialMap.get? (M := MemF) (Iris.Std.PartialMap.delete (M := MemF) Ω.mem bi) bi' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := MemF)]
  by_cases h : bi = bi'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), State.getMem?]

@[simp] theorem getEnv?_eraseMem (Ω : State) (bi : BlockId) (x : Var) :
    (Ω.eraseMem bi).getEnv? x = Ω.getEnv? x := rfl

@[simp] theorem getEnv?_deallocVar (Ω : State) (x x' : Var) (bi : BlockId) :
    (Ω.deallocVar x bi).getEnv? x' = if x' == x then none else Ω.getEnv? x' := by simp [deallocVar]

@[simp] theorem getMem?_deallocVar (Ω : State) (x : Var) (bi bi' : BlockId) :
    (Ω.deallocVar x bi).getMem? bi' = if bi' == bi then none else Ω.getMem? bi' := by simp [deallocVar]

/-- Read a slice of `sz` cells at concrete address `addr = (bi, offset)` in `Ω.mem`. -/
def readSlice (Ω : State) (addr : Addr) (sz : Nat) : Option PLVal :=
  match Ω.getMem? addr.blockId with
  | some cells => PLVal.getSlice cells addr.offset sz
  | none => none

/-- Read a single cell at concrete address `addr = (bi, offset)` in `Ω.mem`. -/
def readCell (Ω : State) (addr : Addr) : Option Cell :=
  match Ω.readSlice addr 1 with
  | some [c] => some c
  | _ => none

/-- Write cell sequence `w` at concrete address `addr = (bi, offset)` in `Ω.mem`. -/
def writeSlice (Ω : State) (addr : Addr) (w : PLVal) : Option State :=
  match Ω.getMem? addr.blockId with
  | some cells =>
    match PLVal.setSlice cells addr.offset w with
    | some cells' => some (Ω.setMem addr.blockId cells')
    | none => none
  | none => none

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

/-- Deterministically allocate a fresh block for variable `x` initialized to cell array `v`. -/
def allocVar (Ω : State) (x : Var) (v : PLVal) : State :=
  let bi := Ω.freshBlock
  (Ω.setEnv x bi).setMem bi v

@[simp] theorem getEnv?_allocVar (Ω : State) (x x' : Var) (v : PLVal) :
    (Ω.allocVar x v).getEnv? x' = if x' == x then some Ω.freshBlock else Ω.getEnv? x' := by simp [allocVar]

@[simp] theorem getMem?_allocVar (Ω : State) (x : Var) (v : PLVal) (bi' : BlockId) :
    (Ω.allocVar x v).getMem? bi' = if bi' == Ω.freshBlock then some v else Ω.getMem? bi' := by simp [allocVar]

/-! ### Canonical Fresh Variable Shift (`State.freshVarShift`) -/

/-- Canonical variable shift `k` such that for every bound program variable `x` in `Ω.env`,
    `x.toList.length + 1 ≤ k` (`0` when `Ω.env` is empty). -/
def freshVarShift (Ω : State) : Nat :=
  (Iris.Std.FiniteMap.toList (M := EnvF) Ω.env).foldr (fun p acc => max (p.1.toList.length + 1) acc) 0

private theorem foldr_varLen_le_iff (xs : List (Var × BlockId)) (k : Nat) :
    xs.foldr (fun p acc => max (p.1.toList.length + 1) acc) 0 ≤ k ↔
      ∀ p ∈ xs, p.1.toList.length + 1 ≤ k := by
  induction xs <;> simp_all [Nat.max_le]

theorem freshVarShift_le_iff (Ω : State) (k : Nat) :
    Ω.freshVarShift ≤ k ↔ ∀ x : Var, (Ω.getEnv? x).isSome → x.toList.length + 1 ≤ k := by
  simp only [freshVarShift, foldr_varLen_le_iff]
  refine ⟨fun h x hx => ?_, fun h ⟨x, bi⟩ hmem => ?_⟩
  · obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp hx
    exact h (x, bi) ((Iris.Std.LawfulFiniteMap.toList_get (M := EnvF) (m := Ω.env) (k := x) (v := bi)).mpr hbi)
  · have hbi : Ω.getEnv? x = some bi :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := EnvF) (m := Ω.env) (k := x) (v := bi)).mp hmem
    exact h x (by simp [hbi])

theorem freshVarShift_eq_of_var_dom_iff {Ω₁ Ω₂ : State}
    (hdom : ∀ x : Var, (Ω₁.getEnv? x).isSome ↔ (Ω₂.getEnv? x).isSome) :
    Ω₁.freshVarShift = Ω₂.freshVarShift := by
  apply Nat.le_antisymm <;> rw [freshVarShift_le_iff] <;> intro x hx
  · exact (freshVarShift_le_iff Ω₂ Ω₂.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mp hx)
  · exact (freshVarShift_le_iff Ω₁ Ω₁.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mpr hx)

@[simp]
theorem freshVarShift_empty : State.empty.freshVarShift = 0 := by
  rw [← Nat.le_zero, freshVarShift_le_iff]; simp

theorem freshVarShift_fresh (Ω : State) (x : Var) :
    Ω.getEnv? (shiftVar Ω.freshVarShift x) = none := by
  cases h : Ω.getEnv? (shiftVar Ω.freshVarShift x) with
  | none => rfl
  | some _ =>
    have hle := (freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _)
      (shiftVar Ω.freshVarShift x) (by simp [h])
    rw [shiftVar_length] at hle; omega

/-- Refinement relation `Ω₁ ≤ Ω₂` on `PL` states (Figure 34 of arXiv:2404.02680). -/
structure le (Ω₁ Ω₂ : State) : Prop where
  env_eq : ∀ x : Var, Ω₁.getEnv? x = Ω₂.getEnv? x
  mem_dom : ∀ bi : BlockId, (Ω₁.getMem? bi).isSome ↔ (Ω₂.getMem? bi).isSome
  mem_le : ∀ bi : BlockId, ∀ v₂ : PLVal,
    Ω₂.getMem? bi = some v₂ → ∃ v₁, Ω₁.getMem? bi = some v₁ ∧ PLVal.le v₁ v₂

theorem le.freshVarShift_eq {Ω₁ Ω₂ : State} (hle : Ω₁.le Ω₂) :
    Ω₁.freshVarShift = Ω₂.freshVarShift :=
  freshVarShift_eq_of_var_dom_iff (fun x => by rw [hle.env_eq x])

@[refl]
theorem le.refl (Ω : State) : Ω.le Ω where
  env_eq _ := rfl
  mem_dom _ := Iff.rfl
  mem_le _ v₂ h := ⟨v₂, h, PLVal.le.refl v₂⟩

theorem le.trans {Ω₁ Ω₂ Ω₃ : State} (h₁₂ : Ω₁.le Ω₂) (h₂₃ : Ω₂.le Ω₃) : Ω₁.le Ω₃ where
  env_eq x := (h₁₂.env_eq x).trans (h₂₃.env_eq x)
  mem_dom bi := (h₁₂.mem_dom bi).trans (h₂₃.mem_dom bi)
  mem_le bi v₃ h₃ := by
    obtain ⟨v₂, h₂, hle₂₃⟩ := h₂₃.mem_le bi v₃ h₃
    obtain ⟨v₁, h₁, hle₁₂⟩ := h₁₂.mem_le bi v₂ h₂
    exact ⟨v₁, h₁, hle₁₂.trans hle₂₃⟩

theorem le.deallocVar {Ω₁ Ω₂ : State} (h : Ω₁.le Ω₂) (x : Var) (bi : BlockId) :
    (Ω₁.deallocVar x bi).le (Ω₂.deallocVar x bi) where
  env_eq x' := by simp [h.env_eq x']
  mem_dom bi' := by simp only [getMem?_deallocVar]; split <;> first | rfl | exact h.mem_dom bi'
  mem_le bi' v₂ h₂ := by
    simp only [getMem?_deallocVar] at h₂ ⊢
    by_cases hbi : bi' == bi <;> simp_all [h.mem_le]

theorem le_readSlice {Ω₁ Ω₂ : State} {addr : Addr} {sz : Nat} {v₂ : PLVal}
    (hle : Ω₁.le Ω₂) (hread : Ω₂.readSlice addr sz = some v₂) :
    ∃ v₁, Ω₁.readSlice addr sz = some v₁ ∧ PLVal.le v₁ v₂ := by
  simp only [readSlice] at hread ⊢
  cases hmem₂ : Ω₂.getMem? addr.blockId with
  | none => simp [hmem₂] at hread
  | some cells₂ =>
    rw [hmem₂] at hread
    obtain ⟨cells₁, hmem₁, hcells⟩ := hle.mem_le addr.blockId cells₂ hmem₂
    rw [hmem₁]
    exact PLVal.le_getSlice hcells hread

theorem le_writeSlice {Ω₁ Ω₂ Ω₂' : State} {addr : Addr} {w₁ w₂ : PLVal}
    (hle : Ω₁.le Ω₂) (hw : PLVal.le w₁ w₂)
    (hwrite : Ω₂.writeSlice addr w₂ = some Ω₂') :
    ∃ Ω₁', Ω₁.writeSlice addr w₁ = some Ω₁' ∧ Ω₁'.le Ω₂' := by
  simp only [writeSlice] at hwrite ⊢
  cases hmem₂ : Ω₂.getMem? addr.blockId with
  | none => simp [hmem₂] at hwrite
  | some cells₂ =>
    simp only [hmem₂] at hwrite
    cases hset₂ : PLVal.setSlice cells₂ addr.offset w₂ with
    | none => simp [hset₂] at hwrite
    | some cells₂' =>
      simp only [hset₂, Option.some.injEq] at hwrite
      subst hwrite
      obtain ⟨cells₁, hmem₁, hcells⟩ := hle.mem_le addr.blockId cells₂ hmem₂
      obtain ⟨cells₁', hset₁, hcells'⟩ := PLVal.le_setSlice hcells hw hset₂
      refine ⟨Ω₁.setMem addr.blockId cells₁', by simp [hmem₁, hset₁],
        fun x => by simp [hle.env_eq x], fun bi => ?_, fun bi v₂ hget₂ => ?_⟩
      · simp only [getMem?_setMem]; split <;> first | rfl | exact hle.mem_dom bi
      · simp only [getMem?_setMem] at hget₂ ⊢
        by_cases hbi : bi == addr.blockId
        · simp only [hbi, ↓reduceIte, Option.some.injEq] at hget₂ ⊢
          exact hget₂ ▸ ⟨cells₁', rfl, hcells'⟩
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hget₂ ⊢
          exact hle.mem_le bi v₂ hget₂

end State

end LeanDev.PL
