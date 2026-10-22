/-
  Unified Syntax and Semantic Domains for LLBC, HLPL, and HLPL+
  (Figure 1 of `pdf/rules.pdf` and Figures 13, 21 of arXiv:2404.02680).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances

namespace LeanDev.LLBC

/-- Language mode selector for the unified semantics:
    - `llbc`: Low-Level Borrow Calculus (`pdf/rules.pdf`)
    - `hlpl`: High-Level Pointer Language (Appendix A of arXiv:2404.02680)
    - `hlplPlus`: Hybrid superset language `HLPL+` used in the simulation proof -/
inductive LangMode where
  | llbc
  | hlpl
  | hlplPlus
  deriving DecidableEq, Repr, Inhabited

/-- Program variable identifier (`x ∈ Var`). -/
abbrev Var := String

/-- Anonymous (ghost) variable identifier (`_x ∈ Unnamed`). -/
abbrev Unnamed := Nat

/-- Environment binding identifier (`id ::= x | _x`). -/
inductive Ident where
  | var (x : Var)
  | unnamed (i : Unnamed)
  deriving DecidableEq, Repr, Inhabited

instance : Ord Ident where
  compare
    | .var x, .var y => compare x y
    | .var _, .unnamed _ => .lt
    | .unnamed _, .var _ => .gt
    | .unnamed i, .unnamed j => compare i j

instance : Std.TransOrd Ident where
  eq_swap {a b} := by
    cases a <;> cases b
    · exact String.instTransOrd.eq_swap
    · rfl
    · rfl
    · exact Nat.instTransOrd.eq_swap
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c
    · exact String.instTransOrd.isLE_trans hab hbc
    · rfl
    · contradiction
    · rfl
    · contradiction
    · contradiction
    · contradiction
    · exact Nat.instTransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd Ident where
  eq_of_compare {a b} h := by
    cases a <;> cases b
    · exact congrArg Ident.var (String.instLawfulEqOrd.eq_of_compare h)
    · contradiction
    · contradiction
    · exact congrArg Ident.unnamed (Nat.instLawfulEqOrd.eq_of_compare h)

/-- Loan / location identifier (`ℓ ∈ Loan`). -/
abbrev Loan := Nat

/-- Pair and sum projections (`f ::= fst | snd | left | right`). -/
inductive Field where
  | fst
  | snd
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Places (`p ::= x | *p | p.f`). -/
inductive Place where
  | var (x : Var)
  | deref (p : Place)
  | proj (p : Place) (f : Field)
  deriving DecidableEq, Repr, Inhabited

/-- Literal constants (`true | false | () | n`). -/
inductive Lit where
  | bool (b : Bool)
  | int (n : Int)
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- Operands (`op ::= move p | copy p | true | false | () | n | Left op | Right op | (op₀, op₁)`). -/
inductive Operand where
  | move (p : Place)
  | copy (p : Place)
  | lit (l : Lit)
  | left (op : Operand)
  | right (op : Operand)
  | pair (op₀ op₁ : Operand)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Operand.true : Operand := .lit (.bool Bool.true)
@[match_pattern] abbrev Operand.false : Operand := .lit (.bool Bool.false)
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

/-- Assignable rvalues (`rv ::= op | uop op | op₀ bop op₁ | &mut p | &p | &reserved p`). -/
inductive Rval where
  | op (o : Operand)
  | unop (uop : UnOp) (o : Operand)
  | binop (bop : BinOp) (o₀ o₁ : Operand)
  | mutBorrow (p : Place)
  | sharedBorrow (p : Place)
  | reservedBorrow (p : Place)
  deriving DecidableEq, Repr, Inhabited

/-- Statements (`s` in Figure 1). -/
inductive Stmt where
  | skip
  | seq (s₀ s₁ : Stmt)
  | assign (p : Place) (rv : Rval)
  | ite (cond : Operand) (s₀ s₁ : Stmt)
  | matchSum (p : Place) (s₀ s₁ : Stmt)
  | output (p : Place)
  | ret
  | panic
  | loop (s : Stmt)
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Statement evaluation outcomes (`r ::= () | return | panic | break i | continue i`). -/
inductive Outcome where
  | unit
  | ret
  | panic
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Unified runtime values (`v` in LLBC / HLPL / HLPL+):
    - LLBC constructs: `loanMut`, `borrowMut`, `loanShr`, `borrowShr`, `borrowRes`
    - HLPL constructs: `loc` (`loc ℓ v`), `ptr` (`ptr ℓ`) -/
inductive Val where
  | lit (l : Lit)
  | left (v : Val)
  | right (v : Val)
  | pair (v₀ v₁ : Val)
  | bot
  | loanMut (ℓ : Loan)
  | borrowMut (ℓ : Loan) (v : Val)
  | loanShr (ℓ : Loan) (v : Val)
  | borrowShr (ℓ : Loan)
  | borrowRes (ℓ : Loan)
  | loc (ℓ : Loan) (v : Val)
  | ptr (ℓ : Loan)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Val.true : Val := .lit (.bool Bool.true)
@[match_pattern] abbrev Val.false : Val := .lit (.bool Bool.false)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)

namespace Val

/-- Pure LLBC value: contains no `loc` or `ptr`. -/
def isLLBC : Val → Bool
  | .lit _ | .bot | .loanMut _ | .borrowShr _ | .borrowRes _ => Bool.true
  | .left v | .right v | .borrowMut _ v | .loanShr _ v => v.isLLBC
  | .pair v₀ v₁ => v₀.isLLBC && v₁.isLLBC
  | .loc _ _ | .ptr _ => Bool.false

/-- Pure HLPL value: contains no loans or borrows (`loan^{s,m}`, `borrow^{s,m,r}`). -/
def isHLPL : Val → Bool
  | .lit _ | .bot | .ptr _ => Bool.true
  | .left v | .right v | .loc _ v => v.isHLPL
  | .pair v₀ v₁ => v₀.isHLPL && v₁.isHLPL
  | .loanMut _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ | .borrowRes _ => Bool.false

/-- `⊥, loan^{s,m}, borrow^r ∉ v`: LLBC condition for `E-Move` and `E-MutBorrow`. -/
def canTakeMutBor : Val → Bool
  | .bot | .loanMut _ | .loanShr _ _ | .borrowRes _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ => Bool.true
  | .left v | .right v | .borrowMut _ v | .loc _ v => v.canTakeMutBor
  | .pair v₀ v₁ => v₀.canTakeMutBor && v₁.canTakeMutBor

/-- `⊥, loc ∉ v`: HLPL condition for `HLPL-E-Move`. -/
def canMoveHLPL : Val → Bool
  | .bot | .loc _ _ => Bool.false
  | .lit _ | .loanMut _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.true
  | .left v | .right v | .borrowMut _ v | .loanShr _ v => v.canMoveHLPL
  | .pair v₀ v₁ => v₀.canMoveHLPL && v₁.canMoveHLPL

/-- `⊥, loan^{s,m}, borrow^r, loc ∉ v`: HLPL+ condition for `HLPL+-E-Move`. -/
def canMoveHLPLPlus : Val → Bool
  | .bot | .loanMut _ | .loanShr _ _ | .borrowRes _ | .loc _ _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ => Bool.true
  | .left v | .right v | .borrowMut _ v => v.canMoveHLPLPlus
  | .pair v₀ v₁ => v₀.canMoveHLPLPlus && v₁.canMoveHLPLPlus

/-- Mode-indexed move validity predicate (`E-Move` / `HLPL-E-Move` / `HLPL+-E-Move`). -/
def canMove : LangMode → Val → Bool
  | .llbc => canTakeMutBor
  | .hlpl => canMoveHLPL
  | .hlplPlus => canMoveHLPLPlus

/-- `⊥, loan^m, borrow^r ∉ v`: value can be shared-borrowed or reserved-borrowed
    (`E-SharedBorrow`, `E-ReservedBorrow`). -/
def canTakeImmBor : Val → Bool
  | .bot | .loanMut _ | .borrowRes _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ => Bool.true
  | .left v | .right v | .borrowMut _ v | .loanShr _ v | .loc _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- `loan^{s,m}, borrow^r ∉ v`: value inside a mutable borrow can be ended or activated
    (`Reorg-End-MutBorrow`, `Reorg-Activate-Reserved`). -/
def canEndMutBor : Val → Bool
  | .loanMut _ | .loanShr _ _ | .borrowRes _ => Bool.false
  | .lit _ | .bot | .borrowShr _ | .ptr _ => Bool.true
  | .left v | .right v | .borrowMut _ v | .loc _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `HLPL+-E-Assign`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ | .loanShr _ _ => Bool.true
  | .left v | .right v | .loc _ v => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .bot | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false

/-- Whether `v` contains any `loc ℓ v'` subvalue, used in `HLPL-E-Assign`. -/
def containsLoc : Val → Bool
  | .loc _ _ => Bool.true
  | .lit _ | .bot | .loanMut _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false
  | .left v | .right v | .borrowMut _ v | .loanShr _ v => v.containsLoc
  | .pair v₀ v₁ => v₀.containsLoc || v₁.containsLoc

/-- Whether `v` has an outer `loc ℓ v'` (a location not nested under `borrow^m`),
    used in `HLPL+-E-Assign`. On pure `HLPL` values (which contain no `borrow^m`),
    this coincides with `containsLoc`. -/
def hasOuterLoc : Val → Bool
  | .loc _ _ => Bool.true
  | .left v | .right v | .loanShr _ v => v.hasOuterLoc
  | .pair v₀ v₁ => v₀.hasOuterLoc || v₁.hasOuterLoc
  | .lit _ | .bot | .loanMut _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false

/-- Mode-indexed condition for overwriting `v_p` in `E-Assign` / `HLPL-E-Assign` / `HLPL+-E-Assign`. -/
def canOverwriteInAssign : LangMode → Val → Bool
  | .llbc, v => !v.hasOuterLoan
  | .hlpl, v => !v.containsLoc
  | .hlplPlus, v => !v.hasOuterLoan && !v.hasOuterLoc

/-- Whether identifier `ℓ` appears anywhere in `v` (in any loan, borrow, loc, or ptr construct). -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot => Bool.false
  | .loanMut ℓ' | .borrowShr ℓ' | .borrowRes ℓ' | .ptr ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v | .loc ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v | .right v => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `borrow^s ℓ` or `borrow^r ℓ` appears anywhere in `v`. -/
def containsBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .lit _ | .bot | .loanMut _ | .ptr _ => Bool.false
  | .left v | .right v | .borrowMut _ v | .loanShr _ v | .loc _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ

/-- Whether `ptr ℓ` appears anywhere in `v`. -/
def containsPtr (ℓ : Loan) : Val → Bool
  | .ptr ℓ' => ℓ == ℓ'
  | .lit _ | .bot | .loanMut _ | .borrowShr _ | .borrowRes _ => Bool.false
  | .left v | .right v | .borrowMut _ v | .loanShr _ v | .loc _ v => v.containsPtr ℓ
  | .pair v₀ v₁ => v₀.containsPtr ℓ || v₁.containsPtr ℓ

/-- Whether `loc ℓ v'` (for some `v'`) appears anywhere in `v`. -/
def containsLocId (ℓ : Loan) : Val → Bool
  | .loc ℓ' v => (ℓ == ℓ') || v.containsLocId ℓ
  | .lit _ | .bot | .loanMut _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false
  | .left v | .right v | .borrowMut _ v | .loanShr _ v => v.containsLocId ℓ
  | .pair v₀ v₁ => v₀.containsLocId ℓ || v₁.containsLocId ℓ

/-- Whether identifier `ℓ` appears in any loan, borrow, or location in `v` (excluding `ptr ℓ`). -/
def containsNonPtrLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot | .ptr _ => Bool.false
  | .loanMut ℓ' | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v | .loc ℓ' v => (ℓ == ℓ') || v.containsNonPtrLoan ℓ
  | .left v | .right v => v.containsNonPtrLoan ℓ
  | .pair v₀ v₁ => v₀.containsNonPtrLoan ℓ || v₁.containsNonPtrLoan ℓ

/-- Strip outer `loan^s` and `loc` wrappers (used in `E-Match`). -/
def stripLoansAndLocs : Val → Val
  | .loanShr _ v | .loc _ v => v.stripLoansAndLocs
  | v => v

/-- Substitute identifier `ℓ_new` for `ℓ_old` (`[ℓ_new / ℓ_old] v`, used in `Le-Merge-Locs`). -/
def substLoan (ℓ_new ℓ_old : Loan) : Val → Val
  | .lit l => .lit l
  | .bot => .bot
  | .left v => .left (v.substLoan ℓ_new ℓ_old)
  | .right v => .right (v.substLoan ℓ_new ℓ_old)
  | .pair v₀ v₁ => .pair (v₀.substLoan ℓ_new ℓ_old) (v₁.substLoan ℓ_new ℓ_old)
  | .loanMut ℓ => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .borrowMut ℓ v => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ v => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .borrowRes ℓ => .borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .loc ℓ v => .loc (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .ptr ℓ => .ptr (if ℓ == ℓ_old then ℓ_new else ℓ)

end Val

/-- Finite map container from `Ident` to values `V` (instance of `Iris.Std.LawfulFiniteMap`). -/
abbrev StateF := fun V => Std.ExtTreeMap Ident V compare

/-- Environment state (`Ω : id ⇀_fin v`), represented as an extensional finite map. -/
abbrev State := StateF Val

/-- Lookup identifier `id` in state `Ω`. -/
def State.get? (Ω : State) (id : Ident) : Option Val :=
  Iris.Std.PartialMap.get? (M := StateF) Ω id

instance : CoeFun State (fun _ => Ident → Option Val) where
  coe := State.get?

namespace State

/-- Pointwise extensionality of finite states. -/
@[ext]
theorem ext {Ω₁ Ω₂ : State} (h : ∀ id, Ω₁ id = Ω₂ id) : Ω₁ = Ω₂ :=
  Iris.Std.LawfulPartialMap.equiv_iff_eq (M := StateF).mp h

/-- Empty state. -/
def empty : State := Iris.Std.PartialMap.empty (M := StateF)

/-- Pure LLBC state: all bound values are pure LLBC values (no `loc` or `ptr`). -/
def isLLBC (Ω : State) : Prop :=
  ∀ id v, Ω id = some v → v.isLLBC = Bool.true

/-- Pure HLPL state: all bound values are pure HLPL values (no loans or borrows). -/
def isHLPL (Ω : State) : Prop :=
  ∀ id v, Ω id = some v → v.isHLPL = Bool.true

/-- Update binding `Ω[id ↦ w]`. -/
def set (Ω : State) (id : Ident) (w : Val) : State :=
  Iris.Std.PartialMap.insert (M := StateF) Ω id w

/-- Remove binding `Ω \ {id}` (used in `Le-RemoveAnon`). -/
def erase (Ω : State) (id : Ident) : State :=
  Iris.Std.PartialMap.delete (M := StateF) Ω id

/-- Pointwise loan/location identifier substitution `[ℓ_new / ℓ_old] Ω`. -/
def substLoan (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  Iris.Std.PartialMap.map (M := StateF) (Val.substLoan ℓ_new ℓ_old) Ω

@[simp]
theorem get?_empty_state (id : Ident) :
    State.get? (Iris.Std.PartialMap.empty (M := StateF) (V := Val)) id = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := StateF) id

@[simp]
theorem empty_apply (id : Ident) : State.empty id = none :=
  get?_empty_state id

@[simp]
theorem get?_insert_state (Ω : State) (id id' : Ident) (w : Val) :
    State.get? (Iris.Std.PartialMap.insert (M := StateF) Ω id w) id' =
      if id' == id then some w else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.insert (M := StateF) Ω id w) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem set_apply (Ω : State) (id id' : Ident) (w : Val) :
    (Ω.set id w) id' = if id' == id then some w else Ω id' :=
  get?_insert_state Ω id id' w

@[simp]
theorem get?_delete_state (Ω : State) (id id' : Ident) :
    State.get? (Iris.Std.PartialMap.delete (M := StateF) Ω id) id' =
      if id' == id then none else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.delete (M := StateF) Ω id) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem erase_apply (Ω : State) (id id' : Ident) :
    (Ω.erase id) id' = if id' == id then none else Ω id' :=
  get?_delete_state Ω id id'

@[simp]
theorem get?_map_state (Ω : State) (f : Val → Val) (id : Ident) :
    State.get? (Iris.Std.PartialMap.map (M := StateF) f Ω) id =
      (Ω id).map f :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

@[simp]
theorem substLoan_apply (Ω : State) (ℓ_new ℓ_old : Loan) (id : Ident) :
    (Ω.substLoan ℓ_new ℓ_old) id = (Ω id).map (Val.substLoan ℓ_new ℓ_old) :=
  get?_map_state Ω (Val.substLoan ℓ_new ℓ_old) id

/-- Variable `x` is in the domain of `Ω` (`x ∈ dom(Ω)`). -/
def inDom (Ω : State) (x : Var) : Prop :=
  (Ω (.var x)).isSome

/-- Identifier `ℓ` appears anywhere in `Ω`. -/
def containsLoan (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsLoan ℓ

/-- Identifier `ℓ` is fresh in `Ω` (`ℓ ∉ Ω`). -/
def FreshLoan (Ω : State) (ℓ : Loan) : Prop :=
  ¬ Ω.containsLoan ℓ

/-- Whether `borrow^{s,r} ℓ` appears anywhere in `Ω`. -/
def containsBorrowShrRes (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsBorrowShrRes ℓ

/-- Whether `ptr ℓ` appears anywhere in `Ω`. -/
def containsPtr (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsPtr ℓ

/-- Whether `loc ℓ v'` appears anywhere in `Ω`. -/
def containsLocId (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsLocId ℓ

/-- Whether `ℓ` appears in any loan, borrow, or location in `Ω` (excluding `ptr ℓ`). -/
def containsNonPtrLoan (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsNonPtrLoan ℓ

end State

end LeanDev.LLBC
