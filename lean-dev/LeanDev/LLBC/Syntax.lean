/-
  Unified Syntax and Value Domains for LLBC, HLPL, and HLPL+
  (Figure 1 of `pdf/rules.pdf` and Figures 13, 21 of arXiv:2404.02680).
-/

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

/-- Scoped program variable identifier `(frame, name)` where `frame = 0` is the active frame,
    `frame = -1` is the callee staging frame during `PassArgs`, and `frame > 0` are caller frames. -/
structure ScopedVar where
  frame : Int
  name : Var
  deriving DecidableEq, Repr, Inhabited

namespace ScopedVar

def shiftFrame (δ : Int) (v : ScopedVar) : ScopedVar :=
  ⟨v.frame + δ, v.name⟩

@[simp] theorem shiftFrame_zero (v : ScopedVar) : v.shiftFrame 0 = v := by
  cases v; simp [shiftFrame]

@[simp] theorem shiftFrame_shiftFrame (δ₁ δ₂ : Int) (v : ScopedVar) :
    (v.shiftFrame δ₁).shiftFrame δ₂ = v.shiftFrame (δ₁ + δ₂) := by
  cases v; simp [shiftFrame, Int.add_assoc]

@[simp] theorem shiftFrame_neg_cancel (δ : Int) (v : ScopedVar) :
    (v.shiftFrame δ).shiftFrame (-δ) = v := by
  rw [shiftFrame_shiftFrame, Int.add_right_neg, shiftFrame_zero]

@[simp] theorem shiftFrame_neg_cancel_left (δ : Int) (v : ScopedVar) :
    (v.shiftFrame (-δ)).shiftFrame δ = v := by
  rw [shiftFrame_shiftFrame, Int.add_left_neg, shiftFrame_zero]

theorem shiftFrame_inj (δ : Int) {v₁ v₂ : ScopedVar} :
    v₁.shiftFrame δ = v₂.shiftFrame δ ↔ v₁ = v₂ := by
  cases v₁; cases v₂; simp [shiftFrame]

instance : Ord ScopedVar where
  compare a b :=
    match compare a.frame b.frame with
    | .lt => .lt
    | .gt => .gt
    | .eq => compare a.name b.name

theorem compare_def (a b : ScopedVar) :
    compare a b = match compare a.frame b.frame with
      | .lt => .lt
      | .gt => .gt
      | .eq => compare a.name b.name := rfl

instance instLawfulEqOrdScopedVar : Std.LawfulEqOrd ScopedVar where
  compare_self {a} := by
    rw [compare_def]
    simp
  eq_of_compare {a b} h := by
    rw [compare_def] at h
    split at h <;> try contradiction
    rename_i hf
    have hf_eq := Int.instLawfulEqOrd.eq_of_compare hf
    have hn_eq := String.instLawfulEqOrd.eq_of_compare h
    cases a; cases b; subst hf_eq; subst hn_eq; rfl

instance instTransOrdScopedVar : Std.TransOrd ScopedVar where
  eq_swap {a b} := by
    rw [compare_def, compare_def]
    have hf := Int.instTransOrd.eq_swap (a := a.frame) (b := b.frame)
    have hn := String.instTransOrd.eq_swap (a := a.name) (b := b.name)
    split <;> split <;> try simp_all
  isLE_trans {a b c} hab hbc := by
    rcases a with ⟨af, an⟩
    rcases b with ⟨bf, bn⟩
    rcases c with ⟨cf, cn⟩
    rw [compare_def] at hab hbc ⊢
    have hf_le := Int.instTransOrd.isLE_trans (a := af) (b := bf) (c := cf)
    cases h₁ : compare af bf <;> simp [h₁] at hab <;>
    cases h₂ : compare bf cf <;> simp [h₂] at hbc
    · -- h₁ : lt, h₂ : lt
      have h_trans : (compare af cf).isLE = true := hf_le (by simp [h₁]) (by simp [h₂])
      cases h₃ : compare af cf <;> simp [h₃] at h_trans ⊢
      have hf₃ := Int.instLawfulEqOrd.eq_of_compare h₃
      have h_swap := Int.instTransOrd.eq_swap (a := cf) (b := bf)
      subst hf₃
      rw [h₁] at h_swap; rw [h₂] at h_swap; contradiction
    · -- h₁ : lt, h₂ : eq
      have hf₂ := Int.instLawfulEqOrd.eq_of_compare h₂
      subst hf₂
      rw [h₁]; simp
    · -- h₁ : eq, h₂ : lt
      have hf₁ := Int.instLawfulEqOrd.eq_of_compare h₁
      subst hf₁
      rw [h₂]; simp
    · -- h₁ : eq, h₂ : eq
      have hf₁ := Int.instLawfulEqOrd.eq_of_compare h₁
      have hf₂ := Int.instLawfulEqOrd.eq_of_compare h₂
      subst hf₁; subst hf₂
      rw [Int.instLawfulEqOrd.compare_self]; simp
      exact String.instTransOrd.isLE_trans hab hbc

end ScopedVar

/-- Environment binding identifier (`id ::= (frame, x) | _x`). -/
inductive Ident where
  | scoped (x : ScopedVar)
  | unnamed (i : Unnamed)
  deriving DecidableEq, Repr, Inhabited, Ord

instance : Std.TransOrd Ident where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp [compare, instOrdIdent.ord]
    · exact ScopedVar.instTransOrdScopedVar.eq_swap
    · exact Nat.instTransOrd.eq_swap
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compare, instOrdIdent.ord] at *
    · exact ScopedVar.instTransOrdScopedVar.isLE_trans hab hbc
    · exact Nat.instTransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd Ident where
  compare_self {a} := by
    cases a <;> simp [compare, instOrdIdent.ord]
    · exact ScopedVar.instLawfulEqOrdScopedVar.compare_self
    · exact Nat.instLawfulEqOrd.compare_self
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> simp [compare, instOrdIdent.ord] at *
    · exact ScopedVar.instLawfulEqOrdScopedVar.eq_of_compare h
    · exact Nat.instLawfulEqOrd.eq_of_compare h

namespace Ident

/-- Active frame program variable (`frame = 0`). -/
abbrev var (x : Var) : Ident := .scoped ⟨0, x⟩

/-- Callee staging frame variable (`frame = -1`). -/
abbrev calleeVar (x : Var) : Ident := .scoped ⟨-1, x⟩

/-- Shift frame index of a scoped identifier by `δ` (identity on anonymous variables). -/
def shiftFrame (δ : Int) : Ident → Ident
  | .scoped v => .scoped (v.shiftFrame δ)
  | .unnamed i => .unnamed i

@[simp] theorem shiftFrame_zero (id : Ident) : id.shiftFrame 0 = id := by
  cases id <;> simp [shiftFrame]

@[simp] theorem shiftFrame_shiftFrame (δ₁ δ₂ : Int) (id : Ident) :
    (id.shiftFrame δ₁).shiftFrame δ₂ = id.shiftFrame (δ₁ + δ₂) := by
  cases id <;> simp [shiftFrame, ScopedVar.shiftFrame_shiftFrame]

@[simp] theorem shiftFrame_neg_cancel (δ : Int) (id : Ident) :
    (id.shiftFrame δ).shiftFrame (-δ) = id := by
  cases id <;> simp [shiftFrame, Int.add_right_neg]

@[simp] theorem shiftFrame_neg_cancel_left (δ : Int) (id : Ident) :
    (id.shiftFrame (-δ)).shiftFrame δ = id := by
  cases id <;> simp [shiftFrame, Int.add_left_neg]

@[simp] theorem shiftFrame_add_neg (δ : Int) (id : Ident) :
    id.shiftFrame (δ + -δ) = id := by
  rw [Int.add_right_neg, shiftFrame_zero]

@[simp] theorem shiftFrame_neg_add (δ : Int) (id : Ident) :
    id.shiftFrame (-δ + δ) = id := by
  rw [Int.add_left_neg, shiftFrame_zero]

theorem shiftFrame_inj (δ : Int) {id₁ id₂ : Ident} :
    id₁.shiftFrame δ = id₂.shiftFrame δ ↔ id₁ = id₂ := by
  cases id₁ <;> cases id₂ <;> simp [shiftFrame, ScopedVar.shiftFrame_inj]

@[simp] theorem shiftFrame_unnamed (δ : Int) (i : Unnamed) :
    (Ident.unnamed i).shiftFrame δ = Ident.unnamed i := rfl

@[simp] theorem shiftFrame_scoped (δ : Int) (v : ScopedVar) :
    (Ident.scoped v).shiftFrame δ = Ident.scoped (v.shiftFrame δ) := rfl

@[simp] theorem shiftFrame_calleeVar (x : Var) :
    (Ident.calleeVar x).shiftFrame 1 = Ident.var x := by
  simp [shiftFrame, ScopedVar.shiftFrame]

@[simp] theorem shiftFrame_var_neg_one (x : Var) :
    (Ident.var x).shiftFrame (-1) = Ident.calleeVar x := by
  simp [shiftFrame, ScopedVar.shiftFrame]

@[simp] theorem var_inj (x y : Var) :
    Ident.var x = Ident.var y ↔ x = y := by
  simp [Ident.var]

@[simp] theorem calleeVar_inj (x y : Var) :
    Ident.calleeVar x = Ident.calleeVar y ↔ x = y := by
  simp [Ident.calleeVar]

end Ident

/-- Loan / location identifier (`ℓ ∈ Loan`). -/
abbrev Loan := Nat

/-- Pair and sum projections (`f ::= fst | snd | left | right`). -/
inductive Field where
  | fst
  | snd
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Region (lifetime) identifier (`ρ ∈ RegionVar`). -/
abbrev RegionVar := Nat

/-- Types (`τ` in Figure 12 of arXiv:2404.02680). -/
inductive Ty where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : Ty)
  | sum (τ₀ τ₁ : Ty)
  | ref (ρ : RegionVar) (τ : Ty)
  | refMut (ρ : RegionVar) (τ : Ty)
  | rawPtr (τ : Ty)
  deriving DecidableEq, Repr, Inhabited

namespace Ty

/-- Size of a type in low-level `PL` memory cells (`sizeof` in Figure 26 of arXiv:2404.02680). -/
def sizeof : Ty → Nat
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ => 1
  | .pair τ₀ τ₁ => τ₀.sizeof + τ₁.sizeof
  | .sum τ₀ τ₁ => 1 + max τ₀.sizeof τ₁.sizeof

theorem sizeof_pos (τ : Ty) : 1 ≤ τ.sizeof := by
  induction τ <;> simp [sizeof] <;> omega

/-- Cell offset of the second component of a pair type (`sizeof(τ₀)` for `τ₀ × τ₁`). -/
def fstSize : Ty → Nat
  | .pair τ₀ _ => τ₀.sizeof
  | _ => 1

/-- Pointee type of a reference or raw pointer type. -/
def derefTy : Ty → Ty
  | .ref _ τ | .refMut _ τ | .rawPtr τ => τ
  | τ => τ

/-- Field type of a pair or sum projection. -/
def projTy : Ty → Field → Ty
  | .pair τ₀ _, .fst => τ₀
  | .pair _ τ₁, .snd => τ₁
  | .sum τ₀ _, .left => τ₀
  | .sum _ τ₁, .right => τ₁
  | τ, _ => τ

end Ty

/-- Places (`p ::= x : τ | *p | p.f`). -/
inductive Place where
  | var (x : Var) (τ : Ty := .int)
  | deref (p : Place)
  | proj (p : Place) (f : Field)
  deriving DecidableEq, Repr, Inhabited

namespace Place

/-- Type of a place `p`, derived from the root variable's type and projection path. -/
def ty : Place → Ty
  | .var _ τ => τ
  | .deref p => p.ty.derefTy
  | .proj p f => p.ty.projTy f

@[simp] theorem ty_var (x : Var) (τ : Ty) : (Place.var x τ).ty = τ := rfl
@[simp] theorem ty_deref (p : Place) : (Place.deref p).ty = p.ty.derefTy := rfl
@[simp] theorem ty_proj (p : Place) (f : Field) : (Place.proj p f).ty = p.ty.projTy f := rfl

end Place

/-- Literal constants (`true | false | () | n`). -/
inductive Lit where
  | bool (b : Bool)
  | int (n : Int)
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- Operands (`op ::= move p | copy p | true | false | () | n | Left op | Right op | (op₀, op₁)`).
    `left` and `right` carry the sibling branch type (`τ₁` and `τ₀`, respectively). -/
inductive Operand where
  | move (p : Place)
  | copy (p : Place)
  | lit (l : Lit)
  | left (op : Operand) (τ₁ : Ty := .unit)
  | right (op : Operand) (τ₀ : Ty := .unit)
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

/-- Assignable rvalues (`rv ::= op | uop op | op₀ bop op₁ | &mut p | &p | &reserved p | &raw p`):
    - `LLBC` constructs: `mutBorrow`, `sharedBorrow`, `reservedBorrow`
    - `HLPL` construct: `rawPtr` -/
inductive Rval where
  | op (o : Operand)
  | unop (uop : UnOp) (o : Operand)
  | binop (bop : BinOp) (o₀ o₁ : Operand)
  | mutBorrow (p : Place)
  | sharedBorrow (p : Place)
  | reservedBorrow (p : Place)
  | rawPtr (p : Place)
  deriving DecidableEq, Repr, Inhabited

/-- Function identifier (`f ∈ FunName`). -/
abbrev FunName := String

/-- Statements (`s` in Figure 1 & Figure 12). -/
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
  | call (dest : Place) (fnName : FunName) (args : List Operand)
  deriving DecidableEq, Repr, Inhabited

/--Top-level function declaration
    `fn f<regions>(params) (locals) (retVar : retTy) { body }` (Figure 12 of arXiv:2404.02680). -/
structure FunDecl where
  name : FunName
  regions : List RegionVar := []
  params : List (Var × Ty)
  locals : List (Var × Ty)
  retVar : Var
  retTy : Ty
  body : Stmt
  deriving DecidableEq, Repr, Inhabited

/-- A program is a list of function declarations (`Prog`). -/
abbrev Prog := List FunDecl

/-- Look up a function declaration by name in a program. -/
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

/-- Unified runtime values (`v` in LLBC / HLPL / HLPL+):
    - LLBC constructs: `loanMut`, `borrowMut`, `loanShr`, `borrowShr`, `borrowRes`
    - HLPL constructs: `loc` (`loc ℓ v`), `ptr` (`ptr ℓ`) -/
inductive Val where
  | lit (l : Lit)
  | left (v : Val) (τ₁ : Ty := .unit)
  | right (v : Val) (τ₀ : Ty := .unit)
  | pair (v₀ v₁ : Val)
  | bot (τ : Ty := .int)
  | loanMut (ℓ : Loan) (τ : Ty := .int)
  | borrowMut (ℓ : Loan) (v : Val)
  | loanShr (ℓ : Loan) (v : Val)
  | borrowShr (ℓ : Loan)
  | borrowRes (ℓ : Loan)
  | loc (ℓ : Loan) (v : Val)
  | ptr (ℓ : Loan)
  | rawPtr (bi : Nat) (off : Nat)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Val.true : Val := .lit (.bool Bool.true)
@[match_pattern] abbrev Val.false : Val := .lit (.bool Bool.false)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)

namespace Val

/-- Size of a runtime value in low-level `PL` memory cells (`sizeof` in Figure 31 of arXiv:2404.02680). -/
def sizeof : Val → Nat
  | .lit _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => 1
  | .bot τ | .loanMut _ τ => τ.sizeof
  | .pair v₀ v₁ => v₀.sizeof + v₁.sizeof
  | .left v τ₁ => 1 + max v.sizeof τ₁.sizeof
  | .right v τ₀ => 1 + max τ₀.sizeof v.sizeof
  | .loanShr _ v | .loc _ v => v.sizeof

theorem sizeof_pos (v : Val) : 1 ≤ v.sizeof := by
  induction v <;> simp [sizeof, Ty.sizeof_pos] <;> omega

/-- Pure LLBC value: contains no `loc` or `ptr`. -/
def isLLBC : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isLLBC
  | .pair v₀ v₁ => v₀.isLLBC && v₁.isLLBC
  | .loc _ _ | .ptr _ => Bool.false

/-- Pure HLPL value: contains no loans or borrows (`loan^{s,m}`, `borrow^{s,m,r}`). -/
def isHLPL : Val → Bool
  | .lit _ | .bot _ | .ptr _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .loc _ v => v.isHLPL
  | .pair v₀ v₁ => v₀.isHLPL && v₁.isHLPL
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ | .borrowRes _ => Bool.false

/-- `⊥, loan^{s,m}, borrow^r ∉ v`: LLBC condition for `E-Move` and `E-MutBorrow`. -/
def canTakeMutBor : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.canTakeMutBor
  | .pair v₀ v₁ => v₀.canTakeMutBor && v₁.canTakeMutBor

/-- `⊥, loc ∉ v`: HLPL condition for `HLPL-E-Move`. -/
def canMoveHLPL : Val → Bool
  | .bot _ | .loc _ _ => Bool.false
  | .lit _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.canMoveHLPL
  | .pair v₀ v₁ => v₀.canMoveHLPL && v₁.canMoveHLPL

/-- `⊥, loan^{s,m}, borrow^r, loc ∉ v`: HLPL+ condition for `HLPL+-E-Move`. -/
def canMoveHLPLPlus : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ | .loc _ _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canMoveHLPLPlus
  | .pair v₀ v₁ => v₀.canMoveHLPLPlus && v₁.canMoveHLPLPlus

/-- Mode-indexed move validity predicate (`E-Move` / `HLPL-E-Move` / `HLPL+-E-Move`). -/
def canMove : LangMode → Val → Bool
  | .llbc => canTakeMutBor
  | .hlpl => canMoveHLPL
  | .hlplPlus => canMoveHLPLPlus

/-- `⊥, loan^m, borrow^r ∉ v`: value can be shared-borrowed or reserved-borrowed
    (`E-SharedBorrow`, `E-ReservedBorrow`). -/
def canTakeImmBor : Val → Bool
  | .bot _ | .loanMut _ _ | .borrowRes _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- `loan^{s,m}, borrow^r ∉ v`: value inside a mutable borrow can be ended or activated
    (`Reorg-End-MutBorrow`, `Reorg-Activate-Reserved`). -/
def canEndMutBor : Val → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ => Bool.false
  | .lit _ | .bot _ | .borrowShr _ | .ptr _ | .rawPtr _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `HLPL+-E-Assign`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .left v _ | .right v _ | .loc _ v => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .bot _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => Bool.false

/-- Whether `v` contains any `loc ℓ v'` subvalue, used in `HLPL-E-Assign`. -/
def containsLoc : Val → Bool
  | .loc _ _ => Bool.true
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLoc
  | .pair v₀ v₁ => v₀.containsLoc || v₁.containsLoc

/-- Whether `v` has an outer `loc ℓ v'` (a location not nested under `borrow^m`),
    used in `HLPL+-E-Assign`. On pure `HLPL` values (which contain no `borrow^m`),
    this coincides with `containsLoc`. -/
def hasOuterLoc : Val → Bool
  | .loc _ _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasOuterLoc
  | .pair v₀ v₁ => v₀.hasOuterLoc || v₁.hasOuterLoc
  | .lit _ | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => Bool.false

/-- Mode-indexed condition for overwriting `v_p` in `E-Assign` / `HLPL-E-Assign` / `HLPL+-E-Assign`. -/
def canOverwriteInAssign : LangMode → Val → Bool
  | .llbc, v => !v.hasOuterLoan
  | .hlpl, v => !v.containsLoc
  | .hlplPlus, v => !v.hasOuterLoan && !v.hasOuterLoc

/-- Whether identifier `ℓ` appears anywhere in `v` (in any loan, borrow, loc, or ptr construct). -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot _ | .rawPtr _ _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' | .borrowRes ℓ' | .ptr ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v | .loc ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right v _ => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `borrow^s ℓ` or `borrow^r ℓ` appears anywhere in `v`. -/
def containsBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .lit _ | .bot _ | .loanMut _ _ | .ptr _ | .rawPtr _ _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ

/-- Whether `ptr ℓ` appears anywhere in `v`. -/
def containsPtr (ℓ : Loan) : Val → Bool
  | .ptr ℓ' => ℓ == ℓ'
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .rawPtr _ _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.containsPtr ℓ
  | .pair v₀ v₁ => v₀.containsPtr ℓ || v₁.containsPtr ℓ

/-- Whether `loc ℓ v'` (for some `v'`) appears anywhere in `v`. -/
def containsLocId (ℓ : Loan) : Val → Bool
  | .loc ℓ' v => (ℓ == ℓ') || v.containsLocId ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLocId ℓ
  | .pair v₀ v₁ => v₀.containsLocId ℓ || v₁.containsLocId ℓ

/-- Whether identifier `ℓ` appears in any loan, borrow, or location in `v` (excluding `ptr ℓ`). -/
def containsNonPtrLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot _ | .ptr _ | .rawPtr _ _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v | .loc ℓ' v => (ℓ == ℓ') || v.containsNonPtrLoan ℓ
  | .left v _ | .right v _ => v.containsNonPtrLoan ℓ
  | .pair v₀ v₁ => v₀.containsNonPtrLoan ℓ || v₁.containsNonPtrLoan ℓ

/-- Strip outer `loan^s` and `loc` wrappers (used in `E-Match`). -/
def stripLoansAndLocs : Val → Val
  | .loanShr _ v | .loc _ v => v.stripLoansAndLocs
  | v => v

@[simp]
theorem sizeof_stripLoansAndLocs (v : Val) :
    v.stripLoansAndLocs.sizeof = v.sizeof := by
  induction v <;> simp_all [stripLoansAndLocs, sizeof]

/-- Substitute identifier `ℓ_new` for `ℓ_old` (`[ℓ_new / ℓ_old] v`, used in `Le-Merge-Locs`). -/
def substLoan (ℓ_new ℓ_old : Loan) : Val → Val
  | .lit l => .lit l
  | .bot τ => .bot τ
  | .left v τ₁ => .left (v.substLoan ℓ_new ℓ_old) τ₁
  | .right v τ₀ => .right (v.substLoan ℓ_new ℓ_old) τ₀
  | .pair v₀ v₁ => .pair (v₀.substLoan ℓ_new ℓ_old) (v₁.substLoan ℓ_new ℓ_old)
  | .loanMut ℓ τ => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .borrowMut ℓ v => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ v => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .borrowRes ℓ => .borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .loc ℓ v => .loc (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .ptr ℓ => .ptr (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .rawPtr bi off => .rawPtr bi off

@[simp]
theorem sizeof_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).sizeof = v.sizeof := by
  induction v <;> simp_all [substLoan, sizeof]

/-- Computable copy of a `Val` (strips shared loans and locations; fails on `⊥`, `loan^m`, `borrow^m`, `borrow^r`). -/
def copy : Val → Option Val
  | .lit l => some (.lit l)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .ptr ℓ => some (.ptr ℓ)
  | .rawPtr bi off => some (.rawPtr bi off)
  | .loanShr _ v => v.copy
  | .loc _ v => v.copy
  | .left v τ₁ => v.copy.map (fun v' => .left v' τ₁)
  | .right v τ₀ => v.copy.map (fun v' => .right v' τ₀)
  | .pair v₀ v₁ =>
    match v₀.copy, v₁.copy with
    | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
    | _, _ => none
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ => none

/-- Number of occurrences of `borrow^s ℓ` or `borrow^r ℓ` in `v`. -/
def countBorrowShrRes (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.countBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.countBorrowShrRes ℓ + v₁.countBorrowShrRes ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .ptr _ | .rawPtr _ _ => 0

end Val

/-- Copy judgment `⊢ copy v = v'`
    (Figure 3 of `pdf/rules.pdf` and `Copy-Loc`, `Copy-Ptr` in Figure 21 of arXiv:2404.02680). -/
inductive CopyVal : Val → Val → Prop where
  /-- `Copy-Scalar`: `v` is a literal value (boolean, integer, unit). -/
  | scalar (l : Lit) :
      CopyVal (.lit l) (.lit l)

  /-- `Copy-SharedBorrow`: `⊢ copy (borrow^s ℓ) = borrow^s ℓ`. -/
  | sharedBorrow (ℓ : Loan) :
      CopyVal (.borrowShr ℓ) (.borrowShr ℓ)

  /-- `Copy-Ptr`: `⊢ copy (ptr ℓ) = ptr ℓ` (HLPL / HLPL+). -/
  | ptr (ℓ : Loan) :
      CopyVal (.ptr ℓ) (.ptr ℓ)

  /-- `Copy-RawPtr`: `⊢ copy (rawPtr bi off) = rawPtr bi off`. -/
  | rawPtr (bi off : Nat) :
      CopyVal (.rawPtr bi off) (.rawPtr bi off)

  /-- `Copy-SharedLoan`: `⊢ copy v = v'` implies `⊢ copy (loan^s ℓ v) = v'`. -/
  | sharedLoan {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.loanShr ℓ v) v'

  /-- `Copy-Loc`: `⊢ copy v = v'` implies `⊢ copy (loc ℓ v) = v'` (HLPL / HLPL+). -/
  | loc {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.loc ℓ v) v'

  /-- `Copy-Sum` (`Left` case): `⊢ copy v = v'` implies `⊢ copy (Left v) = Left v'`. -/
  | sumLeft {v v' : Val} {τ₁ : Ty}
      (hcopy : CopyVal v v') :
      CopyVal (.left v τ₁) (.left v' τ₁)

  /-- `Copy-Sum` (`Right` case): `⊢ copy v = v'` implies `⊢ copy (Right v) = Right v'`. -/
  | sumRight {v v' : Val} {τ₀ : Ty}
      (hcopy : CopyVal v v') :
      CopyVal (.right v τ₀) (.right v' τ₀)

  /-- `Copy-Pair`: `⊢ copy v₀ = v'₀` and `⊢ copy v₁ = v'₁` implies `⊢ copy (v₀, v₁) = (v'₀, v'₁)`. -/
  | pair {v₀ v'₀ v₁ v'₁ : Val}
      (hcopy₀ : CopyVal v₀ v'₀)
      (hcopy₁ : CopyVal v₁ v'₁) :
      CopyVal (.pair v₀ v₁) (.pair v'₀ v'₁)

theorem CopyVal.sizeof_eq {v v' : Val} (h : CopyVal v v') : v'.sizeof = v.sizeof := by
  induction h <;> simp_all [Val.sizeof]

theorem CopyVal.iff_copy {v v' : Val} : CopyVal v v' ↔ v.copy = some v' := by
  refine ⟨fun h => by induction h <;> simp_all [Val.copy], ?_⟩
  induction v generalizing v' <;> simp [Val.copy]
  · rintro rfl; exact .scalar _
  · rintro w hw rfl; exact .sumLeft (by solve_by_elim)
  · rintro w hw rfl; exact .sumRight (by solve_by_elim)
  · intro h; split at h <;> simp at h; subst h; exact .pair (by solve_by_elim) (by solve_by_elim)
  · intro h; exact .sharedLoan (by solve_by_elim)
  · rintro rfl; exact .sharedBorrow _
  · intro h; exact .loc (by solve_by_elim)
  · rintro rfl; exact .ptr _
  · rintro rfl; exact .rawPtr _ _

end LeanDev.LLBC
