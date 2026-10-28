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

/-- Environment binding identifier (`id ::= x | _x`). -/
inductive Ident where
  | var (x : Var)
  | unnamed (i : Unnamed)
  deriving DecidableEq, Repr, Inhabited, Ord

instance : Std.TransOrd Ident where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp [compare, instOrdIdent.ord]
    · exact String.instTransOrd.eq_swap
    · exact Nat.instTransOrd.eq_swap
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compare, instOrdIdent.ord] at *
    · exact String.instTransOrd.isLE_trans hab hbc
    · exact Nat.instTransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd Ident where
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> simp [compare, instOrdIdent.ord] at *
    · exact String.instLawfulEqOrd.eq_of_compare h
    · exact Nat.instLawfulEqOrd.eq_of_compare h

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
  deriving DecidableEq, Repr, Inhabited

namespace Ty

/-- Size of a type in low-level `PL` memory cells (`sizeof` in Figure 26 of arXiv:2404.02680). -/
def sizeof : Ty → Nat
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ => 1
  | .pair τ₀ τ₁ => τ₀.sizeof + τ₁.sizeof
  | .sum τ₀ τ₁ => 1 + max τ₀.sizeof τ₁.sizeof

theorem sizeof_pos (τ : Ty) : 1 ≤ τ.sizeof := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => simp [sizeof]
  | pair τ₀ τ₁ ih₀ ih₁ => simp only [sizeof]; omega
  | sum τ₀ τ₁ _ _ => simp only [sizeof]; omega

/-- Cell offset of the second component of a pair type (`sizeof(τ₀)` for `τ₀ × τ₁`). -/
def fstSize : Ty → Nat
  | .pair τ₀ _ => τ₀.sizeof
  | _ => 1

/-- Pointee type of a reference type. -/
def derefTy : Ty → Ty
  | .ref _ τ | .refMut _ τ => τ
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

/-! ## Call-Site Variable Renaming (`shiftVar`, `renameVars`, `shiftVars`) -/

/-- Shift a program variable name `x` by prepending `k` copies of `'$'`. -/
def shiftVar (k : Nat) (x : Var) : Var :=
  match k with
  | 0 => x
  | k + 1 => String.ofList (List.replicate (k + 1) '$' ++ x.toList)

@[simp]
theorem shiftVar_zero (x : Var) : shiftVar 0 x = x := rfl

@[simp]
theorem shiftVar_toList (k : Nat) (x : Var) :
    (shiftVar k x).toList = List.replicate k '$' ++ x.toList := by
  cases k <;> simp [shiftVar]

@[simp]
theorem shiftVar_length (k : Nat) (x : Var) :
    (shiftVar k x).toList.length = k + x.toList.length := by
  rw [shiftVar_toList, List.length_append, List.length_replicate]

theorem shiftVar_inj (k : Nat) {x y : Var} :
    shiftVar k x = shiftVar k y ↔ x = y := by
  constructor
  · intro h
    have hlist : (shiftVar k x).toList = (shiftVar k y).toList := congrArg String.toList h
    rw [shiftVar_toList, shiftVar_toList, List.append_cancel_left_eq] at hlist
    exact String.ext_iff.mpr hlist
  · intro h; subst h; rfl

/-- Rename program variables in a `Place`. -/
def Place.renameVars (ren : Var → Var) : Place → Place
  | .var x τ => .var (ren x) τ
  | .deref p => .deref (p.renameVars ren)
  | .proj p f => .proj (p.renameVars ren) f

@[simp]
theorem Place.ty_renameVars (ren : Var → Var) (p : Place) :
    (p.renameVars ren).ty = p.ty := by
  induction p with
  | var _ _ => rfl
  | deref _ ih | proj _ _ ih => simp [Place.renameVars, Place.ty, ih]

@[simp]
theorem Place.renameVars_id (p : Place) :
    p.renameVars (fun x => x) = p := by
  induction p with
  | var _ _ => rfl
  | deref _ ih | proj _ _ ih => simp [Place.renameVars, ih]

/-- Rename program variables in an `Operand`. -/
def Operand.renameVars (ren : Var → Var) : Operand → Operand
  | .move p => .move (p.renameVars ren)
  | .copy p => .copy (p.renameVars ren)
  | .lit l => .lit l
  | .left op τ₁ => .left (op.renameVars ren) τ₁
  | .right op τ₀ => .right (op.renameVars ren) τ₀
  | .pair op₀ op₁ => .pair (op₀.renameVars ren) (op₁.renameVars ren)

@[simp]
theorem Operand.renameVars_id (op : Operand) :
    op.renameVars (fun x => x) = op := by
  induction op with
  | move _ | copy _ | lit _ => simp [Operand.renameVars]
  | left _ _ ih | right _ _ ih => simp [Operand.renameVars, ih]
  | pair _ _ ih₀ ih₁ => simp [Operand.renameVars, ih₀, ih₁]

/-- Rename program variables in an `Rval`. -/
def Rval.renameVars (ren : Var → Var) : Rval → Rval
  | .op o => .op (o.renameVars ren)
  | .unop uop o => .unop uop (o.renameVars ren)
  | .binop bop o₀ o₁ => .binop bop (o₀.renameVars ren) (o₁.renameVars ren)
  | .mutBorrow p => .mutBorrow (p.renameVars ren)
  | .sharedBorrow p => .sharedBorrow (p.renameVars ren)
  | .reservedBorrow p => .reservedBorrow (p.renameVars ren)
  | .rawPtr p => .rawPtr (p.renameVars ren)

@[simp]
theorem Rval.renameVars_id (rv : Rval) :
    rv.renameVars (fun x => x) = rv := by
  cases rv <;> simp [Rval.renameVars]

/-- Rename program variables in a `Stmt`. -/
def Stmt.renameVars (ren : Var → Var) : Stmt → Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (s₀.renameVars ren) (s₁.renameVars ren)
  | .assign p rv => .assign (p.renameVars ren) (rv.renameVars ren)
  | .ite cond s₀ s₁ => .ite (cond.renameVars ren) (s₀.renameVars ren) (s₁.renameVars ren)
  | .matchSum p s₀ s₁ => .matchSum (p.renameVars ren) (s₀.renameVars ren) (s₁.renameVars ren)
  | .output p => .output (p.renameVars ren)
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (s.renameVars ren)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args =>
    .call (dest.renameVars ren) fnName (args.map (Operand.renameVars ren))

@[simp]
theorem Stmt.renameVars_id (s : Stmt) :
    s.renameVars (fun x => x) = s := by
  induction s with
  | skip | ret | panic | brk _ | cont _ => rfl
  | assign _ _ | output _ => simp [Stmt.renameVars]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [Stmt.renameVars, ih₀, ih₁]
  | loop _ ih => simp [Stmt.renameVars, ih]
  | call _ _ args =>
    simp only [Stmt.renameVars, Place.renameVars_id, call.injEq, true_and]
    induction args with
    | nil => rfl
    | cons a as ih => simp [ih]

/-- Rename all declared variables (`params`, `locals`, `retVar`) and body occurrences in `fd`. -/
def FunDecl.renameVars (ren : Var → Var) (fd : FunDecl) : FunDecl :=
  { fd with
    params := fd.params.map (fun (x, τ) => (ren x, τ))
    locals := fd.locals.map (fun (x, τ) => (ren x, τ))
    retVar := ren fd.retVar
    body := fd.body.renameVars ren }

@[simp]
theorem FunDecl.renameVars_id (fd : FunDecl) :
    fd.renameVars (fun x => x) = fd := by
  cases fd
  simp [FunDecl.renameVars]

/-- Shift all variables in `fd` by `k` (identity when `k = 0`). -/
def FunDecl.shiftVars (k : Nat) (fd : FunDecl) : FunDecl :=
  match k with
  | 0 => fd
  | k + 1 => fd.renameVars (shiftVar (k + 1))

@[simp]
theorem FunDecl.shiftVars_zero (fd : FunDecl) : fd.shiftVars 0 = fd := rfl

theorem FunDecl.shiftVars_eq_renameVars (k : Nat) (fd : FunDecl) :
    fd.shiftVars k = fd.renameVars (shiftVar k) := by
  cases k with
  | zero => exact (FunDecl.renameVars_id fd).symm
  | succ k => rfl

@[simp] theorem FunDecl.shiftVars_name (k : Nat) (fd : FunDecl) : (fd.shiftVars k).name = fd.name := by
  cases k <;> rfl
@[simp] theorem FunDecl.shiftVars_regions (k : Nat) (fd : FunDecl) : (fd.shiftVars k).regions = fd.regions := by
  cases k <;> rfl
@[simp] theorem FunDecl.shiftVars_retTy (k : Nat) (fd : FunDecl) : (fd.shiftVars k).retTy = fd.retTy := by
  cases k <;> rfl
theorem FunDecl.shiftVars_retVar (k : Nat) (fd : FunDecl) : (fd.shiftVars k).retVar = shiftVar k fd.retVar := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
theorem FunDecl.shiftVars_params (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params = fd.params.map (fun (x, τ) => (shiftVar k x, τ)) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
theorem FunDecl.shiftVars_locals (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).locals = fd.locals.map (fun (x, τ) => (shiftVar k x, τ)) := by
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
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Val.true : Val := .lit (.bool Bool.true)
@[match_pattern] abbrev Val.false : Val := .lit (.bool Bool.false)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)

namespace Val

/-- Size of a runtime value in low-level `PL` memory cells (`sizeof` in Figure 31 of arXiv:2404.02680). -/
def sizeof : Val → Nat
  | .lit _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => 1
  | .bot τ | .loanMut _ τ => τ.sizeof
  | .pair v₀ v₁ => v₀.sizeof + v₁.sizeof
  | .left v τ₁ => 1 + max v.sizeof τ₁.sizeof
  | .right v τ₀ => 1 + max τ₀.sizeof v.sizeof
  | .loanShr _ v | .loc _ v => v.sizeof

theorem sizeof_pos (v : Val) : 1 ≤ v.sizeof := by
  induction v with
  | lit _ | borrowMut _ _ | borrowShr _ | borrowRes _ | ptr _ => simp [sizeof]
  | bot τ | loanMut _ τ => exact τ.sizeof_pos
  | pair v₀ v₁ ih₀ ih₁ => simp only [sizeof]; omega
  | left v τ₁ _ | right v τ₀ _ => simp only [sizeof]; omega
  | loanShr _ v ih | loc _ v ih => exact ih

/-- Pure LLBC value: contains no `loc` or `ptr`. -/
def isLLBC : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isLLBC
  | .pair v₀ v₁ => v₀.isLLBC && v₁.isLLBC
  | .loc _ _ | .ptr _ => Bool.false

/-- Pure HLPL value: contains no loans or borrows (`loan^{s,m}`, `borrow^{s,m,r}`). -/
def isHLPL : Val → Bool
  | .lit _ | .bot _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .loc _ v => v.isHLPL
  | .pair v₀ v₁ => v₀.isHLPL && v₁.isHLPL
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ | .borrowRes _ => Bool.false

/-- `⊥, loan^{s,m}, borrow^r ∉ v`: LLBC condition for `E-Move` and `E-MutBorrow`. -/
def canTakeMutBor : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.canTakeMutBor
  | .pair v₀ v₁ => v₀.canTakeMutBor && v₁.canTakeMutBor

/-- `⊥, loc ∉ v`: HLPL condition for `HLPL-E-Move`. -/
def canMoveHLPL : Val → Bool
  | .bot _ | .loc _ _ => Bool.false
  | .lit _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.canMoveHLPL
  | .pair v₀ v₁ => v₀.canMoveHLPL && v₁.canMoveHLPL

/-- `⊥, loan^{s,m}, borrow^r, loc ∉ v`: HLPL+ condition for `HLPL+-E-Move`. -/
def canMoveHLPLPlus : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ | .loc _ _ => Bool.false
  | .lit _ | .borrowShr _ | .ptr _ => Bool.true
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
  | .lit _ | .borrowShr _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- `loan^{s,m}, borrow^r ∉ v`: value inside a mutable borrow can be ended or activated
    (`Reorg-End-MutBorrow`, `Reorg-Activate-Reserved`). -/
def canEndMutBor : Val → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ => Bool.false
  | .lit _ | .bot _ | .borrowShr _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `HLPL+-E-Assign`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .left v _ | .right v _ | .loc _ v => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .bot _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false

/-- Whether `v` contains any `loc ℓ v'` subvalue, used in `HLPL-E-Assign`. -/
def containsLoc : Val → Bool
  | .loc _ _ => Bool.true
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLoc
  | .pair v₀ v₁ => v₀.containsLoc || v₁.containsLoc

/-- Whether `v` has an outer `loc ℓ v'` (a location not nested under `borrow^m`),
    used in `HLPL+-E-Assign`. On pure `HLPL` values (which contain no `borrow^m`),
    this coincides with `containsLoc`. -/
def hasOuterLoc : Val → Bool
  | .loc _ _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasOuterLoc
  | .pair v₀ v₁ => v₀.hasOuterLoc || v₁.hasOuterLoc
  | .lit _ | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false

/-- Mode-indexed condition for overwriting `v_p` in `E-Assign` / `HLPL-E-Assign` / `HLPL+-E-Assign`. -/
def canOverwriteInAssign : LangMode → Val → Bool
  | .llbc, v => !v.hasOuterLoan
  | .hlpl, v => !v.containsLoc
  | .hlplPlus, v => !v.hasOuterLoan && !v.hasOuterLoc

/-- Whether identifier `ℓ` appears anywhere in `v` (in any loan, borrow, loc, or ptr construct). -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' | .borrowRes ℓ' | .ptr ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v | .loc ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right v _ => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `borrow^s ℓ` or `borrow^r ℓ` appears anywhere in `v`. -/
def containsBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .lit _ | .bot _ | .loanMut _ _ | .ptr _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ

/-- Whether `ptr ℓ` appears anywhere in `v`. -/
def containsPtr (ℓ : Loan) : Val → Bool
  | .ptr ℓ' => ℓ == ℓ'
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.containsPtr ℓ
  | .pair v₀ v₁ => v₀.containsPtr ℓ || v₁.containsPtr ℓ

/-- Whether `loc ℓ v'` (for some `v'`) appears anywhere in `v`. -/
def containsLocId (ℓ : Loan) : Val → Bool
  | .loc ℓ' v => (ℓ == ℓ') || v.containsLocId ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLocId ℓ
  | .pair v₀ v₁ => v₀.containsLocId ℓ || v₁.containsLocId ℓ

/-- Whether identifier `ℓ` appears in any loan, borrow, or location in `v` (excluding `ptr ℓ`). -/
def containsNonPtrLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot _ | .ptr _ => Bool.false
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

@[simp]
theorem sizeof_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).sizeof = v.sizeof := by
  induction v <;> simp_all [substLoan, sizeof]

end Val

end LeanDev.LLBC
