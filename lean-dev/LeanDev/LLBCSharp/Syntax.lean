/-
  Standalone Syntax and Semantic Domains for LLBC, LLBC+, and LLBC#
  (Figure 1 of `pdf/rules.pdf` and Figures 8, 9, 10, 35 of arXiv:2404.02680).

  This module defines a standalone copy of the LLBC AST and values extended with
  symbolic values (`σ : τ`), ignored abstraction placeholders (`_`), and region
  abstractions (`A_id { vals }`) for symbolic borrow checking (`LLBC#`) and the
  hybrid simulation language (`LLBC+`).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances

namespace LeanDev.LLBCSharp

/-- Language mode selector for the symbolic borrow-checking semantics:
    - `llbc`: Concrete Low-Level Borrow Calculus (`pdf/rules.pdf`)
    - `llbcPlus`: Hybrid concrete/symbolic language `LLBC+` used in the simulation proof
    - `llbcSharp`: Symbolic borrow-checking language `LLBC#` (Section 4 & Appendix C of arXiv:2404.02680) -/
inductive SymMode where
  | llbc
  | llbcPlus
  | llbcSharp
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

/-- Loan identifier (`ℓ ∈ Loan`). -/
abbrev Loan := Nat

/-- Symbolic value identifier (`σ ∈ SymId`). -/
abbrev SymId := Nat

/-- Region abstraction identifier (`A_id ∈ AbsId`). -/
abbrev AbsId := Nat

/-- Region (lifetime) identifier (`ρ ∈ RegionVar`). -/
abbrev RegionVar := Nat

/-- Pair and sum projections (`f ::= fst | snd | left | right`). -/
inductive Field where
  | fst
  | snd
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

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

/-- Whether region `ρ` appears in type `τ` (`ρ ∈ τ` in Figure 41). -/
def containsRegion (ρ : RegionVar) : Ty → Bool
  | .bool | .int | .unit => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.containsRegion ρ || τ₁.containsRegion ρ
  | .ref ρ' τ | .refMut ρ' τ => (ρ == ρ') || τ.containsRegion ρ

/-- Whether `τ` contains any reference type (`&^ρ τ` or `&^ρ mut τ`, Figures 41–43). -/
def hasBorrows : Ty → Bool
  | .bool | .int | .unit => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasBorrows || τ₁.hasBorrows
  | .ref _ _ | .refMut _ _ => Bool.true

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

/-- Root variable of a place `p`. -/
def rootVar : Place → Var
  | .var x _ => x
  | .deref p => p.rootVar
  | .proj p _ => p.rootVar

@[simp] theorem rootVar_var (x : Var) (τ : Ty) : (Place.var x τ).rootVar = x := rfl
@[simp] theorem rootVar_deref (p : Place) : (Place.deref p).rootVar = p.rootVar := rfl
@[simp] theorem rootVar_proj (p : Place) (f : Field) : (Place.proj p f).rootVar = p.rootVar := rfl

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

/-- Assignable rvalues (`rv ::= op | uop op | op₀ bop op₁ | &mut p | &p | &reserved p | &raw p`). -/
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

/-- Top-level function declaration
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

/-- Whether an operand mentions variable `x`. -/
def Operand.mentionsVar (x : Var) : Operand → Bool
  | .move p | .copy p => p.rootVar == x
  | .lit _ => Bool.false
  | .left o _ | .right o _ => o.mentionsVar x
  | .pair o₀ o₁ => o₀.mentionsVar x || o₁.mentionsVar x

@[simp]
theorem Place.rootVar_renameVars (ren : Var → Var) (p : Place) :
    (p.renameVars ren).rootVar = ren p.rootVar := by
  induction p <;> simp [Place.renameVars, Place.rootVar, *]

theorem Operand.mentionsVar_renameVars_of_injective {f : Var → Var} (hinj : Function.Injective f)
    (x : Var) (op : Operand) :
    (op.renameVars f).mentionsVar (f x) = op.mentionsVar x := by
  induction op with
  | move p | copy p =>
    simp only [renameVars, mentionsVar, Place.rootVar_renameVars]
    by_cases h : p.rootVar = x
    · subst h; simp
    · have hne : f p.rootVar ≠ f x := fun h' => h (hinj h')
      simp [beq_false_of_ne h, beq_false_of_ne hne]
  | lit _ => rfl
  | left o _ ih | right o _ ih => simp [renameVars, mentionsVar, ih]
  | pair o₀ o₁ ih₀ ih₁ => simp [renameVars, mentionsVar, ih₀, ih₁]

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
@[simp] theorem FunDecl.shiftVars_retVar (k : Nat) (fd : FunDecl) : (fd.shiftVars k).retVar = shiftVar k fd.retVar := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
@[simp] theorem FunDecl.shiftVars_params (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params = fd.params.map (fun (x, τ) => (shiftVar k x, τ)) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
@[simp] theorem FunDecl.shiftVars_locals (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).locals = fd.locals.map (fun (x, τ) => (shiftVar k x, τ)) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl
@[simp] theorem FunDecl.shiftVars_body (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).body = fd.body.renameVars (shiftVar k) := by
  rw [FunDecl.shiftVars_eq_renameVars]; rfl

@[simp]
theorem FunDecl.shiftVars_params_length (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params.length = fd.params.length := by
  simp [FunDecl.shiftVars_params]

@[simp]
theorem FunDecl.shiftVars_params_snd (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params.map Prod.snd = fd.params.map Prod.snd := by
  simp [FunDecl.shiftVars_params, List.map_map]

@[simp]
theorem FunDecl.shiftVars_locals_snd (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).locals.map Prod.snd = fd.locals.map Prod.snd := by
  simp [FunDecl.shiftVars_locals, List.map_map]

/-- Statement evaluation outcomes (`r ::= () | return | panic | break i | continue i`). -/
inductive Outcome where
  | unit
  | ret
  | panic
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime and symbolic values (`v` in Figure 35 of arXiv:2404.02680):
    - Concrete LLBC constructs: `lit`, `left`, `right`, `pair`, `bot`, `loanMut`, `borrowMut`,
      `loanShr`, `borrowShr`, `borrowRes`
    - Symbolic value: `sym σ τ` (`σ : τ`)
    - Ignored placeholder in region abstractions: `ignored` (`_`) -/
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
  | sym (σ : SymId) (τ : Ty)
  | ignored (τ : Ty := .int)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Val.true : Val := .lit (.bool Bool.true)
@[match_pattern] abbrev Val.false : Val := .lit (.bool Bool.false)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)

namespace Val

/-- Size of a runtime or symbolic value in low-level `PL` memory cells (`sizeof` in Figure 31 of arXiv:2404.02680). -/
def sizeof : Val → Nat
  | .lit _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ => 1
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => τ.sizeof
  | .pair v₀ v₁ => v₀.sizeof + v₁.sizeof
  | .left v τ₁ => 1 + max v.sizeof τ₁.sizeof
  | .right v τ₀ => 1 + max τ₀.sizeof v.sizeof
  | .loanShr _ v => v.sizeof

theorem sizeof_pos (v : Val) : 1 ≤ v.sizeof := by
  induction v with
  | lit _ | borrowMut _ _ | borrowShr _ | borrowRes _ => simp [sizeof]
  | bot τ | loanMut _ τ | sym _ τ | ignored τ => exact τ.sizeof_pos
  | pair v₀ v₁ ih₀ ih₁ => simp only [sizeof]; omega
  | left v τ₁ _ | right v τ₀ _ => simp only [sizeof]; omega
  | loanShr _ v ih => exact ih

/-- Pure concrete LLBC value: contains no symbolic values `sym` and no `ignored` placeholders `_`. -/
def isConcrete : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isConcrete
  | .pair v₀ v₁ => v₀.isConcrete && v₁.isConcrete
  | .sym _ _ | .ignored _ => Bool.false

/-- Environment value: contains no `ignored` placeholder `_` (which only occurs in abstractions). -/
def isEnvVal : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isEnvVal
  | .pair v₀ v₁ => v₀.isEnvVal && v₁.isEnvVal
  | .ignored _ => Bool.false

/-- `⊥, loan^{s,m}, borrow^r ∉ v`: condition for `E-Move` and `E-MutBorrow`. -/
def canTakeMutBor : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ | .ignored _ => Bool.false
  | .lit _ | .borrowShr _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canTakeMutBor
  | .pair v₀ v₁ => v₀.canTakeMutBor && v₁.canTakeMutBor

/-- Alias for `canTakeMutBor` used in `E-Move`. -/
abbrev canMove : Val → Bool := canTakeMutBor

/-- `⊥, loan^{s,m}, ignored ∉ v`: condition for rvalue/stack values (`AssignWrite` / `AssignSwapVar`). -/
def canBeRval : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .ignored _ => Bool.false
  | .lit _ | .borrowShr _ | .borrowRes _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canBeRval
  | .pair v₀ v₁ => v₀.canBeRval && v₁.canBeRval

/-- `⊥, loan^m, borrow^r ∉ v`: condition for `E-SharedBorrow` and `E-ReservedBorrow`. -/
def canTakeImmBor : Val → Bool
  | .bot _ | .loanMut _ _ | .borrowRes _ | .ignored _ => Bool.false
  | .lit _ | .borrowShr _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- `loan^{s,m}, borrow^r ∉ v`: condition for `Reorg-End-MutBorrow` and `Reorg-Activate-Reserved`. -/
def canEndMutBor : Val → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ | .ignored _ => Bool.false
  | .lit _ | .bot _ | .borrowShr _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `Le-MoveValue`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .left v _ | .right v _ => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .bot _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false

/-- Condition for overwriting `v_p` in `E-Assign` (`¬ v_p.hasOuterLoan`). -/
def canOverwriteInAssign (v : Val) : Bool :=
  !v.hasOuterLoan

/-- `no borrows, loans ∈ v` (used in `Reorg-End-Abstraction`, `ToAbs-Empty`, `Le-Abs-ClearValue`). -/
def hasNoLoansOrBorrows : Val → Bool
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ => v.hasNoLoansOrBorrows
  | .pair v₀ v₁ => v₀.hasNoLoansOrBorrows && v₁.hasNoLoansOrBorrows
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ | .borrowRes _ => Bool.false

/-- `no borrows ∈ v` (used in `ProjInput-Mut`, Figure 41). -/
def hasNoBorrows : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasNoBorrows
  | .pair v₀ v₁ => v₀.hasNoBorrows && v₁.hasNoBorrows
  | .borrowMut _ _ | .borrowShr _ | .borrowRes _ => Bool.false

/-- `no borrows, ⊥, ignored ∈ v` (used in `ToAbs-MutBorrow`, Figure 38). -/
def hasNoBorrowsOrBot : Val → Bool
  | .lit _ | .loanMut _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasNoBorrowsOrBot
  | .pair v₀ v₁ => v₀.hasNoBorrowsOrBot && v₁.hasNoBorrowsOrBot
  | .bot _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => Bool.false

/-- `borrow^{s,m,r}, loan^{s,m}, ⊥ ∉ v` (used in `Le-ToSymbolic`, `Le-Reborrow-SharedLoan`,
    `Le-Reborrow-SharedBorrow`, Figures 8 & 37). -/
def isPlainVal : Val → Bool
  | .lit _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ => v.isPlainVal
  | .pair v₀ v₁ => v₀.isPlainVal && v₁.isPlainVal
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => Bool.false

theorem isEnvVal_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.isEnvVal = Bool.true := by
  induction v <;> simp_all [isPlainVal, isEnvVal]

/-- Whether `v` is either an `.ignored τ` placeholder or a plain value (`v.isPlainVal`),
    used in `ReleaseAbsVals.mutBorrow` (`Reorg-End-Abstraction`, Figure 36). -/
def isPlainOrIgnored : Val → Bool
  | .ignored _ => Bool.true
  | v => v.isPlainVal

theorem hasNoLoansOrBorrows_of_isPlainOrIgnored {v : Val}
    (h : v.isPlainOrIgnored = Bool.true) : v.hasNoLoansOrBorrows = Bool.true := by
  have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.hasNoLoansOrBorrows = Bool.true := by
    intro u hu; induction u <;> simp_all [isPlainVal, hasNoLoansOrBorrows]
  cases v with
  | ignored _ => rfl
  | _ => exact hp _ h

theorem isPlainVal_of_isPlainOrIgnored_of_isEnvVal {v : Val}
    (h : v.isPlainOrIgnored = Bool.true) (henv : v.isEnvVal = Bool.true) :
    v.isPlainVal = Bool.true := by
  cases v with
  | ignored _ => simp [isEnvVal] at henv
  | _ => exact h

/-- Extract the outermost shared loan identifier, if `v` is a `.loanShr`. -/
def outerLoanShr? : Val → Option Loan
  | .loanShr ℓ _ => some ℓ
  | _ => none

/-- Whether `v` contains no directly stacked shared loans `loan^s ℓ₁ (loan^s ℓ₂ w)`.
    Nested loans separated by constructors (e.g. `loan^s ℓ₁ (pair (loan^s ℓ₂ w) …)`) are permitted. -/
def noStackedLoanShr : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.noStackedLoanShr
  | .pair v₀ v₁ => v₀.noStackedLoanShr && v₁.noStackedLoanShr
  | .loanShr _ v => v.outerLoanShr?.isNone && v.noStackedLoanShr

theorem outerLoanShr?_eq_none_iff {v : Val} :
    v.outerLoanShr? = none ↔ ∀ ℓ w, v ≠ .loanShr ℓ w := by
  cases v <;> simp [outerLoanShr?]

theorem outerLoanShr?_isNone_iff {v : Val} :
    v.outerLoanShr?.isNone = Bool.true ↔ ∀ ℓ w, v ≠ .loanShr ℓ w := by
  cases v <;> simp [outerLoanShr?]

theorem outerLoanShr?_isNone_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.outerLoanShr?.isNone = Bool.true := by
  cases v <;> simp_all [isPlainVal, outerLoanShr?]

theorem noStackedLoanShr_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.noStackedLoanShr = Bool.true := by
  induction v <;> simp_all [isPlainVal, noStackedLoanShr]

theorem noStackedLoanShr_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.noStackedLoanShr = Bool.true := by
  induction v <;> simp_all [canTakeMutBor, noStackedLoanShr]

/-- Canonical runtime/symbolic type of a value `v`. -/
def ty : Val → Ty
  | .lit (.int _) => .int
  | .lit (.bool _) => .bool
  | .lit .unit => .unit
  | .left v τ₁ => .sum v.ty τ₁
  | .right v τ₀ => .sum τ₀ v.ty
  | .pair v₀ v₁ => .pair v₀.ty v₁.ty
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => τ
  | .borrowMut _ v => .refMut 0 v.ty
  | .loanShr _ v => v.ty
  | .borrowShr _ | .borrowRes _ => .ref 0 .unit

@[simp]
theorem sizeof_ty (v : Val) : v.ty.sizeof = v.sizeof := by
  induction v with
  | lit l => cases l <;> rfl
  | left v τ₁ ih => simp [ty, Ty.sizeof, sizeof, ih]
  | right v τ₀ ih => simp [ty, Ty.sizeof, sizeof, ih]
  | pair v₀ v₁ ih₀ ih₁ => simp [ty, Ty.sizeof, sizeof, ih₀, ih₁]
  | bot _ | loanMut _ _ | sym _ _ | ignored _ | borrowMut _ _ | borrowShr _ | borrowRes _ => rfl
  | loanShr _ _ ih => exact ih

/-- Whether `v` is a plain value (`borrow^{s,m,r}, loan^{s,m}, ⊥ ∉ v`) of type `τ` (`v : τ` in
    `Le-ToSymbolic`, `Le-Reborrow-SharedLoan`, `Le-Reborrow-SharedBorrow`, Figures 8 & 37). -/
def hasPlainTy : Val → Ty → Bool
  | .lit (.int _), .int => Bool.true
  | .lit (.bool _), .bool => Bool.true
  | .lit .unit, .unit => Bool.true
  | .left v τ₁', .sum τ₀ τ₁ => (τ₁' == τ₁) && v.hasPlainTy τ₀
  | .right v τ₀', .sum τ₀ τ₁ => (τ₀' == τ₀) && v.hasPlainTy τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ => v₀.hasPlainTy τ₀ && v₁.hasPlainTy τ₁
  | .sym _ τ', τ => τ' == τ
  | _, _ => Bool.false

theorem hasPlainTy_iff {v : Val} {τ : Ty} :
    v.hasPlainTy τ = Bool.true ↔ v.isPlainVal = Bool.true ∧ v.ty = τ := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [hasPlainTy, isPlainVal, ty]
  | left v τ₁' ih =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty, ih]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₃, h₁⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₃, h₁, h₂⟩⟩
  | right v τ₀' ih =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty, ih]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty, ih₀, ih₁]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨h₁, h₃⟩, h₂, h₄⟩, fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨h₁, h₃⟩, h₂, h₄⟩⟩
  | sym σ' τ' =>
    simp [hasPlainTy, isPlainVal, ty]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [hasPlainTy, isPlainVal]

theorem isPlainVal_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.isPlainVal = Bool.true :=
  (hasPlainTy_iff.mp h).1

theorem ty_eq_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.ty = τ :=
  (hasPlainTy_iff.mp h).2

theorem sizeof_eq_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.sizeof = τ.sizeof := by
  rw [← ty_eq_of_hasPlainTy h, sizeof_ty]

theorem hasPlainTy_ty_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasPlainTy v.ty = Bool.true :=
  hasPlainTy_iff.mpr ⟨h, rfl⟩

/-- `no symbolic values, borrows, loans ∈ v` (used in `Le-AnonValue`, Figure 37). -/
def isAnonClearable : Val → Bool
  | .lit _ | .bot _ => Bool.true
  | .left v _ | .right v _ => v.isAnonClearable
  | .pair v₀ v₁ => v₀.isAnonClearable && v₁.isAnonClearable
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false

/-- Whether loan identifier `ℓ` appears anywhere in `v`. -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right v _ => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `borrow^s ℓ` or `borrow^r ℓ` appears anywhere in `v`. -/
def containsBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' | .borrowRes ℓ' => ℓ == ℓ'
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ

/-- Whether `loan^s ℓ _` appears anywhere in `v`. -/
def containsLoanShr (ℓ : Loan) : Val → Bool
  | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoanShr ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v => v.containsLoanShr ℓ
  | .pair v₀ v₁ => v₀.containsLoanShr ℓ || v₁.containsLoanShr ℓ

theorem containsLoan_of_containsLoanShr {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [containsLoanShr, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [containsLoanShr] at h
  | left _ _ ih | right _ _ ih =>
    exact ih h
  | borrowMut ℓ' v ih =>
    simp only [containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoanShr, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Whether `loan^m ℓ _` appears anywhere in `v`. -/
def containsLoanMut (ℓ : Loan) : Val → Bool
  | .loanMut ℓ' _ => ℓ == ℓ'
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLoanMut ℓ
  | .pair v₀ v₁ => v₀.containsLoanMut ℓ || v₁.containsLoanMut ℓ

theorem containsLoan_of_containsLoanMut {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ => exact h
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [containsLoanMut] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoanMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Whether `borrow^m ℓ _` appears anywhere in `v`. -/
def containsBorrowMut (ℓ : Loan) : Val → Bool
  | .borrowMut ℓ' v => (ℓ == ℓ') || v.containsBorrowMut ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .loanShr _ v => v.containsBorrowMut ℓ
  | .pair v₀ v₁ => v₀.containsBorrowMut ℓ || v₁.containsBorrowMut ℓ

theorem containsLoan_of_containsBorrowMut {v : Val} {ℓ : Loan}
    (h : v.containsBorrowMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowMut ℓ' v ih =>
    simp only [containsBorrowMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [containsBorrowMut] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | loanShr ℓ' v ih =>
    simp only [containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsBorrowMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Number of occurrences of `borrow^m ℓ _` anywhere in `v`. -/
def countBorrowMut (ℓ : Loan) : Val → Nat
  | .borrowMut ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countBorrowMut ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .loanShr _ v => v.countBorrowMut ℓ
  | .pair v₀ v₁ => v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ

theorem containsBorrowMut_iff_countBorrowMut_pos {v : Val} {ℓ : Loan} :
    v.containsBorrowMut ℓ = Bool.true ↔ 1 ≤ v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' v ih =>
    simp only [containsBorrowMut, countBorrowMut, Bool.or_eq_true]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq
      simp [hEq, ih]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [containsBorrowMut, countBorrowMut]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsBorrowMut, countBorrowMut, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem countBorrowMut_eq_zero_of_containsBorrowMut_false {v : Val} {ℓ : Loan}
    (h : v.containsBorrowMut ℓ = Bool.false) : v.countBorrowMut ℓ = 0 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 1 ≤ v.countBorrowMut ℓ := Nat.pos_of_ne_zero hne
  have htr := containsBorrowMut_iff_countBorrowMut_pos.mpr hpos
  rw [h] at htr
  cases htr

/-- All shared loan identifiers (`loan^s ℓ _`) occurring anywhere in `v`. -/
def allLoansShr : Val → List Loan
  | .loanShr ℓ v => ℓ :: v.allLoansShr
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v => v.allLoansShr
  | .pair v₀ v₁ => v₀.allLoansShr ++ v₁.allLoansShr

theorem allLoansShr_eq_nil_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.allLoansShr = [] := by
  induction v <;> simp_all [isPlainVal, allLoansShr]

theorem mem_allLoansShr_iff {v : Val} {ℓ : Loan} :
    ℓ ∈ v.allLoansShr ↔ v.containsLoanShr ℓ = Bool.true := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [allLoansShr, containsLoanShr, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [allLoansShr, containsLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [allLoansShr, containsLoanShr, List.mem_append, Bool.or_eq_true, ih₀, ih₁]

/-- Whether symbolic value identifier `σ` appears anywhere in `v`. -/
def containsSym (σ : SymId) : Val → Bool
  | .sym σ' _ => σ == σ'
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsSym σ
  | .pair v₀ v₁ => v₀.containsSym σ || v₁.containsSym σ

theorem containsSym_eq_false_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v <;> simp_all [isConcrete, containsSym]

/-- All symbolic value identifiers occurring anywhere in `v`. -/
def allSyms : Val → List SymId
  | .sym σ _ => [σ]
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.allSyms
  | .pair v₀ v₁ => v₀.allSyms ++ v₁.allSyms

theorem mem_allSyms_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) : σ ∈ v.allSyms := by
  induction v with
  | sym σ' _ =>
    simp only [containsSym, beq_iff_eq] at h
    subst h; simp [allSyms]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [containsSym] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsSym, Bool.or_eq_true] at h
    simp only [allSyms, List.mem_append]
    exact h.imp ih₀ ih₁

/-- Whether `v₀` and `v₁` share no symbolic value identifiers. -/
def disjointSym (v₀ v₁ : Val) : Bool :=
  v₀.allSyms.all fun σ => !v₁.containsSym σ

theorem containsSym_false_of_disjointSym {v₀ v₁ : Val} {σ : SymId}
    (hdisj : v₀.disjointSym v₁ = Bool.true)
    (hv₀ : v₀.containsSym σ = Bool.true) :
    v₁.containsSym σ = Bool.false := by
  simp only [disjointSym, List.all_eq_true, Bool.not_eq_true'] at hdisj
  exact hdisj σ (mem_allSyms_of_containsSym hv₀)

/-- Strip outer `loan^s` wrappers (used in `E-Match`). -/
def stripLoans : Val → Val
  | .loanShr _ v => v.stripLoans
  | v => v

@[simp]
theorem sizeof_stripLoans (v : Val) :
    v.stripLoans.sizeof = v.sizeof := by
  induction v <;> simp_all [stripLoans, sizeof]

/-- Substitute loan identifier `ℓ_new` for `ℓ_old` (`[ℓ_new / ℓ_old] v`). -/
def substLoan (ℓ_new ℓ_old : Loan) : Val → Val
  | .lit l => .lit l
  | .bot τ => .bot τ
  | .sym σ τ => .sym σ τ
  | .ignored τ => .ignored τ
  | .left v τ₁ => .left (v.substLoan ℓ_new ℓ_old) τ₁
  | .right v τ₀ => .right (v.substLoan ℓ_new ℓ_old) τ₀
  | .pair v₀ v₁ => .pair (v₀.substLoan ℓ_new ℓ_old) (v₁.substLoan ℓ_new ℓ_old)
  | .loanMut ℓ τ => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .borrowMut ℓ v => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ v => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ)
  | .borrowRes ℓ => .borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ)

@[simp]
theorem sizeof_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).sizeof = v.sizeof := by
  induction v <;> simp_all [substLoan, sizeof]

@[simp]
theorem ty_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).ty = v.ty := by
  induction v <;> simp_all [substLoan, ty]

theorem outerLoanShr?_isNone_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).outerLoanShr?.isNone = v.outerLoanShr?.isNone := by
  cases v <;> simp [substLoan, outerLoanShr?]

@[simp]
theorem noStackedLoanShr_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).noStackedLoanShr = v.noStackedLoanShr := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp [substLoan, noStackedLoanShr, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [substLoan, noStackedLoanShr, ih₀, ih₁]
  | loanShr _ _ ih =>
    simp [substLoan, noStackedLoanShr, outerLoanShr?_isNone_substLoan, ih]

@[simp]
theorem hasPlainTy_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (τ : Ty) :
    (v.substLoan ℓ_new ℓ_old).hasPlainTy τ = v.hasPlainTy τ := by
  induction v generalizing τ <;> cases τ <;> simp_all [substLoan, hasPlainTy]

/-- Substitute value `w` for symbolic value `σ` (`[w / σ] v`, used in `E-IfThenElse-Symbolic`,
    `E-Match-Symbolic`, and `Reorg-Symbolic*` in Figure 36). -/
def substSym (σ : SymId) (w : Val) : Val → Val
  | .sym σ' τ => if (σ' == σ) && (w.sizeof == τ.sizeof) then w else .sym σ' τ
  | .lit l => .lit l
  | .bot τ => .bot τ
  | .ignored τ => .ignored τ
  | .left v τ₁ => .left (substSym σ w v) τ₁
  | .right v τ₀ => .right (substSym σ w v) τ₀
  | .pair v₀ v₁ => .pair (substSym σ w v₀) (substSym σ w v₁)
  | .loanMut ℓ τ => .loanMut ℓ τ
  | .borrowMut ℓ v => .borrowMut ℓ (substSym σ w v)
  | .loanShr ℓ v => .loanShr ℓ (substSym σ w v)
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ

@[simp]
theorem sizeof_substSym (σ : SymId) (w v : Val) :
    (Val.substSym σ w v).sizeof = v.sizeof := by
  induction v with
  | sym σ' τ =>
    simp only [substSym]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    · rfl
  | _ => simp_all [substSym, sizeof]

end Val

/-- A region abstraction `A_id(regions) { vals }` (Figure 35 of arXiv:2404.02680). -/
structure RegionAbs where
  absId : AbsId
  regions : List RegionVar := []
  vals : List Val
  deriving DecidableEq, Repr, Inhabited

namespace RegionAbs

/-- Whether loan identifier `ℓ` appears in any value of `A`. -/
def containsLoan (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoan ℓ)

/-- Whether `borrow^{s,r} ℓ` appears in any value of `A`. -/
def containsBorrowShrRes (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowShrRes ℓ)

/-- Whether `loan^s ℓ _` appears in any value of `A`. -/
def containsLoanShr (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoanShr ℓ)

theorem containsLoan_of_containsLoanShr {ℓ : Loan} {A : RegionAbs}
    (h : A.containsLoanShr ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsLoanShr, List.any_eq_true] at h
  obtain ⟨v, hv, hls⟩ := h
  simp only [containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsLoanShr hls⟩

/-- Whether `loan^m ℓ _` appears in any value of `A`. -/
def containsLoanMut (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoanMut ℓ)

theorem containsLoan_of_containsLoanMut {ℓ : Loan} {A : RegionAbs}
    (h : A.containsLoanMut ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsLoanMut, List.any_eq_true] at h
  obtain ⟨v, hv, hlm⟩ := h
  simp only [containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsLoanMut hlm⟩

/-- Whether `borrow^m ℓ _` appears in any value of `A`. -/
def containsBorrowMut (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowMut ℓ)

theorem containsLoan_of_containsBorrowMut {ℓ : Loan} {A : RegionAbs}
    (h : A.containsBorrowMut ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsBorrowMut, List.any_eq_true] at h
  obtain ⟨v, hv, hbm⟩ := h
  simp only [containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsBorrowMut hbm⟩

/-- Number of occurrences of `borrow^m ℓ _` across all values of `A`. -/
def countBorrowMut (ℓ : Loan) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countBorrowMut ℓ)).sum

theorem containsBorrowMut_iff_countBorrowMut_pos {ℓ : Loan} {A : RegionAbs} :
    A.containsBorrowMut ℓ = Bool.true ↔ 1 ≤ A.countBorrowMut ℓ := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [containsBorrowMut, countBorrowMut]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsBorrowMut_iff_countBorrowMut_pos, ih]
    omega

/-- Whether symbolic value `σ` appears in any value of `A`. -/
def containsSym (σ : SymId) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsSym σ)

/-- Whether `A` contains no loans or borrows in any of its values. -/
def isEmptyOrPlain (A : RegionAbs) : Bool :=
  A.vals.all Val.hasNoLoansOrBorrows

/-- Substitute loan identifier `ℓ_new` for `ℓ_old` in `A`. -/
def substLoan (ℓ_new ℓ_old : Loan) (A : RegionAbs) : RegionAbs :=
  { A with vals := A.vals.map (Val.substLoan ℓ_new ℓ_old) }

/-- Substitute value `w` for symbolic value `σ` in `A`. -/
def substSym (σ : SymId) (w : Val) (A : RegionAbs) : RegionAbs :=
  { A with vals := A.vals.map (Val.substSym σ w) }

end RegionAbs

/-- Finite map container from `Ident` to values `V` (instance of `Iris.Std.LawfulFiniteMap`). -/
abbrev StateF := fun V => Std.ExtTreeMap Ident V compare

/-- Variable/anonymous environment map `id ⇀_fin v`. -/
abbrev Env := StateF Val

/-- Unified state `Ω = { env : id ⇀_fin v, abs : List RegionAbs }` (Figure 35 of arXiv:2404.02680).
    When `Ω.abs = []` and all bound values satisfy `Val.isConcrete`, `Ω` is a pure concrete `LLBC` state. -/
structure State where
  env : Env
  abs : List RegionAbs := []

/-- Lookup identifier `id` in the variable environment of state `Ω`. -/
def State.get? (Ω : State) (id : Ident) : Option Val :=
  Iris.Std.PartialMap.get? (M := StateF) Ω.env id

instance : CoeFun State (fun _ => Ident → Option Val) where
  coe := State.get?

namespace State

/-- Extensionality of states: two states are equal iff they agree on all environment identifiers
    and have the same list of region abstractions. -/
@[ext]
theorem ext {Ω₁ Ω₂ : State} (henv : ∀ id, Ω₁ id = Ω₂ id) (habs : Ω₁.abs = Ω₂.abs) : Ω₁ = Ω₂ := by
  cases Ω₁; cases Ω₂
  congr
  exact Iris.Std.LawfulPartialMap.equiv_iff_eq (M := StateF).mp henv

/-- Empty state (empty environment and no region abstractions). -/
def empty : State :=
  { env := Iris.Std.PartialMap.empty (M := StateF), abs := [] }

/-- Construct a concrete/environment-only state from `env : Env`. -/
def ofEnv (env : Env) : State :=
  { env := env, abs := [] }

/-- Pure concrete LLBC state: no region abstractions (`abs = []`) and all bound values are concrete. -/
def isConcrete (Ω : State) : Prop :=
  Ω.abs = [] ∧ ∀ id v, Ω id = some v → v.isConcrete = Bool.true

/-- Update environment binding `Ω[id ↦ w]`. -/
def set (Ω : State) (id : Ident) (w : Val) : State :=
  { Ω with env := Iris.Std.PartialMap.insert (M := StateF) Ω.env id w }

/-- Remove environment binding `Ω \ {id}`. -/
def erase (Ω : State) (id : Ident) : State :=
  { Ω with env := Iris.Std.PartialMap.delete (M := StateF) Ω.env id }

/-- Append a region abstraction `A` to `Ω.abs`. -/
def pushAbs (Ω : State) (A : RegionAbs) : State :=
  { Ω with abs := Ω.abs ++ [A] }

/-- Append a list of region abstractions `As` to `Ω.abs`. -/
def pushAbsList (Ω : State) (As : List RegionAbs) : State :=
  { Ω with abs := Ω.abs ++ As }

/-- Look up a region abstraction by `absId` in `Ω.abs`. -/
def findAbs? (Ω : State) (absId : AbsId) : Option RegionAbs :=
  Ω.abs.find? (fun A => A.absId == absId)

/-- Remove region abstraction `absId` from `Ω.abs`. -/
def removeAbs (Ω : State) (absId : AbsId) : State :=
  { Ω with abs := Ω.abs.filter (fun A => A.absId != absId) }

/-- Replace the value list of region abstraction `absId` with `vals'`. -/
def updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) : State :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals' } else A) }

/-- Pointwise loan identifier substitution `[ℓ_new / ℓ_old] Ω`. -/
def substLoan (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substLoan ℓ_new ℓ_old) Ω.env
    abs := Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old) }

/-- Pointwise symbolic value substitution `[w / σ] Ω`. -/
def substSym (Ω : State) (σ : SymId) (w : Val) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substSym σ w) Ω.env
    abs := Ω.abs.map (RegionAbs.substSym σ w) }

@[simp]
theorem get?_empty_env (id : Ident) :
    Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.empty (M := StateF) (V := Val)) id = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := StateF) id

@[simp]
theorem empty_apply (id : Ident) : State.empty id = none :=
  get?_empty_env id

@[simp]
theorem empty_abs : State.empty.abs = [] := rfl

@[simp]
theorem ofEnv_abs (env : Env) : (State.ofEnv env).abs = [] := rfl

@[simp]
theorem set_abs (Ω : State) (id : Ident) (w : Val) : (Ω.set id w).abs = Ω.abs := rfl

@[simp]
theorem erase_abs (Ω : State) (id : Ident) : (Ω.erase id).abs = Ω.abs := rfl

@[simp]
theorem pushAbs_apply (Ω : State) (A : RegionAbs) (id : Ident) : (Ω.pushAbs A) id = Ω id := rfl

@[simp]
theorem pushAbsList_apply (Ω : State) (As : List RegionAbs) (id : Ident) :
    (Ω.pushAbsList As) id = Ω id := rfl

@[simp]
theorem removeAbs_apply (Ω : State) (absId : AbsId) (id : Ident) :
    (Ω.removeAbs absId) id = Ω id := rfl

@[simp]
theorem updateAbsVals_apply (Ω : State) (absId : AbsId) (vals' : List Val) (id : Ident) :
    (Ω.updateAbsVals absId vals') id = Ω id := rfl

@[simp]
theorem set_apply (Ω : State) (id id' : Ident) (w : Val) :
    (Ω.set id w) id' = if id' == id then some w else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.insert (M := StateF) Ω.env id w) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem erase_apply (Ω : State) (id id' : Ident) :
    (Ω.erase id) id' = if id' == id then none else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.delete (M := StateF) Ω.env id) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem substLoan_apply (Ω : State) (ℓ_new ℓ_old : Loan) (id : Ident) :
    (Ω.substLoan ℓ_new ℓ_old) id = (Ω id).map (Val.substLoan ℓ_new ℓ_old) :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

@[simp]
theorem substSym_apply (Ω : State) (σ : SymId) (w : Val) (id : Ident) :
    (Ω.substSym σ w) id = (Ω id).map (Val.substSym σ w) :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

/-- Variable `x` is in the domain of `Ω` (`x ∈ dom(Ω)`). -/
def inDom (Ω : State) (x : Var) : Prop :=
  (Ω (.var x)).isSome

/-- Loan identifier `ℓ` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsLoan (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoan ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsLoan ℓ)

/-- Loan/borrow identifier `ℓ` is fresh in state `Ω` (`ℓ ∉ Ω`):
    `ℓ` appears neither as a loan (`loanMut`, `loanShr`), nor as a borrow (`borrowMut`, `borrowShr`, `borrowRes`),
    neither in the environment (`env`) nor in any region abstraction (`abs`) (`¬ Ω.containsLoan ℓ`). -/
def FreshLoan (Ω : State) (ℓ : Loan) : Prop :=
  ¬ Ω.containsLoan ℓ

/-- Whether `borrow^{s,r} ℓ` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsBorrowShrRes (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsBorrowShrRes ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowShrRes ℓ)

/-- Whether `loan^s ℓ _` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsLoanShr (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsLoanShr ℓ)

theorem containsLoan_of_containsLoanShr {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoanShr ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAls⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsLoanShr hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsLoanShr hAls⟩

theorem not_containsLoanShr_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanShr ℓ :=
  fun h => hfresh (containsLoan_of_containsLoanShr h)

/-- Whether symbolic value `σ` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsSym (Ω : State) (σ : SymId) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsSym σ) ∨
  (∃ A ∈ Ω.abs, A.containsSym σ)

/-- Symbolic value identifier `σ` is fresh in `Ω` (`σ ∉ Ω`). -/
def FreshSym (Ω : State) (σ : SymId) : Prop :=
  ¬ Ω.containsSym σ

/-- Whether region abstraction identifier `absId` appears in `Ω.abs`. -/
def containsAbsId (Ω : State) (absId : AbsId) : Prop :=
  ∃ A ∈ Ω.abs, A.absId = absId

/-- Region abstraction identifier `absId` is fresh in `Ω` (`absId ∉ Ω`). -/
def FreshAbsId (Ω : State) (absId : AbsId) : Prop :=
  ¬ Ω.containsAbsId absId

/-- At most one region abstraction in `Ω.abs` has identifier `absId`. -/
def UniqueAbsAt (Ω : State) (absId : AbsId) : Prop :=
  Ω.abs.countP (fun B => B.absId == absId) ≤ 1

instance instDecidableUniqueAbsAt (Ω : State) (absId : AbsId) : Decidable (Ω.UniqueAbsAt absId) :=
  inferInstanceAs (Decidable (Ω.abs.countP (fun B => B.absId == absId) ≤ 1))

theorem uniqueAbsAt_of_abs_nil {Ω : State} (h : Ω.abs = []) (absId : AbsId) :
    Ω.UniqueAbsAt absId := by
  simp [UniqueAbsAt, h]

theorem uniqueAbsAt_of_freshAbsId {Ω : State} {absId : AbsId} (h : Ω.FreshAbsId absId) :
    Ω.UniqueAbsAt absId := by
  simp only [UniqueAbsAt]
  have hzero : Ω.abs.countP (fun B => B.absId == absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [beq_iff_eq]
    intro hEq
    exact h ⟨B, hB, hEq⟩
  omega

/-- Whether `loan^m ℓ _` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsLoanMut (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoanMut ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsLoanMut ℓ)

theorem containsLoan_of_containsLoanMut {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoanMut ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAlm⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsLoanMut hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsLoanMut hAlm⟩

/-- Whether `borrow^m ℓ _` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsBorrowMut (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsBorrowMut ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowMut ℓ)

theorem containsLoan_of_containsBorrowMut {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowMut ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbm⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowMut hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowMut hAbm⟩

/-- Total number of `borrow^m ℓ _` occurrences across all region abstractions in `Ω.abs`. -/
def absCountBorrowMut (Ω : State) (ℓ : Loan) : Nat :=
  (Ω.abs.map (RegionAbs.countBorrowMut ℓ)).sum

/-- At most one `borrow^m ℓ _` occurs anywhere in `Ω` (across `Ω.env` and `Ω.abs`). -/
def AtMostOneBorrowMut (Ω : State) (ℓ : Loan) : Prop :=
  (∀ id v, Ω id = some v → v.countBorrowMut ℓ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) ∧
  Ω.absCountBorrowMut ℓ ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ v.containsBorrowMut ℓ = Bool.true) ∧ 1 ≤ Ω.absCountBorrowMut ℓ)

/-- Loan `ℓ` is owned by `Ω` as either a well-formed mutable loan (with at most one mutable borrow
    and no shared loans/borrows) or a shared loan (with no mutable loans/borrows). -/
def ValidSubstLoan (Ω : State) (ℓ : Loan) : Prop :=
  (Ω.containsLoanMut ℓ ∧ Ω.AtMostOneBorrowMut ℓ ∧
    ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsBorrowShrRes ℓ) ∨
  (Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)

theorem containsLoan_of_validSubstLoan {Ω : State} {ℓ : Loan}
    (h : Ω.ValidSubstLoan ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨hlm, _⟩ | ⟨hls, _⟩
  · exact containsLoan_of_containsLoanMut hlm
  · exact containsLoan_of_containsLoanShr hls

/-- Whether any borrow (`borrow^m`, `borrow^s`, or `borrow^r`) appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsAnyBorrow (Ω : State) : Prop :=
  (∃ id v, Ω id = some v ∧ v.hasNoBorrows = Bool.false) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, v.hasNoBorrows = Bool.false)

/-- Upper bound contribution of an identifier `id` for variable shifting:
    `x.toList.length + 1` for `.var x`, and `0` for `.unnamed _`. -/
def _root_.LeanDev.LLBCSharp.Ident.varShiftBound : Ident → Nat
  | .var x => x.toList.length + 1
  | .unnamed _ => 0

/-- Canonical shift amount `k` such that `shiftVar k x` is fresh in `Ω` for every variable `x`
    whenever `Ω` has at least one bound program variable, and `0` when `Ω` has no bound program variables. -/
def freshVarShift (Ω : State) : Nat :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun p acc => max p.1.varShiftBound acc) 0

private theorem foldr_varShiftBound_le_iff (xs : List (Ident × Val)) (k : Nat) :
    xs.foldr (fun p acc => max p.1.varShiftBound acc) 0 ≤ k ↔
      ∀ p ∈ xs, p.1.varShiftBound ≤ k := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

theorem freshVarShift_le_iff (Ω : State) (k : Nat) :
    Ω.freshVarShift ≤ k ↔ ∀ x : Var, (Ω (.var x)).isSome → x.toList.length + 1 ≤ k := by
  simp only [freshVarShift, foldr_varShiftBound_le_iff]
  constructor
  · intro h x hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    have hmem : (Ident.var x, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := .var x) (v := v)).mpr hv
    exact h (Ident.var x, v) hmem
  · intro h ⟨id, v⟩ hmem
    have hv : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    cases id with
    | unnamed _ => exact Nat.zero_le k
    | var x =>
      exact h x (by simp [hv])

theorem freshVarShift_eq_of_var_dom_iff {Ω₁ Ω₂ : State}
    (hdom : ∀ x : Var, (Ω₁ (.var x)).isSome ↔ (Ω₂ (.var x)).isSome) :
    Ω₁.freshVarShift = Ω₂.freshVarShift := by
  apply Nat.le_antisymm
  · rw [freshVarShift_le_iff]
    intro x hx
    exact (freshVarShift_le_iff Ω₂ Ω₂.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mp hx)
  · rw [freshVarShift_le_iff]
    intro x hx
    exact (freshVarShift_le_iff Ω₁ Ω₁.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mpr hx)

@[simp]
theorem freshVarShift_empty : State.empty.freshVarShift = 0 := by
  rw [← Nat.le_zero, freshVarShift_le_iff]
  intro x hx
  simp at hx

@[simp]
theorem freshVarShift_set_unnamed (Ω : State) (u : Unnamed) (v : Val) :
    (Ω.set (.unnamed u) v).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

@[simp]
theorem freshVarShift_erase_unnamed (Ω : State) (u : Unnamed) :
    (Ω.erase (.unnamed u)).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

@[simp]
theorem freshVarShift_pushAbs (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).freshVarShift = Ω.freshVarShift := rfl

@[simp]
theorem freshVarShift_pushAbsList (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).freshVarShift = Ω.freshVarShift := rfl

@[simp]
theorem freshVarShift_removeAbs (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).freshVarShift = Ω.freshVarShift := rfl

@[simp]
theorem freshVarShift_substLoan (Ω : State) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

@[simp]
theorem freshVarShift_substSym (Ω : State) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

theorem freshVarShift_fresh (Ω : State) (x : Var) :
    Ω (.var (shiftVar Ω.freshVarShift x)) = none := by
  cases h : Ω (.var (shiftVar Ω.freshVarShift x)) with
  | none => rfl
  | some v =>
    have hle := (freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _)
      (shiftVar Ω.freshVarShift x) (by simp [h])
    rw [shiftVar_length] at hle
    omega

end State

end LeanDev.LLBCSharp
