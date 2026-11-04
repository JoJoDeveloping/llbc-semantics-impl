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

/-- Shift variables in a statement by `k`. -/
def Stmt.shiftVars (k : Nat) (s : Stmt) : Stmt :=
  s.renameVars (shiftVar k)

@[simp] theorem Stmt.shiftVars_zero (s : Stmt) : s.shiftVars 0 = s := by
  change s.renameVars (shiftVar 0) = s
  have h : (shiftVar 0) = (fun x => x) := by funext x; exact shiftVar_zero x
  rw [h, Stmt.renameVars_id]

@[simp] theorem FunDecl.shiftVars_body_eq (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).body = fd.body.shiftVars k := by
  rw [FunDecl.shiftVars_body]; rfl

theorem Stmt.shiftVars_eq_skip {k : Nat} {s : Stmt} (h : s.shiftVars k = .skip) : s = .skip := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; rfl

theorem Stmt.shiftVars_eq_seq {k : Nat} {s : Stmt} {s₀' s₁' : Stmt} (h : s.shiftVars k = .seq s₀' s₁') :
    ∃ s₀ s₁, s = .seq s₀ s₁ ∧ s₀.shiftVars k = s₀' ∧ s₁.shiftVars k = s₁' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem Stmt.shiftVars_eq_ite {k : Nat} {s : Stmt} {c' : Operand} {s₀' s₁' : Stmt} (h : s.shiftVars k = .ite c' s₀' s₁') :
    ∃ c s₀ s₁, s = .ite c s₀ s₁ ∧ c.renameVars (shiftVar k) = c' ∧ s₀.shiftVars k = s₀' ∧ s₁.shiftVars k = s₁' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, _, rfl, h.1, h.2.1, h.2.2⟩

theorem Stmt.shiftVars_eq_matchSum {k : Nat} {s : Stmt} {p' : Place} {s₀' s₁' : Stmt} (h : s.shiftVars k = .matchSum p' s₀' s₁') :
    ∃ p s₀ s₁, s = .matchSum p s₀ s₁ ∧ p.renameVars (shiftVar k) = p' ∧ s₀.shiftVars k = s₀' ∧ s₁.shiftVars k = s₁' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, _, rfl, h.1, h.2.1, h.2.2⟩

theorem Stmt.shiftVars_eq_output {k : Nat} {s : Stmt} {p' : Place} (h : s.shiftVars k = .output p') :
    ∃ p, s = .output p ∧ p.renameVars (shiftVar k) = p' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, rfl, h⟩

theorem Stmt.shiftVars_eq_assign {k : Nat} {s : Stmt} {p' : Place} {rv' : Rval} (h : s.shiftVars k = .assign p' rv') :
    ∃ p rv, s = .assign p rv ∧ p.renameVars (shiftVar k) = p' ∧ rv.renameVars (shiftVar k) = rv' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem Stmt.shiftVars_eq_ret {k : Nat} {s : Stmt} (h : s.shiftVars k = .ret) : s = .ret := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; rfl

theorem Stmt.shiftVars_eq_panic {k : Nat} {s : Stmt} (h : s.shiftVars k = .panic) : s = .panic := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; rfl

theorem Stmt.shiftVars_eq_brk {k : Nat} {s : Stmt} {i : Nat} (h : s.shiftVars k = .brk i) : s = .brk i := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; subst h; rfl

theorem Stmt.shiftVars_eq_cont {k : Nat} {s : Stmt} {i : Nat} (h : s.shiftVars k = .cont i) : s = .cont i := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; subst h; rfl

theorem Stmt.shiftVars_eq_loop {k : Nat} {s : Stmt} {s_body' : Stmt} (h : s.shiftVars k = .loop s_body') :
    ∃ s_body, s = .loop s_body ∧ s_body.shiftVars k = s_body' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, rfl, h⟩

theorem Stmt.shiftVars_eq_call {k : Nat} {s : Stmt} {dest' : Place} {fn : FunName} {args' : List Operand}
    (h : s.shiftVars k = .call dest' fn args') :
    ∃ dest args, s = .call dest fn args ∧ dest.renameVars (shiftVar k) = dest' ∧
      args.map (Operand.renameVars (shiftVar k)) = args' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  obtain ⟨hdest, rfl, hargs⟩ := h
  exact ⟨_, _, rfl, hdest, hargs⟩

/-- Statement evaluation outcomes (`r ::= () | return | panic | break i | continue i`). -/
inductive Outcome where
  | unit
  | ret
  | panic
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## Generic List Manipulation Helpers -/

theorem list_map_eq_self {α : Type _} {xs : List α} {f : α → α}
    (hf : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]

theorem list_sum_eq_zero_iff {xs : List Nat} :
    xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hx : x = 0 := by omega
      have hxs : xs.sum = 0 := by omega
      exact ⟨hx, ih.mp hxs⟩
    · rintro ⟨rfl, hxs⟩
      have := ih.mpr hxs
      omega

theorem list_perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem List.getElem?_append_ne_mid {α : Type} (pre suf : List α) (w v : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    (pre ++ [w] ++ suf)[idx]? = (pre ++ [v] ++ suf)[idx]? := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlen₁ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlen₂ : idx < (pre ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    have hlen : idx < pre.length := hlt
    rw [List.getElem?_append_left hlen, List.getElem?_append_left hlen]
  · have hlen₁ : (pre ++ [w]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlen₂ : (pre ++ [v]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_append_right hlen₁, List.getElem?_append_right hlen₂]
    simp only [List.length_append, List.length_singleton]

theorem List.set_append_ne_mid {α : Type} (pre suf : List α) (w v u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v] ++ suf).set idx u = pre' ++ [v] ++ suf' := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [v]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]

theorem List.getElem?_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    (pre ++ [v₀, v₁] ++ suf)[idx]? = (pre ++ [w] ++ suf)[if idx < pre.length then idx else idx - 1]? := by
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    have hlen₁ : idx < (pre ++ [v₀, v₁]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [ite_eq_right hlt]
    have hle₁ : (pre ++ [v₀, v₁]).length ≤ idx := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [w]).length ≤ idx - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hsub : idx - (pre.length + 2) = idx - 1 - (pre.length + 1) := by omega
    rw [hsub]

theorem List.set_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ u : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    let idx_l := if idx < pre.length then idx else idx - 1
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx_l u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v₀, v₁] ++ suf).set idx u = pre' ++ [v₀, v₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v₀, v₁] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [ite_eq_right hlt]
    refine ⟨pre, suf.set (idx - pre.length - 2) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx - 1) u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - 1 - (pre.length + 1) = idx - pre.length - 2 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [v₀, v₁]).length ≤ idx := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v₀, v₁]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - (pre.length + 2) = idx - pre.length - 2 := by omega
      rw [hrew, hsub]

theorem List.getElem?_append_mid {α : Type} (pre suf : List α) (x : α) :
    (pre ++ [x] ++ suf)[pre.length]? = some x := by
  have hlen : pre.length < (pre ++ [x]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [List.getElem?_append_left hlen, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem List.set_append_mid {α : Type} (pre suf : List α) (x y : α) :
    (pre ++ [x] ++ suf).set pre.length y = pre ++ [y] ++ suf := by
  have hlt : pre.length < (pre ++ [x]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [List.set_append_left pre.length y hlt, List.set_append_right pre.length y (Nat.le_refl _)]
  simp

theorem List.getElem?_append_pair_fst {α : Type} (pre suf : List α) (x₀ x₁ : α) :
    (pre ++ [x₀, x₁] ++ suf)[pre.length]? = some x₀ := by
  have hlen : pre.length < (pre ++ [x₀, x₁]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [List.getElem?_append_left hlen, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem List.set_append_pair_fst {α : Type} (pre suf : List α) (x x' y : α) :
    (pre ++ [x, y] ++ suf).set pre.length x' = pre ++ [x', y] ++ suf := by
  have hlen : pre.length < (pre ++ [x, y]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h1 := List.set_append_left pre.length x' (s := pre ++ [x, y]) (t := suf) hlen
  rw [h1]
  have hle : pre.length ≤ pre.length := by omega
  have h2 := List.set_append_right pre.length x' (s := pre) (t := [x, y]) hle
  rw [h2]
  simp only [Nat.sub_self, List.set_cons_zero]

theorem List.getElem?_append_pair_snd {α : Type} (pre suf : List α) (x₀ x₁ : α) :
    (pre ++ [x₀, x₁] ++ suf)[pre.length + 1]? = some x₁ := by
  have hlen : pre.length + 1 < (pre ++ [x₀, x₁]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hle : pre.length ≤ pre.length + 1 := by omega
  rw [List.getElem?_append_left hlen, List.getElem?_append_right hle]
  have hsub : pre.length + 1 - pre.length = 1 := by omega
  simp [hsub]

theorem List.set_append_pair_snd {α : Type} (pre suf : List α) (x y y' : α) :
    (pre ++ [x, y] ++ suf).set (pre.length + 1) y' = pre ++ [x, y'] ++ suf := by
  have hlen : pre.length + 1 < (pre ++ [x, y]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h1 := List.set_append_left (pre.length + 1) y' (s := pre ++ [x, y]) (t := suf) hlen
  rw [h1]
  have hle : pre.length ≤ pre.length + 1 := by omega
  have h2 := List.set_append_right (pre.length + 1) y' (s := pre) (t := [x, y]) hle
  rw [h2]
  have hsub : pre.length + 1 - pre.length = 1 := by omega
  rw [hsub]
  simp only [List.set_cons_succ, List.set_cons_zero]

theorem List.getElem?_append_singleton_ne {α : Type} (pre suf : List α) (b : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    (pre ++ [b, b] ++ suf)[idx_l]? = (pre ++ [b] ++ suf)[idx]? := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    have hlen₁ : idx < (pre ++ [b, b]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [ite_eq_right hlt]
    have hgt : pre.length < idx := by omega
    have hle₁ : (pre ++ [b, b]).length ≤ idx + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [b]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    have hlen_eq : idx + 1 - (pre ++ [b, b]).length = idx - (pre ++ [b]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hlen_eq]

theorem List.set_append_singleton_ne {α : Type} (pre suf : List α) (b u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    ∃ pre' suf',
      (pre ++ [b, b] ++ suf).set idx_l u = pre' ++ [b, b] ++ suf' ∧
      (pre ++ [b] ++ suf).set idx u = pre' ++ [b] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [b, b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [ite_eq_right hlt]
    have hgt : pre.length < idx := by omega
    have hsub₁ : idx + 1 - (pre.length + 2) = idx - pre.length - 1 := by omega
    have hsub₂ : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
    refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [b, b]).length ≤ idx + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx + 1) u (s := pre ++ [b, b]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      rw [hrew, hsub₁]
    · have hle : (pre ++ [b]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [b]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub₂]

alias List.set_append_dup_ne := List.set_append_singleton_ne

theorem List.any_set_eq_of_eq {α : Type} {vs : List α} {idx : Nat} {u u' : α}
    (hget : vs[idx]? = some u) (p : α → Bool) (heq : p u' = p u) :
    (vs.set idx u').any p = vs.any p := by
  induction vs generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [heq]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih hget]

theorem list_any_set_eq_of_eq {α : Type} {f : α → Bool} {L : List α} {idx : Nat} {u u' : α}
    (hget : L[idx]? = some u) (hfu : f u' = f u) :
    (L.set idx u').any f = L.any f :=
  List.any_set_eq_of_eq hget f hfu

end LeanDev.LLBCSharp
