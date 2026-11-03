import LeanDev.LLBC.Syntax
import LeanDev.LLBC.Semantics
import LeanDev.LLBC.Compilation
import LeanDev.PL.Syntax
import LeanDev.PL.Semantics
import LeanDev.PL.Compilation
import LeanDev.LLBCSharp
import LeanDev.Translation
import LeanDev.Adequacy

open LeanDev (ProgAdequate)

namespace LeanDev.LLBC

/-! ## Pretty-Printing (`ToString`) Matching Rust's `Display` -/

instance : ToString ScopedVar where
  toString sv := if sv.frame == 0 then sv.name else s!"{sv.name}@{sv.frame}"

instance : ToString Ident where
  toString
    | .scoped sv => toString sv
    | .unnamed i => s!"_{i}"

def Val.toStr : Val → String
  | .lit (.unit) => "()"
  | .lit (.bool Bool.true) => "true"
  | .lit (.bool Bool.false) => "false"
  | .lit (.int n) => toString n
  | .left v _ => s!"Left({v.toStr})"
  | .right v _ => s!"Right({v.toStr})"
  | .pair v₀ v₁ => s!"({v₀.toStr}, {v₁.toStr})"
  | .bot _ => "⊥"
  | .loanMut ℓ _ => s!"loan^m ℓ{ℓ}"
  | .borrowMut ℓ v => s!"borrow^m ℓ{ℓ} ({v.toStr})"
  | .loanShr ℓ v => s!"loan^s ℓ{ℓ} ({v.toStr})"
  | .borrowShr ℓ => s!"borrow^s ℓ{ℓ}"
  | .borrowRes ℓ => s!"borrow^r ℓ{ℓ}"
  | .loc ℓ v => s!"loc ℓ{ℓ} ({v.toStr})"
  | .ptr ℓ => s!"ptr ℓ{ℓ}"

instance : ToString Val where
  toString := Val.toStr

def State.toStr (Ω : State) : String :=
  let entries := (Iris.Std.FiniteMap.toList (M := StateF) Ω).filterMap fun (id, v) =>
    match id, v with
    | .unnamed _, .bot _ => none
    | _, _ => some s!"  {id} ↦ {v}\n"
  "State:\n" ++ String.join entries ++ "Stack: []"

instance : ToString State where
  toString := State.toStr

def Field.toStr : Field → String
  | .fst => "fst"
  | .snd => "snd"
  | .left => "left"
  | .right => "right"

instance : ToString Field where
  toString := Field.toStr

def Place.toStr : Place → String
  | .var x _ => x
  | .deref p => s!"*{p.toStr}"
  | .proj (.deref p) f => s!"(*{p.toStr}).{f}"
  | .proj p f => s!"{p.toStr}.{f}"

instance : ToString Place where
  toString := Place.toStr

def Lit.toStr : Lit → String
  | .bool Bool.true => "true"
  | .bool Bool.false => "false"
  | .int n => toString n
  | .unit => "()"

instance : ToString Lit where
  toString := Lit.toStr

def Operand.toStr : Operand → String
  | .move p => s!"move {p}"
  | .copy p => s!"copy {p}"
  | .lit l => toString l
  | .left op _ => s!"Left({op.toStr})"
  | .right op _ => s!"Right({op.toStr})"
  | .pair op₀ op₁ => s!"({op₀.toStr}, {op₁.toStr})"

instance : ToString Operand where
  toString := Operand.toStr

instance : ToString UnOp where
  toString
    | .neg => "-"
    | .not => "¬"

instance : ToString BinOp where
  toString
    | .add => "+"
    | .sub => "-"
    | .mul => "×"
    | .le => "≤"
    | .eq => "="

def Rval.toStr : Rval → String
  | .op o => toString o
  | .unop uop o => s!"{uop}{o}"
  | .binop bop o₀ o₁ => s!"{o₀} {bop} {o₁}"
  | .mutBorrow p => s!"&mut {p}"
  | .sharedBorrow p => s!"&{p}"
  | .reservedBorrow p => s!"&reserved {p}"
  | .rawPtr p => s!"&raw {p}"

instance : ToString Rval where
  toString := Rval.toStr

def Stmt.toStr (indent : String := "") : Stmt → String
  | .skip => s!"{indent}skip"
  | .seq .skip s₁ => s₁.toStr indent
  | .seq s₀ .skip => s₀.toStr indent
  | .seq s₀ s₁ => s!"{s₀.toStr indent};\n{s₁.toStr indent}"
  | .assign p rv => s!"{indent}{p} := {rv}"
  | .ite cond s₀ s₁ => s!"{indent}if {cond} then\n{s₀.toStr (indent ++ "  ")}\n{indent}else\n{s₁.toStr (indent ++ "  ")}"
  | .matchSum p s₀ s₁ => s!"{indent}match {p} with\n{indent}| Left =>\n{s₀.toStr (indent ++ "  ")}\n{indent}| Right =>\n{s₁.toStr (indent ++ "  ")}"
  | .output p => s!"{indent}output {p}"
  | .ret => s!"{indent}return"
  | .panic => s!"{indent}panic"
  | .loop s => s!"{indent}loop \{\n{s.toStr (indent ++ "  ")}\n{indent}}"
  | .brk i => s!"{indent}break {i}"
  | .cont i => s!"{indent}continue {i}"
  | .call dest fnName args => s!"{indent}{dest} := {fnName}({String.intercalate ", " (args.map toString)})"

instance : ToString Stmt where
  toString s := s.toStr ""

def Ty.toStr : Ty → String
  | .bool => "bool"
  | .int => "int"
  | .unit => "()"
  | .pair τ₀ τ₁ => s!"({τ₀.toStr} × {τ₁.toStr})"
  | .sum τ₀ τ₁ => s!"({τ₀.toStr} + {τ₁.toStr})"
  | .ref ρ τ => s!"&'{ρ} {τ.toStr}"
  | .refMut ρ τ => s!"&'{ρ} mut {τ.toStr}"

instance : ToString Ty where
  toString := Ty.toStr

def FunDecl.toStr (d : FunDecl) : String :=
  let regionsStr :=
    if d.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (d.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (d.params.map fun (x, τ) => s!"{x} : {τ}")
  let localsStr :=
    if d.locals.isEmpty then ""
    else
      let decls := String.intercalate "; " (d.locals.map fun (x, τ) => s!"let {x} : {τ}")
      s!"  {decls};\n"
  s!"fn {d.name}{regionsStr}({paramsStr}) -> ({d.retVar} : {d.retTy}) \{\n{localsStr}{d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

def Prog.toStr (p : Prog) : String :=
  String.intercalate "\n\n" (p.map toString)

end LeanDev.LLBC

namespace LeanDev.PL

def Place.toStr : Place → String
  | .var x => x
  | .deref p => s!"*{p.toStr}"
  | .proj p off => s!"({p.toStr} + {off})"

instance : ToString Place where
  toString := Place.toStr

def Lit.toStr : Lit → String
  | .int n => toString n
  | .unit => "()"

instance : ToString Lit where
  toString := Lit.toStr

def Operand.toStr : Operand → String
  | .copy p _ => s!"copy {p}"
  | .lit l => toString l
  | .left op _ => s!"Left({op.toStr})"
  | .right op _ => s!"Right({op.toStr})"
  | .pair op₀ op₁ => s!"({op₀.toStr}, {op₁.toStr})"

instance : ToString Operand where
  toString := Operand.toStr

instance : ToString UnOp where
  toString
    | .neg => "-"
    | .not => "¬"

instance : ToString BinOp where
  toString
    | .add => "+"
    | .sub => "-"
    | .mul => "×"
    | .le => "≤"
    | .eq => "="

def Rval.toStr : Rval → String
  | .op o => toString o
  | .unop uop o => s!"{uop}{o}"
  | .binop bop o₀ o₁ => s!"{o₀} {bop} {o₁}"
  | .rawPtr p => s!"&raw {p}"

instance : ToString Rval where
  toString := Rval.toStr

def Stmt.toStr (indent : String := "") : Stmt → String
  | .skip => s!"{indent}skip"
  | .seq .skip s₁ => s₁.toStr indent
  | .seq s₀ .skip => s₀.toStr indent
  | .seq s₀ s₁ => s!"{s₀.toStr indent};\n{s₁.toStr indent}"
  | .assign p rv => s!"{indent}{p} := {rv}"
  | .ite cond s₀ s₁ => s!"{indent}if {cond} then\n{s₀.toStr (indent ++ "  ")}\n{indent}else\n{s₁.toStr (indent ++ "  ")}"
  | .output p => s!"{indent}output {p}"
  | .ret => s!"{indent}return"
  | .panic => s!"{indent}panic"
  | .loop s => s!"{indent}loop \{\n{s.toStr (indent ++ "  ")}\n{indent}}"
  | .brk i => s!"{indent}break {i}"
  | .cont i => s!"{indent}continue {i}"
  | .call dest fnName args => s!"{indent}{dest} := {fnName}({String.intercalate ", " (args.map toString)})"

instance : ToString Stmt where
  toString s := s.toStr ""

def Addr.toStr (a : Addr) : String := s!"({a.blockId}, {a.offset})"

instance : ToString Addr where
  toString := Addr.toStr

def Cell.toStr : Cell → String
  | .lit l => toString l
  | .ptr a => s!"ptr{a}"
  | .bot => "⊥"

instance : ToString Cell where
  toString := Cell.toStr

def State.toStr (Ω : State) : String :=
  let envEntries := (Iris.Std.FiniteMap.toList (M := EnvF) Ω.env).map fun (x, bi) =>
    s!"  {x} ↦ b{bi}\n"
  let memEntries := (Iris.Std.FiniteMap.toList (M := MemF) Ω.mem).map fun (bi, cells) =>
    s!"  b{bi} ↦ [{String.intercalate ", " (cells.map toString)}]\n"
  "Env:\n" ++ String.join envEntries ++ "Mem:\n" ++ String.join memEntries

instance : ToString State where
  toString := State.toStr

def Outcome.toStr : Outcome → String
  | .unit => "()"
  | .ret => "return"
  | .panic => "panic"
  | .brk i => s!"break {i}"
  | .cont i => s!"continue {i}"

instance : ToString Outcome where
  toString := Outcome.toStr

def FunDecl.toStr (d : FunDecl) : String :=
  let paramsStr := String.intercalate ", " d.params
  let localsStr :=
    if d.locals.isEmpty then ""
    else
      let decls := String.intercalate "; " (d.locals.map fun (x, sz) => s!"let {x}[{sz}]")
      s!"  {decls};\n"
  s!"fn {d.name}({paramsStr}) -> ({d.retVar}[{d.retSz}]) \{\n{localsStr}{d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

def Prog.toStr (p : Prog) : String :=
  String.intercalate "\n\n" (p.map toString)

end LeanDev.PL

namespace LeanDev.HLLC
open LeanDev.LLBC (UnOp BinOp)

def Ty.toStr : Ty → String
  | .bool => "bool"
  | .int => "int"
  | .unit => "()"
  | .pair τ₀ τ₁ => s!"({τ₀.toStr} × {τ₁.toStr})"
  | .sum τ₀ τ₁ => s!"({τ₀.toStr} + {τ₁.toStr})"
  | .fn τ_arg τ_ret => s!"({τ_arg.toStr} -> {τ_ret.toStr})"

instance : ToString Ty where
  toString := Ty.toStr

mutual
  def Val.toStr : Val → String
    | .lit .unit => "()"
    | .lit (.bool Bool.true) => "true"
    | .lit (.bool Bool.false) => "false"
    | .lit (.int n) => toString n
    | .pair v₀ v₁ => s!"({v₀.toStr}, {v₁.toStr})"
    | .inl v => s!"inl({v.toStr})"
    | .inr v => s!"inr({v.toStr})"
    | .lam x body => s!"(λ {x} => {body.toStr})"

  def Expr.toStr (indent : String := "") : Expr → String
    | .val v => v.toStr
    | .var x => x
    | .unop op e => s!"{op}{e.toStr indent}"
    | .binop op e₀ e₁ => s!"({e₀.toStr indent} {op} {e₁.toStr indent})"
    | .pair e₀ e₁ => s!"({e₀.toStr indent}, {e₁.toStr indent})"
    | .fst e => s!"{e.toStr indent}.fst"
    | .snd e => s!"{e.toStr indent}.snd"
    | .inl e => s!"inl({e.toStr indent})"
    | .inr e => s!"inr({e.toStr indent})"
    | .matchSum e x₀ e₀ x₁ e₁ =>
      s!"match {e.toStr indent} with\n{indent}  | inl {x₀} => {e₀.toStr (indent ++ "  ")}\n{indent}  | inr {x₁} => {e₁.toStr (indent ++ "  ")}"
    | .ite ec et ee =>
      s!"if {ec.toStr indent} then\n{indent}  {et.toStr (indent ++ "  ")}\n{indent}else\n{indent}  {ee.toStr (indent ++ "  ")}"
    | .letIn x e₁ e₂ =>
      s!"let {x} = {e₁.toStr indent} in\n{indent}{e₂.toStr indent}"
    | .lam x body => s!"(λ {x} => {body.toStr indent})"
    | .app ef ea => s!"({ef.toStr indent} {ea.toStr indent})"
    | .call fn args => s!"{fn}({String.intercalate ", " (args.map (fun a => a.toStr indent))})"
    | .loop e_init x_acc e_body =>
      s!"loop ({e_init.toStr indent}) (λ {x_acc} =>\n{indent}  {e_body.toStr (indent ++ "  ")})"
    | .panic => "panic"
end

instance : ToString Val where
  toString := Val.toStr

instance : ToString Expr where
  toString e := e.toStr ""

def FunDecl.toStr (d : FunDecl) : String :=
  let paramsStr := String.intercalate ", " (d.params.map fun (x, τ) => s!"{x} : {τ.toStr}")
  s!"fn {d.name}({paramsStr}) -> {d.retTy.toStr} \{\n  {d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

def Prog.toStr (p : Prog) : String :=
  String.intercalate "\n\n" (p.map FunDecl.toStr)

instance : ToString Prog where
  toString := Prog.toStr

end LeanDev.HLLC

namespace LeanDev.LLBC

/-! ## Ergonomics Module (Matching `src/llbc/ergonomics.rs`) -/

abbrev Place.field (pl : Place) (f : Field) : Place := .proj pl f
abbrev Place.assign_to (pl : Place) (rv : Rval) : Stmt := .assign pl rv
abbrev Place.moved (pl : Place) : Operand := .move pl
abbrev Place.copied (pl : Place) : Operand := .copy pl

/-- A variable identifier paired with its static `Ty`, coercing both to `Var` (for `Ident.var`)
    and to `Place` (`Place.var x.name x.ty`). -/
structure TypedVar where
  name : Var
  ty : Ty := .int
  deriving DecidableEq, Repr, Inhabited

abbrev TypedVar.decl (x : TypedVar) : Var × Ty := (x.name, x.ty)

namespace Ergonomics

inductive BorrowMode where
  | shr
  | twoPhase
  | mut
  deriving DecidableEq, Repr, Inhabited

abbrev Shr : BorrowMode := .shr
abbrev TwoPhase : BorrowMode := .twoPhase
abbrev Mut : BorrowMode := .mut

abbrev Fst : Field := .fst
abbrev Snd : Field := .snd
abbrev Left : Field := .left
abbrev Right : Field := .right

instance : Coe TypedVar Var where
  coe := TypedVar.name

instance : Coe TypedVar Place where
  coe x := Place.var x.name x.ty

instance : Coe Var Place where
  coe x := Place.var x .int

instance : Coe Operand Rval where
  coe := Rval.op

end Ergonomics

abbrev Place.borrowed (pl : Place) : Ergonomics.BorrowMode → Rval
  | .shr => .sharedBorrow pl
  | .twoPhase => .reservedBorrow pl
  | .mut => .mutBorrow pl

abbrev Operand.add (o₁ o₂ : Operand) : Rval := .binop .add o₁ o₂
abbrev Operand.sub (o₁ o₂ : Operand) : Rval := .binop .sub o₁ o₂
abbrev Operand.mul (o₁ o₂ : Operand) : Rval := .binop .mul o₁ o₂
abbrev Operand.eq (o₁ o₂ : Operand) : Rval := .binop .eq o₁ o₂
abbrev Operand.le (o₁ o₂ : Operand) : Rval := .binop .le o₁ o₂

namespace TypedVar

abbrev toPlace (x : TypedVar) : Place := .var x.name x.ty
abbrev deref (x : TypedVar) : Place := .deref x.toPlace
abbrev field (x : TypedVar) (f : Field) : Place := .proj x.toPlace f
abbrev assign_to (x : TypedVar) (rv : Rval) : Stmt := .assign x.toPlace rv
abbrev moved (x : TypedVar) : Operand := .move x.toPlace
abbrev copied (x : TypedVar) : Operand := .copy x.toPlace
abbrev borrowed (x : TypedVar) (bm : Ergonomics.BorrowMode) : Rval := Place.borrowed x.toPlace bm

end TypedVar

end LeanDev.LLBC

namespace String
open LeanDev.LLBC

abbrev deref (x : Var) (τ : Ty := .int) : Place := .deref (.var x τ)
abbrev field (x : Var) (f : Field) (τ : Ty := .int) : Place := .proj (.var x τ) f
abbrev assign_to (x : Var) (rv : Rval) (τ : Ty := .int) : Stmt := .assign (.var x τ) rv
abbrev moved (x : Var) (τ : Ty := .int) : Operand := .move (.var x τ)
abbrev copied (x : Var) (τ : Ty := .int) : Operand := .copy (.var x τ)
abbrev borrowed (x : Var) (bm : Ergonomics.BorrowMode) (τ : Ty := .int) : Rval := Place.borrowed (.var x τ) bm

end String

namespace LeanDev.LLBC.Ergonomics

abbrev Var.of (s : String) (τ : Ty := .int) : TypedVar := ⟨s, τ⟩

abbrev seq (ss : List Stmt) : Stmt :=
  ss.foldl .seq .skip

abbrev skip : Stmt := .skip
abbrev ret : Stmt := .ret
abbrev panic : Stmt := .panic
abbrev break_n (i : Nat) : Stmt := .brk i
abbrev continue_n (i : Nat) : Stmt := .cont i
abbrev ifthen (cond : Operand) (then_ alt : Stmt) : Stmt := .ite cond then_ alt
abbrev matchon (cond : Place) (inl inr : Stmt) : Stmt := .matchSum cond inl inr
abbrev print (pl : Place) : Stmt := .output pl
abbrev looping (s : Stmt) : Stmt := .loop s
abbrev call (dest : Place) (fnName : FunName) (args : List Operand) : Stmt := .call dest fnName args
abbrev assert_ (cond : Operand) : Stmt := ifthen cond skip panic

abbrev b (v : Bool) : Operand := .lit (.bool v)
abbrev i (n : Int) : Operand := .int n
abbrev u : Operand := .unit
abbrev l (o : Operand) (τ₁ : Ty := .unit) : Operand := .left o τ₁
abbrev r (o : Operand) (τ₀ : Ty := .unit) : Operand := .right o τ₀
abbrev p (o₁ o₂ : Operand) : Operand := .pair o₁ o₂

abbrev minus (me : Operand) : Rval := .unop .neg me
abbrev not (me : Operand) : Rval := .unop .not me

abbrev Operand.add (o₁ o₂ : Operand) : Rval := .binop .add o₁ o₂
abbrev Operand.sub (o₁ o₂ : Operand) : Rval := .binop .sub o₁ o₂
abbrev Operand.mul (o₁ o₂ : Operand) : Rval := .binop .mul o₁ o₂
abbrev Operand.eq (o₁ o₂ : Operand) : Rval := .binop .eq o₁ o₂
abbrev Operand.le (o₁ o₂ : Operand) : Rval := .binop .le o₁ o₂

end LeanDev.LLBC.Ergonomics

namespace LeanDev.LLBCSharp

/-! ## Computable Symbolic Execution, Reorganization, and `BorrowChecks` Verification Helpers -/

/-- Decidable extensional equality check on `State` (`env` bindings and `abs` list). -/
def State.stateBeq (Ω₁ Ω₂ : State) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω₁.env).all (fun p => Ω₂ p.1 == some p.2) &&
  (Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).all (fun p => Ω₁ p.1 == some p.2) &&
  (Ω₁.abs == Ω₂.abs)

theorem State.eq_of_stateBeq {Ω₁ Ω₂ : State} (h : Ω₁.stateBeq Ω₂ = Bool.true := by decide) :
    Ω₁ = Ω₂ := by
  simp only [State.stateBeq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h₁₂, h₂₁⟩, habs⟩ := h
  apply State.ext _ habs
  intro id
  cases h₁ : Ω₁ id with
  | some v =>
    have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω₁.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₁.env) (k := id) (v := v)).mpr h₁
    exact (h₁₂ (id, v) hmem).symm
  | none =>
    cases h₂ : Ω₂ id with
    | none => rfl
    | some w =>
      have hmem : (id, w) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := id) (v := w)).mpr h₂
      have hcontra := h₂₁ (id, w) hmem
      rw [h₁] at hcontra
      cases hcontra

theorem StateRel.of_stateBeq {Ω₁ Ω₂ : State} (h : Ω₁.stateBeq Ω₂ = Bool.true := by decide) :
    StateRel Ω₁ Ω₂ := by
  rw [State.eq_of_stateBeq h]
  exact StateRel.refl Ω₂

/-- Decidable extensional equality check on branch lists `List (Outcome × State)`. -/
def branchListBeq : List (Outcome × State) → List (Outcome × State) → Bool
  | [], [] => true
  | (r₁, Ω₁) :: rest₁, (r₂, Ω₂) :: rest₂ =>
    r₁ == r₂ && Ω₁.stateBeq Ω₂ && branchListBeq rest₁ rest₂
  | _, _ => false

theorem branchList_eq_of_beq {S₁ S₂ : List (Outcome × State)} (h : branchListBeq S₁ S₂ = true) :
    S₁ = S₂ := by
  induction S₁ generalizing S₂ with
  | nil =>
    cases S₂ with
    | nil => rfl
    | cons hd tl => simp [branchListBeq] at h
  | cons hd₁ tl₁ ih =>
    cases S₂ with
    | nil => simp [branchListBeq] at h
    | cons hd₂ tl₂ =>
      rcases hd₁ with ⟨r₁, Ω₁⟩
      rcases hd₂ with ⟨r₂, Ω₂⟩
      simp only [branchListBeq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, hΩ⟩, htl⟩
      rw [State.eq_of_stateBeq hΩ, ih htl]

/-- Computable check for whether loan `ℓ` occurs anywhere in `Ω`. -/
def State.hasLoan (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsLoan ℓ) ||
  Ω.abs.any (fun A => A.containsLoan ℓ)

theorem State.freshLoan_of_hasLoan_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoan ℓ = Bool.false := by decide) : Ω.FreshLoan ℓ := by
  simp only [State.hasLoan, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hloan⟩ | ⟨A, hA, hloan⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hloan
  · exact habs A hA hloan

/-- Computable check for whether symbolic value `σ` occurs anywhere in `Ω`. -/
def State.hasSym (Ω : State) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsSym σ) ||
  Ω.abs.any (fun A => A.containsSym σ)

theorem State.freshSym_of_hasSym_false {Ω : State} {σ : SymId}
    (h : Ω.hasSym σ = Bool.false := by decide) : Ω.FreshSym σ := by
  simp only [State.hasSym, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hsym⟩ | ⟨A, hA, hsym⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hsym
  · exact habs A hA hsym

/-- Computable check for whether `borrow^{s,r} ℓ` occurs anywhere in `Ω`. -/
def State.hasBorrowShrRes (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsBorrowShrRes ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowShrRes ℓ)

theorem State.not_containsBorrowShrRes_of_hasBorrowShrRes_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowShrRes ℓ = Bool.false := by decide) : ¬ Ω.containsBorrowShrRes ℓ := by
  simp only [State.hasBorrowShrRes, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hbor⟩ | ⟨A, hA, hbor⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hbor
  · exact habs A hA hbor

/-- Computable check for whether `loan^s ℓ _` occurs anywhere in `Ω`. -/
def State.hasLoanShr (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsLoanShr ℓ) ||
  Ω.abs.any (fun A => A.containsLoanShr ℓ)

theorem State.containsLoanShr_of_hasLoanShr_true {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoanShr ℓ = Bool.true := by decide) : Ω.containsLoanShr ℓ := by
  simp only [State.hasLoanShr, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨id, v⟩, hmem, hls⟩ | ⟨A, hA, hls⟩
  · have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact Or.inl ⟨id, v, hget, hls⟩
  · exact Or.inr ⟨A, hA, hls⟩

theorem State.not_containsLoanShr_of_hasLoanShr_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoanShr ℓ = Bool.false := by decide) : ¬ Ω.containsLoanShr ℓ := by
  simp only [State.hasLoanShr, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hls⟩ | ⟨A, hA, hls⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hls
  · exact habs A hA hls

/-- Computable check for whether `loan^m ℓ _` occurs anywhere in `Ω`. -/
def State.hasLoanMut (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsLoanMut ℓ) ||
  Ω.abs.any (fun A => A.containsLoanMut ℓ)

theorem State.not_containsLoanMut_of_hasLoanMut_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoanMut ℓ = Bool.false := by decide) : ¬ Ω.containsLoanMut ℓ := by
  simp only [State.hasLoanMut, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hlm⟩ | ⟨A, hA, hlm⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hlm
  · exact habs A hA hlm

/-- Computable check for whether `borrow^m ℓ _` occurs anywhere in `Ω`. -/
def State.hasBorrowMut (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsBorrowMut ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowMut ℓ)

theorem State.not_containsBorrowMut_of_hasBorrowMut_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowMut ℓ = Bool.false := by decide) : ¬ Ω.containsBorrowMut ℓ := by
  simp only [State.hasBorrowMut, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hbm⟩ | ⟨A, hA, hbm⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hbm
  · exact habs A hA hbm

/-- Computable check for `Ω.ValidSubstLoan ℓ` (shared loan case). -/
def State.validSubstLoanBool (Ω : State) (ℓ : Loan) : Bool :=
  Ω.hasLoanShr ℓ && !Ω.hasLoanMut ℓ && !Ω.hasBorrowMut ℓ

theorem State.validSubstLoan_of_validSubstLoanBool {Ω : State} {ℓ : Loan}
    (h : Ω.validSubstLoanBool ℓ = Bool.true := by decide) : Ω.ValidSubstLoan ℓ := by
  simp only [State.validSubstLoanBool, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact Or.inr ⟨State.containsLoanShr_of_hasLoanShr_true h.1.1,
    State.not_containsLoanMut_of_hasLoanMut_false h.1.2,
    State.not_containsBorrowMut_of_hasBorrowMut_false h.2⟩

/-- Computable check for whether abstraction ID `absId` occurs in `Ω.abs`. -/
def State.hasAbsId (Ω : State) (absId : AbsId) : Bool :=
  Ω.abs.any (fun A => A.absId == absId)

theorem State.freshAbsId_of_hasAbsId_false {Ω : State} {absId : AbsId}
    (h : Ω.hasAbsId absId = Bool.false := by decide) : Ω.FreshAbsId absId := by
  simp only [State.hasAbsId, List.any_eq_false] at h
  rintro ⟨A, hA, rfl⟩
  exact h A hA (beq_self_eq_true A.absId)

/-- Enumerate all sub-holes rooted at `base` within a value `v`. -/
def Val.allSubHoles (base : Hole) : Val → List Hole
  | .pair v₀ v₁ => base :: v₀.allSubHoles (.step base .fst) ++ v₁.allSubHoles (.step base .snd)
  | .left v _ => base :: v.allSubHoles (.step base .left)
  | .right v _ => base :: v.allSubHoles (.step base .right)
  | .borrowMut _ v => base :: v.allSubHoles (.step base .borrowMut)
  | .loanShr _ v => base :: v.allSubHoles (.step base .loanShr)
  | _ => [base]

/-- Enumerate all holes in state `Ω` (both environment and region abstractions). -/
def State.allHoles (Ω : State) : List Hole :=
  let envHoles := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap fun (id, v) =>
    v.allSubHoles (.id id)
  let absHoles := Ω.abs.flatMap fun A =>
    A.vals.zipIdx.flatMap fun (v, idx) =>
      v.allSubHoles (.abs A.absId idx)
  envHoles ++ absHoles

/-- Find the hole of `loan^s ℓ` in `Ω`. -/
def State.findSharedLoanHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.loanShr ℓ' _) => ℓ' == ℓ
    | _ => Bool.false

/-- Find the hole of `loan^m ℓ` in `Ω`. -/
def State.findMutLoanHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.loanMut ℓ' _) => ℓ' == ℓ
    | _ => Bool.false

/-- Find an active (non-nested, non-abstraction) `borrow^m ℓ` hole in `Ω`. -/
def State.findMutBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowMut ℓ' _) => ℓ' == ℓ && !h.insideBorrowedValue && !h.insideAbs
    | _ => Bool.false

/-- Find an active (non-nested, non-abstraction) `borrow^s ℓ` hole in `Ω`. -/
def State.findShrBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowShr ℓ') => ℓ' == ℓ && !h.insideBorrowedValue && !h.insideAbs
    | _ => Bool.false

/-- Advance hole `h` past any outer `loan^s` wrappers when `k = .imm`. -/
def stripSharedLoans (Ω : State) (k : Cap) (h : Hole) : Val → Hole
  | .loanShr _ v =>
    if k == .imm then stripSharedLoans Ω k (.step h .loanShr) v else h
  | _ => h

/-- Computable place resolution `Ω ⊢ p ⇒^k h`. -/
def resolvePlace? (Ω : State) (k : Cap) : Place → Option Hole
  | .var x _ =>
    if (Ω (.var x)).isSome then some (.id (.var x)) else none
  | .proj p f =>
    match resolvePlace? Ω k p with
    | none => none
    | some h₀ =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
      match f, Ω.lookup h with
      | .fst, some (.pair _ _) => some (.step h .fst)
      | .snd, some (.pair v₀ _) =>
        if v₀.sizeof == p.ty.fstSize then some (.step h .snd) else none
      | .left, some (.left _ _) => some (.step h .left)
      | .right, some (.right _ _) => some (.step h .right)
      | _, _ => none
  | .deref p =>
    match resolvePlace? Ω k p with
    | none => none
    | some h₀ =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
      match Ω.lookup h with
      | some (.borrowMut _ _) =>
        if k == .imm || k == .mut then some (.step h .borrowMut) else none
      | some (.borrowShr ℓ) =>
        if k == .imm then
          match Ω.findSharedLoanHole? ℓ with
          | some h_loan =>
            match Ω.lookup h_loan with
            | some (.loanShr ℓ' _) => if ℓ' == ℓ then some h_loan else none
            | _ => none
          | none => none
        else none
      | _ => none

theorem resolvePlaceIn_stripSharedLoans {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hp : ResolvePlaceIn Ω k p h) :
    ∀ v, Ω.lookup h = some v → ResolvePlaceIn Ω k p (stripSharedLoans Ω k h v)
  | .loanShr ℓ v, hlook => by
    simp only [stripSharedLoans]
    split
    · rename_i hk
      have hk_eq : k = .imm := eq_of_beq hk
      subst hk_eq
      have hp' : ResolvePlaceIn Ω .imm p (.step h .loanShr) := .sharedLoan hp hlook
      exact resolvePlaceIn_stripSharedLoans hp' v (by simp [State.lookup, hlook])
    · exact hp
  | .lit _, _ | .left _ _, _ | .right _ _, _ | .pair _ _, _ | .bot _, _
  | .loanMut _ _, _ | .borrowMut _ _, _ | .borrowShr _, _ | .borrowRes _, _
  | .sym _ _, _ | .ignored _, _ => hp

theorem resolvePlace_of_resolvePlace? {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : resolvePlace? Ω k p = some h := by decide) : ResolvePlace Ω k p h := by
  induction p generalizing h with
  | var x τ =>
    simp only [resolvePlace?] at hres
    split at hres <;> try contradiction
    rename_i hdom
    injection hres with hEq; subst hEq
    exact .base hdom
  | proj p f ih =>
    simp only [resolvePlace?] at hres
    cases hp : resolvePlace? Ω k p with
    | none => simp [hp] at hres
    | some h₀ =>
      simp only [hp] at hres
      have ih₀ : ResolvePlaceIn Ω k p (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) := by
        cases hlook₀ : Ω.lookup h₀ with
        | none => exact .sub (ih hp)
        | some v₀ => exact resolvePlaceIn_stripSharedLoans (.sub (ih hp)) v₀ hlook₀
      generalize h_in : (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) = h₁ at hres ih₀
      cases f
      · split at hres <;> try contradiction
        rename_i v₀ v₁ hlook₁
        injection hres with hEq; subst hEq
        exact .projPairFst ih₀ hlook₁
      · split at hres <;> try contradiction
        rename_i v₀ v₁ hlook₁
        split at hres <;> try contradiction
        rename_i hsz
        injection hres with hEq; subst hEq
        exact .projPairSnd ih₀ hlook₁ (eq_of_beq hsz)
      · split at hres <;> try contradiction
        rename_i v₀ τ₁ hlook₁
        injection hres with hEq; subst hEq
        exact .projSumLeft ih₀ hlook₁
      · split at hres <;> try contradiction
        rename_i v₀ τ₀ hlook₁
        injection hres with hEq; subst hEq
        exact .projSumRight ih₀ hlook₁
  | deref p ih =>
    simp only [resolvePlace?] at hres
    cases hp : resolvePlace? Ω k p with
    | none => simp [hp] at hres
    | some h₀ =>
      simp only [hp] at hres
      have ih₀ : ResolvePlaceIn Ω k p (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) := by
        cases hlook₀ : Ω.lookup h₀ with
        | none => exact .sub (ih hp)
        | some v₀ => exact resolvePlaceIn_stripSharedLoans (.sub (ih hp)) v₀ hlook₀
      generalize h_in : (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) = h₁ at hres ih₀
      split at hres <;> try contradiction
      · rename_i ℓ v₀ hlook₁
        split at hres <;> try contradiction
        rename_i hk
        injection hres with hEq; subst hEq
        have hk' : k = .imm ∨ k = .mut := by
          rcases Bool.or_eq_true_iff.mp hk with h₁ | h₂
          · exact Or.inl (eq_of_beq h₁)
          · exact Or.inr (eq_of_beq h₂)
        exact .derefMutBorrow hk' ih₀ hlook₁
      · rename_i ℓ hlook₁
        split at hres <;> try contradiction
        rename_i hk
        have hk_eq : k = .imm := eq_of_beq hk
        subst hk_eq
        split at hres <;> try contradiction
        rename_i h_loan hfind
        split at hres <;> try contradiction
        rename_i ℓ' v_loan hlook_loan
        split at hres <;> try contradiction
        rename_i hℓ
        have hℓ_eq : ℓ' = ℓ := eq_of_beq hℓ
        subst hℓ_eq
        injection hres with hEq; subst hEq
        exact .derefSharedBorrow ih₀ hlook₁ hlook_loan

/-- Computable place read `⊢ Ω(p) ⇒^k v`. -/
def readPlace? (Ω : State) (k : Cap) (p : Place) : Option Val :=
  match resolvePlace? Ω k p with
  | some h =>
    match Ω.lookup h with
    | some v => if decide (v.sizeof = p.ty.sizeof) then some v else none
    | none => none
  | none => none

theorem readPlace_of_readPlace? {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hrd : readPlace? Ω k p = some v := by decide) : ReadPlace Ω k p v := by
  simp only [readPlace?] at hrd
  split at hrd <;> try contradiction
  rename_i h hres
  split at hrd <;> try contradiction
  rename_i w hlook
  split at hrd <;> try contradiction
  rename_i hsz
  injection hrd with hEq; subst hEq
  exact .mk (resolvePlace_of_resolvePlace? hres) hlook (of_decide_eq_true hsz)

/-- Auxiliary helper for `copyVal?` threading a monotonically increasing fresh `SymId` counter. -/
def copyValAux? (Ω : State) (σ' : SymId) : Val → Option (Val × SymId)
  | .lit l => some (.lit l, σ')
  | .borrowShr ℓ => some (.borrowShr ℓ, σ')
  | .loanShr _ v => copyValAux? Ω σ' v
  | .left v τ₁ => (copyValAux? Ω σ' v).map (fun p => (.left p.1 τ₁, p.2))
  | .right v τ₀ => (copyValAux? Ω σ' v).map (fun p => (.right p.1 τ₀, p.2))
  | .pair v₀ v₁ =>
    match copyValAux? Ω σ' v₀ with
    | some (v'₀, σ₁) =>
      match copyValAux? Ω σ₁ v₁ with
      | some (v'₁, σ₂) => some (.pair v'₀ v'₁, σ₂)
      | none => none
    | none => none
  | .sym _ τ =>
    if !Ω.hasSym σ' then some (.sym σ' τ, σ' + 1) else none
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ | .ignored _ => none

/-- Computable `CopyVal .llbcSharp Ω v v'` starting at `σ'` for symbolic values. -/
def copyVal? (Ω : State) (σ' : SymId := 100) (v : Val) : Option Val :=
  (copyValAux? Ω σ' v).map Prod.fst

private theorem copyValAux?_spec {Ω : State} {σ₀ σ₁ : SymId} {v v' : Val} :
    copyValAux? Ω σ₀ v = some (v', σ₁) →
      CopyVal .llbcSharp Ω v v' ∧ σ₀ ≤ σ₁ ∧
      (∀ σ : SymId, v'.containsSym σ = Bool.true → σ₀ ≤ σ ∧ σ < σ₁) := by
  induction v generalizing σ₀ σ₁ v' with
  | lit l =>
    intro h
    simp only [copyValAux?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.scalar l, Nat.le_refl _, fun σ hcon => by simp [Val.containsSym] at hcon⟩
  | borrowShr ℓ =>
    intro h
    simp only [copyValAux?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨.sharedBorrow ℓ, Nat.le_refl _, fun σ hcon => by simp [Val.containsSym] at hcon⟩
  | loanShr ℓ v ih =>
    intro h
    simp only [copyValAux?] at h
    obtain ⟨hc, hle, hcon⟩ := ih h
    exact ⟨.sharedLoan hc, hle, hcon⟩
  | left v τ₁ ih =>
    intro h
    simp only [copyValAux?, Option.map_eq_some_iff] at h
    obtain ⟨⟨w, σ_mid⟩, hw, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨hc, hle, hcon⟩ := ih hw
    exact ⟨.sumLeft hc, hle, fun σ hs => hcon σ (by simpa [Val.containsSym] using hs)⟩
  | right v τ₀ ih =>
    intro h
    simp only [copyValAux?, Option.map_eq_some_iff] at h
    obtain ⟨⟨w, σ_mid⟩, hw, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨hc, hle, hcon⟩ := ih hw
    exact ⟨.sumRight hc, hle, fun σ hs => hcon σ (by simpa [Val.containsSym] using hs)⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [copyValAux?] at h
    split at h <;> try contradiction
    rename_i w₀ σ_mid hw₀
    split at h <;> try contradiction
    rename_i w₁ σ₂ hw₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hc₀, hle₀, hcon₀⟩ := ih₀ hw₀
    obtain ⟨hc₁, hle₁, hcon₁⟩ := ih₁ hw₁
    have hdisj : ∀ σ : SymId, w₀.containsSym σ = Bool.true → w₁.containsSym σ = Bool.false := by
      intro σ hs₀
      cases hs₁ : w₁.containsSym σ with
      | false => rfl
      | true =>
        have h₀ := hcon₀ σ hs₀
        have h₁ := hcon₁ σ hs₁
        exact False.elim (Nat.lt_irrefl σ (Nat.lt_of_lt_of_le h₀.2 h₁.1))
    refine ⟨.pair hc₀ hc₁ hdisj, Nat.le_trans hle₀ hle₁, ?_⟩
    intro σ hs
    simp only [Val.containsSym, Bool.or_eq_true] at hs
    rcases hs with hs₀ | hs₁
    · have h₀ := hcon₀ σ hs₀; exact ⟨h₀.1, Nat.lt_of_lt_of_le h₀.2 hle₁⟩
    · have h₁ := hcon₁ σ hs₁; exact ⟨Nat.le_trans hle₀ h₁.1, h₁.2⟩
  | sym σ τ =>
    intro h
    simp only [copyValAux?] at h
    split at h <;> try contradiction
    rename_i hfresh
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.sym (Or.inr rfl) (State.freshSym_of_hasSym_false (by simpa using hfresh)),
      Nat.le_succ _, ?_⟩
    intro σ' hs
    simp only [Val.containsSym, beq_iff_eq] at hs
    subst hs
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ | ignored _ =>
    intro h; simp [copyValAux?] at h

theorem copyVal_of_copyVal? {Ω : State} {σ' : SymId} {v v' : Val}
    (h : copyVal? Ω σ' v = some v' := by decide) : CopyVal .llbcSharp Ω v v' := by
  simp only [copyVal?, Option.map_eq_some_iff] at h
  obtain ⟨⟨w, σ₁⟩, hw, rfl⟩ := h
  exact (copyValAux?_spec hw).1

/-- Computable operand evaluation `Ω ⊢_{llbc#} op ⇓ (v, Ω')`. -/
def evalOp? (Ω : State) (σ' : SymId := 100) : Operand → Option (Val × State)
  | .move p =>
    match resolvePlace? Ω .mov p with
    | some h =>
      match Ω.lookup h, Ω.update h (.bot p.ty) with
      | some v, some Ω' =>
        if v.canMove && decide (v.sizeof = p.ty.sizeof) then some (v, Ω') else none
      | _, _ => none
    | none => none
  | .copy p =>
    match readPlace? Ω .imm p with
    | some v => (copyVal? Ω σ' v).map (fun v' => (v', Ω))
    | none => none
  | .lit l => some (.lit l, Ω)
  | .left op τ₁ =>
    (evalOp? Ω σ' op).map (fun (v, Ω') => (.left v τ₁, Ω'))
  | .right op τ₀ =>
    (evalOp? Ω σ' op).map (fun (v, Ω') => (.right v τ₀, Ω'))
  | .pair op₀ op₁ =>
    match evalOp? Ω σ' op₀ with
    | some (v₀, Ω₁) =>
      match evalOp? Ω₁ (σ' + 1) op₁ with
      | some (v₁, Ω₂) =>
        if v₀.disjointSym v₁ then some (.pair v₀ v₁, Ω₂) else none
      | none => none
    | none => none

theorem evalOp_of_evalOp? {Ω Ω' : State} {σ' : SymId} {op : Operand} {v : Val}
    (h : evalOp? Ω σ' op = some (v, Ω') := by decide) : EvalOp .llbcSharp Ω op v Ω' := by
  induction op generalizing Ω v Ω' σ' with
  | move p =>
    simp only [evalOp?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
    exact .move (resolvePlace_of_resolvePlace? hres) hlook hcond.1 hupd hcond.2
  | copy p =>
    simp only [evalOp?] at h
    split at h <;> try contradiction
    rename_i w hrd
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v', hcopy, rfl, rfl⟩ := h
    exact .copy (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)
  | lit l =>
    simp only [evalOp?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .const l
  | left op τ₁ ih =>
    simp only [evalOp?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨w, Ω₁⟩, heval, rfl, rfl⟩ := h
    exact .sumLeft (ih heval)
  | right op τ₀ ih =>
    simp only [evalOp?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨w, Ω₁⟩, heval, rfl, rfl⟩ := h
    exact .sumRight (ih heval)
  | pair op₀ op₁ ih₀ ih₁ =>
    simp only [evalOp?] at h
    split at h <;> try contradiction
    rename_i v₀ Ω₁ heval₀
    split at h <;> try contradiction
    rename_i v₁ Ω₂ heval₁
    split at h <;> try contradiction
    rename_i hdisj
    injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
    exact .pair (ih₀ heval₀) (ih₁ heval₁)
      (fun σ hv₀ _ => Val.containsSym_false_of_disjointSym hdisj hv₀)

/-- Computable rvalue evaluation `Ω ⊢_{llbc#} rv ⇓ (v, Ω')`. -/
def evalRval? (Ω : State) (ℓ : Loan := 0) (σ' : SymId := 100) : Rval → Option (Val × State)
  | .op o => evalOp? Ω σ' o
  | .mutBorrow p =>
    match resolvePlace? Ω .mut p with
    | some h =>
      match Ω.lookup h with
      | some v =>
        if v.canTakeMutBor && !Ω.hasLoan ℓ then
          match Ω.update h (.loanMut ℓ v.ty) with
          | some Ω' => some (.borrowMut ℓ v, Ω')
          | none => none
        else none
      | none => none
    | none => none
  | .sharedBorrow p =>
    match resolvePlace? Ω .imm p with
    | some h =>
      match Ω.lookup h with
      | some v =>
        if v.canTakeImmBor && decide (h.UniqueAbsIn Ω) then
          match v with
          | .loanShr ℓ₀ _ =>
            (Ω.update h v).map (fun Ω' => (.borrowShr ℓ₀, Ω'))
          | _ =>
            if !Ω.hasLoan ℓ then
              (Ω.update h (.loanShr ℓ v)).map (fun Ω' => (.borrowShr ℓ, Ω'))
            else none
        else none
      | none => none
    | none => none
  | .binop bop o₀ o₁ =>
    match evalOp? Ω σ' o₀ with
    | some (v₀, Ω₁) =>
      match evalOp? Ω₁ (σ' + 1) o₁ with
      | some (v₁, Ω₂) =>
        match bop, v₀, v₁ with
        | .add, .lit (.int n₀), .lit (.int n₁) => some (.int (n₀ + n₁), Ω₂)
        | .sub, .lit (.int n₀), .lit (.int n₁) => some (.int (n₀ - n₁), Ω₂)
        | .mul, .lit (.int n₀), .lit (.int n₁) => some (.int (n₀ * n₁), Ω₂)
        | .le, .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ ≤ n₁))), Ω₂)
        | .eq, .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ = n₁))), Ω₂)
        | .add, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym (σ' + 2) then
            some (.sym (σ' + 2) .int, Ω₂)
          else none
        | .eq, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym (σ' + 2) then
            some (.sym (σ' + 2) .bool, Ω₂)
          else none
        | .le, _, _ =>
          if v₀.isIntOrSymInt && v₁.isIntOrSymInt && (!v₀.isConcrete || !v₁.isConcrete) && !Ω₂.hasSym (σ' + 2) then
            some (.sym (σ' + 2) .bool, Ω₂)
          else none
        | _, _, _ => none
      | none => none
    | none => none
  | _ => none

theorem evalRval_of_evalRval? {Ω Ω' : State} {ℓ : Loan} {σ' : SymId} {rv : Rval} {v : Val}
    (h : evalRval? Ω ℓ σ' rv = some (v, Ω') := by decide) : EvalRval .llbcSharp Ω rv v Ω' := by
  cases rv with
  | op o =>
    exact .op (evalOp_of_evalOp? h)
  | mutBorrow p =>
    simp only [evalRval?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
    exact .mutBorrow (resolvePlace_of_resolvePlace? hres) hlook hcond.1
      (State.freshLoan_of_hasLoan_false hcond.2) hupd w.sizeof_ty.symm
  | sharedBorrow p =>
    simp only [evalRval?] at h
    split at h <;> try contradiction
    rename_i h_hole hres
    split at h <;> try contradiction
    rename_i w hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hvalid, huniq⟩
    split at h
    · rename_i ℓ₀ w₀
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨Ω₁, hupd, rfl, rfl⟩ := h
      exact .sharedBorrow (resolvePlace_of_resolvePlace? hres) hlook hvalid
        (Or.inl ⟨w₀, rfl, rfl⟩) hupd huniq
    · rename_i hnotShr
      split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.not_eq_true'] at hfresh
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨Ω₁, hupd, rfl, rfl⟩ := h
      refine .sharedBorrow (resolvePlace_of_resolvePlace? hres) hlook hvalid
        (Or.inr ⟨?_, State.freshLoan_of_hasLoan_false hfresh, rfl⟩) hupd huniq
      intro ℓ₀ w₀ hEq
      exact hnotShr ℓ₀ w₀ hEq
  | binop bop o₀ o₁ =>
    simp only [evalRval?] at h
    split at h <;> try contradiction
    rename_i v₀ Ω₁ heval₀
    split at h <;> try contradiction
    rename_i v₁ Ω₂ heval₁
    have h₀ := evalOp_of_evalOp? heval₀
    have h₁ := evalOp_of_evalOp? heval₁
    split at h <;> try contradiction
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpAdd h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpSub h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpMul h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpLe h₀ h₁
    · injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpEq h₀ h₁
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpArithSym (Or.inr rfl) (Or.inl rfl) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpCmpSym (Or.inr rfl) (Or.inr rfl) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hv₀, hv₁⟩, hsym⟩, hfresh⟩
      injection h with hEq; injection hEq with hv hΩ; subst hv hΩ
      exact .binOpCmpSym (Or.inr rfl) (Or.inl rfl) h₀ h₁ hv₀ hv₁ hsym
        (State.freshSym_of_hasSym_false hfresh)
  | unop _ _ | reservedBorrow _ | rawPtr _ =>
    simp [evalRval?] at h

/-! ## Computable State Reorganization (`ReorgStep`, `runReorgSteps?`) -/

/-- Next fresh-candidate anonymous variable index `u` in `Ω`. -/
def State.nextUnnamed (Ω : State) : Unnamed :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun (id, _) acc =>
    match id with
    | .unnamed u => max (u + 1) acc
    | .var _ => acc) 0

/-- Maximum loan ID + 1 in a value `v`. -/
def Val.nextLoanBound : Val → Nat
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ => ℓ + 1
  | .borrowMut ℓ v | .loanShr ℓ v => max (ℓ + 1) v.nextLoanBound
  | .left v _ | .right v _ => v.nextLoanBound
  | .pair v₀ v₁ => max v₀.nextLoanBound v₁.nextLoanBound
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => 0

/-- Next fresh-candidate loan ID `ℓ` in `Ω`. -/
def State.nextLoan (Ω : State) : Loan :=
  let b₁ := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun (_, v) acc => max v.nextLoanBound acc) 0
  let b₂ := Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v a => max v.nextLoanBound a) 0) acc) 0
  max b₁ b₂

/-- Maximum symbolic ID + 1 in a value `v`. -/
def Val.nextSymBound : Val → Nat
  | .sym σ _ => σ + 1
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right v _ => v.nextSymBound
  | .pair v₀ v₁ => max v₀.nextSymBound v₁.nextSymBound
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => 0

/-- Next fresh-candidate symbolic value ID `σ` in `Ω`. -/
def State.nextSym (Ω : State) : SymId :=
  let b₁ := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun (_, v) acc => max v.nextSymBound acc) 0
  let b₂ := Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v a => max v.nextSymBound a) 0) acc) 0
  max b₁ b₂

/-- Next fresh-candidate region abstraction ID `absId` in `Ω`. -/
def State.nextAbsId (Ω : State) : AbsId :=
  Ω.abs.foldr (fun A acc => max (A.absId + 1) acc) 0

/-- Computable `Reorg.endMutBorrow` given explicit holes `h_loan` and `h_borrow`. -/
def reorgEndMutHole? (Ω : State) (h_loan h_borrow : Hole) : Option State :=
  match Ω.lookup h_loan, Ω.lookup h_borrow with
  | some (.loanMut ℓ τ), some (.borrowMut ℓ' v) =>
    if ℓ == ℓ' && !h_borrow.insideBorrowedValue && !h_borrow.insideAbs &&
       v.canEndMutBor && decide (v.sizeof = τ.sizeof) &&
       (!h_loan.insideAbs || v.hasPlainTy τ) && decide (h_loan.UniqueAbsIn Ω) then
      match Ω.update h_borrow .bot with
      | some Ω₁ => Ω₁.update h_loan v
      | none => none
    else none
  | _, _ => none

theorem reorg_of_reorgEndMutHole? {Ω Ω' : State} {h_loan h_borrow : Hole}
    (h : reorgEndMutHole? Ω h_loan h_borrow = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndMutHole?] at h
  split at h <;> try contradiction
  rename_i ℓ τ ℓ' v hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hnotBor⟩, hnotAbs⟩, hvalid⟩, hsz⟩, hplain⟩, huniq⟩
  split at h <;> try contradiction
  rename_i Ω₁ hupd₁
  refine .endMutBorrow hloan hbor hnotBor hnotAbs hvalid hupd₁ h hsz ?_ huniq
  intro hins
  rcases hplain with hnot | hp
  · rw [hnot] at hins; contradiction
  · exact hp

/-- Computable `Reorg.endSharedReservedBorrow` given explicit holes `h` and `h_loan`. -/
def reorgEndShrBorHole? (Ω : State) (h h_loan : Hole) : Option State :=
  match Ω.lookup h, Ω.lookup h_loan with
  | some (.borrowShr ℓ), some (.loanShr ℓ' _) =>
    if ℓ == ℓ' && !h.insideBorrowedValue && !h.insideAbs then
      Ω.update h .bot
    else none
  | _, _ => none

theorem reorg_of_reorgEndShrBorHole? {Ω Ω' : State} {h h_loan : Hole}
    (hr : reorgEndShrBorHole? Ω h h_loan = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndShrBorHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ ℓ' v' hbor hloan
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
  rcases hcond with ⟨⟨rfl, hnotBor⟩, hnotAbs⟩
  exact .endSharedReservedBorrow hbor (Or.inl rfl) hnotBor hnotAbs hloan hr

/-- Computable `Reorg.endSharedLoan` given explicit hole `h_loan`. -/
def reorgEndShrLoanHole? (Ω : State) (h_loan : Hole) : Option State :=
  match Ω.lookup h_loan with
  | some (.loanShr ℓ v) =>
    if !Ω.hasBorrowShrRes ℓ && decide (h_loan.UniqueAbsIn Ω) then
      match Ω.update h_loan v with
      | some Ω' => if !h_loan.insideAbs || !Ω'.hasLoan ℓ then some Ω' else none
      | none => none
    else none
  | _ => none

theorem reorg_of_reorgEndShrLoanHole? {Ω Ω' : State} {h_loan : Hole}
    (hr : reorgEndShrLoanHole? Ω h_loan = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndShrLoanHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ v hloan
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, huniq⟩
  split at hr <;> try contradiction
  rename_i Ω₁ hupd
  split at hr <;> try contradiction
  rename_i hfres
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfres
  injection hr with hEq; subst hEq
  refine .endSharedLoan hloan (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor) hupd ?_ huniq
  intro hins
  rcases hfres with hnot | hf
  · rw [hnot] at hins; contradiction
  · exact State.freshLoan_of_hasLoan_false hf

/-- Computable `ReleaseAbsVals` for `Reorg.endAbstraction`. -/
def releaseAbsVals? (Ω : State) : List Val → Option State
  | [] => some Ω
  | v :: vs =>
    if v.hasNoLoansOrBorrows then
      releaseAbsVals? Ω vs
    else match v with
    | .borrowShr ℓ =>
      let u := Ω.nextUnnamed
      if (Ω (.unnamed u)).isNone then
        releaseAbsVals? (Ω.set (.unnamed u) (.borrowShr ℓ)) vs
      else none
    | .borrowMut ℓ v' =>
      let u := Ω.nextUnnamed
      let σ := Ω.nextSym
      if v'.isPlainOrIgnored && (Ω (.unnamed u)).isNone && !Ω.hasSym σ then
        releaseAbsVals? (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ v'.ty))) vs
      else none
    | _ => none

theorem releaseAbsVals_of_releaseAbsVals? {Ω Ω' : State} {vals : List Val}
    (h : releaseAbsVals? Ω vals = some Ω') : ReleaseAbsVals Ω vals Ω' := by
  induction vals generalizing Ω with
  | nil =>
    simp only [releaseAbsVals?, Option.some.injEq] at h
    subst h
    exact .nil Ω
  | cons v vs ih =>
    simp only [releaseAbsVals?] at h
    split at h
    · rename_i hplain
      exact .plain hplain (ih h)
    · split at h <;> try contradiction
      · rename_i ℓ
        split at h <;> try contradiction
        rename_i hfresh
        exact .sharedBorrow (Option.isNone_iff_eq_none.mp hfresh) (ih h)
      · rename_i ℓ v' _
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨hv', hfreshAnon⟩, hfreshSym⟩
        exact .mutBorrow (Option.isNone_iff_eq_none.mp hfreshAnon)
          (State.freshSym_of_hasSym_false hfreshSym) (ih h) v'.sizeof_ty.symm rfl hv'

/-- Computable `Reorg.endAbstraction` given `absId`. -/
def reorgEndAbs? (Ω : State) (absId : AbsId) : Option State :=
  match Ω.findAbs? absId with
  | some A =>
    if A.absId == absId && decide (Ω.UniqueAbsAt absId) then
      releaseAbsVals? (Ω.removeAbs absId) A.vals
    else none
  | none => none

theorem reorg_of_reorgEndAbs? {Ω Ω' : State} {absId : AbsId}
    (h : reorgEndAbs? Ω absId = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgEndAbs?] at h
  split at h <;> try contradiction
  rename_i A hfind
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨hId, huniq⟩
  subst hId
  exact .endAbstraction (Or.inr rfl) hfind (releaseAbsVals_of_releaseAbsVals? h) huniq

/-- Kernel-reducible environment map helper avoiding `ExtTreeMap.filterMap`. -/
def mapEnvList (f : Val → Val) : List (Ident × Val) → Env
  | [] => Iris.Std.PartialMap.empty (M := StateF)
  | (id, v) :: rest => Iris.Std.PartialMap.insert (M := StateF) (mapEnvList f rest) id (f v)

theorem get?_mapEnvList (f : Val → Val) (xs : List (Ident × Val)) (id : Ident) :
    Iris.Std.PartialMap.get? (M := StateF) (mapEnvList f xs) id = (xs.lookup id).map f := by
  induction xs with
  | nil => simp [mapEnvList]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [mapEnvList, List.lookup]
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := StateF)]
    by_cases h : k = id
    · subst h; simp
    · have h' : (id == k) = Bool.false := beq_false_of_ne (Ne.symm h)
      simp [h, h', ih]

theorem lookup_eq_of_nodupKeys {xs : List (Ident × Val)}
    (hnodup : (xs.map Prod.fst).Nodup) {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) : xs.lookup id = some v := by
  induction xs with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · simp [List.lookup]
    · have hne : id ≠ k := fun hEq => hnodup.1 ⟨(id, v), hmem, hEq⟩
      simp [List.lookup, beq_false_of_ne hne, ih hnodup.2 hmem]

theorem mem_of_lookup_eq_some {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hlook : xs.lookup id = some v) : (id, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at hlook
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.lookup] at hlook
    by_cases h : id == k
    · simp only [h, Option.some.injEq] at hlook
      subst hlook
      rw [eq_of_beq h]
      exact List.mem_cons_self
    · simp only [h] at hlook
      exact List.mem_cons_of_mem _ (ih hlook)

theorem toList_lookup_eq_get? (Ω : State) (id : Ident) :
    (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).lookup id = Ω id := by
  have hnodup : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).map Prod.fst).Nodup :=
    Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := StateF) (m := Ω.env)
  cases h : Ω id with
  | some v =>
    have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr h
    exact lookup_eq_of_nodupKeys hnodup hmem
  | none =>
    cases hlook : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).lookup id with
    | none => rfl
    | some v =>
      have hmem := mem_of_lookup_eq_some hlook
      have hget : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      rw [h] at hget; contradiction

/-- Kernel-reducible version of `State.substSym` for use with `decide`. -/
def State.substSymFast (Ω : State) (σ : SymId) (w : Val) : State :=
  { env := mapEnvList (Val.substSym σ w) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)
    abs := Ω.abs.map (RegionAbs.substSym σ w) }

@[simp]
theorem State.substSymFast_eq_substSym (Ω : State) (σ : SymId) (w : Val) :
    Ω.substSymFast σ w = Ω.substSym σ w := by
  apply State.ext
  · intro id
    change Iris.Std.PartialMap.get? (M := StateF)
      (mapEnvList (Val.substSym σ w) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)) id =
      (Ω.substSym σ w) id
    rw [get?_mapEnvList, toList_lookup_eq_get?, State.substSym_apply]
  · rfl

/-- Kernel-reducible version of `State.substLoan` for use with `decide`. -/
def State.substLoanFast (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  { env := mapEnvList (Val.substLoan ℓ_new ℓ_old) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)
    abs := Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old) }

@[simp]
theorem State.substLoanFast_eq_substLoan (Ω : State) (ℓ_new ℓ_old : Loan) :
    Ω.substLoanFast ℓ_new ℓ_old = Ω.substLoan ℓ_new ℓ_old := by
  apply State.ext
  · intro id
    change Iris.Std.PartialMap.get? (M := StateF)
      (mapEnvList (Val.substLoan ℓ_new ℓ_old) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)) id =
      (Ω.substLoan ℓ_new ℓ_old) id
    rw [get?_mapEnvList, toList_lookup_eq_get?, State.substLoan_apply]
  · rfl

/-- Computable `Reorg.expandPair` given explicit hole `h`. -/
def reorgExpandPair? (Ω : State) (h : Hole) : Option State :=
  match Ω.lookup h with
  | some (.sym _ (.pair τ₀ τ₁)) =>
    let σ₀ := Ω.nextSym
    let σ₁ := Ω.nextSym + 1
    if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) then
      Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
    else none
  | _ => none

theorem reorg_of_reorgExpandPair? {Ω Ω' : State} {h : Hole}
    (hr : reorgExpandPair? Ω h = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  simp only [reorgExpandPair?] at hr
  split at hr <;> try contradiction
  rename_i σ τ₀ τ₁ hlook
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hfresh₀, hfresh₁⟩, huniq⟩
  exact .expandPair (Or.inr rfl) hlook
    (State.freshSym_of_hasSym_false hfresh₀)
    (State.freshSym_of_hasSym_false hfresh₁)
    (Nat.ne_of_lt (Nat.lt_succ_self Ω.nextSym))
    hr huniq

/-- High-level reorganization step descriptor (automatically locates holes by loan ID). -/
inductive ReorgStep where
  | endMut (ℓ : Loan)
  | endShrBor (ℓ : Loan)
  | endShrLoan (ℓ : Loan)
  | endAbs (absId : AbsId)
  | expandPair (h : Hole)
  deriving DecidableEq, Repr

/-- Execute a single `ReorgStep`. -/
def runReorgStep? (Ω : State) : ReorgStep → Option State
  | .endMut ℓ =>
    match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ with
    | some h_loan, some h_bor => reorgEndMutHole? Ω h_loan h_bor
    | _, _ => none
  | .endShrBor ℓ =>
    match Ω.findShrBorrowHole? ℓ, Ω.findSharedLoanHole? ℓ with
    | some h_bor, some h_loan => reorgEndShrBorHole? Ω h_bor h_loan
    | _, _ => none
  | .endShrLoan ℓ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan => reorgEndShrLoanHole? Ω h_loan
    | none => none
  | .endAbs absId => reorgEndAbs? Ω absId
  | .expandPair h => reorgExpandPair? Ω h

theorem reorg_of_runReorgStep? {Ω Ω' : State} {step : ReorgStep}
    (h : runReorgStep? Ω step = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  cases step with
  | endMut ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgEndMutHole? h
  | endShrBor ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgEndShrBorHole? h
  | endShrLoan ℓ =>
    simp only [runReorgStep?] at h
    split at h <;> try contradiction
    exact reorg_of_reorgEndShrLoanHole? h
  | endAbs absId =>
    exact reorg_of_reorgEndAbs? h
  | expandPair h_hole =>
    exact reorg_of_reorgExpandPair? h

/-- Execute a sequence of `ReorgStep`s. -/
def runReorgSteps? (Ω : State) : List ReorgStep → Option State
  | [] => some Ω
  | s :: ss =>
    match runReorgStep? Ω s with
    | some Ω₁ => runReorgSteps? Ω₁ ss
    | none => none

theorem reorg_of_runReorgSteps? {Ω Ω' : State} {steps : List ReorgStep}
    (h : runReorgSteps? Ω steps = some Ω' := by decide) : Reorg .llbcSharp Ω Ω' := by
  induction steps generalizing Ω with
  | nil =>
    simp only [runReorgSteps?, Option.some.injEq] at h
    subst h
    exact .none Ω
  | cons s ss ih =>
    simp only [runReorgSteps?] at h
    split at h <;> try contradiction
    rename_i Ω₁ hs
    exact .seq (reorg_of_runReorgStep? hs) (ih h)

/-! ## Computable `StateRel` Steps (`StateRelStep`, `runStateRelSteps?`) -/

/-- Erase an anonymous variable `.unnamed u` whose value has no loans or borrows (`ToAbs.empty`). -/
theorem StateRel.eraseAnon {Ω : State} {u : Unnamed} {v : Val}
    (hlook : Ω (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows = Bool.true := by decide) :
    StateRel Ω (Ω.erase (.unnamed u)) := by
  have hstep := StateRel.toAbs hlook (.empty hplain) List.nodup_nil (by nofun)
  simpa using hstep

/-- Computable single-anonymous-variable erasure step. -/
def eraseAnonStep? (Ω : State) (u : Unnamed) : Option State :=
  match Ω (.unnamed u) with
  | some v => if v.hasNoLoansOrBorrows then some (Ω.erase (.unnamed u)) else none
  | none => some Ω

theorem stateRel_of_eraseAnonStep? {Ω Ω' : State} {u : Unnamed}
    (h : eraseAnonStep? Ω u = some Ω') : StateRel Ω Ω' := by
  simp only [eraseAnonStep?] at h
  cases hlook : Ω (.unnamed u) with
  | none =>
    simp only [hlook, Option.some.injEq] at h
    subst h; exact .refl Ω
  | some v =>
    simp only [hlook] at h
    split at h <;> try contradiction
    rename_i hp
    injection h with hEq; subst hEq
    exact StateRel.eraseAnon hlook hp

/-- Computable multi-anonymous-variable erasure. -/
def eraseAnons? (Ω : State) : List Unnamed → Option State
  | [] => some Ω
  | u :: us =>
    match eraseAnonStep? Ω u with
    | some Ω₁ => eraseAnons? Ω₁ us
    | none => none

theorem stateRel_of_eraseAnons? {Ω Ω' : State} {us : List Unnamed}
    (h : eraseAnons? Ω us = some Ω') : StateRel Ω Ω' := by
  induction us generalizing Ω with
  | nil =>
    simp only [eraseAnons?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons u us ih =>
    simp only [eraseAnons?] at h
    split at h <;> try contradiction
    rename_i Ω₁ h₁
    exact .trans (stateRel_of_eraseAnonStep? h₁) (ih h)

/-- All anonymous variable indices currently bound in `Ω.env`. -/
def State.allUnnamed (Ω : State) : List Unnamed :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, _) =>
    match id with
    | .unnamed u => some u
    | .var _ => none

/-- Computable variable clearing (`x ↦ v` to `x ↦ .bot τ` when `v` has no loans or borrows). -/
def clearVarStep? (Ω : State) (x : Var) (τ : Ty) : Option State :=
  match Ω (.var x) with
  | some v =>
    if v == .bot τ then some Ω
    else
      let Ω₁ := Ω.set (.var x) (.bot τ)
      let u := Ω₁.nextUnnamed
      if !v.hasOuterLoan && v.hasNoLoansOrBorrows && decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone then
        some Ω₁
      else none
  | none => none

theorem stateRel_of_clearVarStep? {Ω Ω' : State} {x : Var} {τ : Ty}
    (h : clearVarStep? Ω x τ = some Ω') : StateRel Ω Ω' := by
  simp only [clearVarStep?] at h
  split at h <;> try contradiction
  rename_i v hlook
  split at h
  · injection h with hEq; subst hEq; exact .refl Ω
  · split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hnoLoan, hnoBor⟩, hsz⟩, hfresh⟩
    injection h with hEq; subst hEq
    let Ω₁ := Ω.set (.var x) (.bot τ)
    let u := Ω₁.nextUnnamed
    have hfresh' : Ω₁ (.unnamed u) = none := Option.isNone_iff_eq_none.mp hfresh
    have hstep₁ : StateRel Ω (Ω₁.set (.unnamed u) v) :=
      StateRel.moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl hfresh' hsz
    have hstep₂ : StateRel (Ω₁.set (.unnamed u) v) ((Ω₁.set (.unnamed u) v).erase (.unnamed u)) :=
      StateRel.eraseAnon (State.set_self Ω₁ (.unnamed u) v) hnoBor
    rw [State.erase_set_of_none hfresh'] at hstep₂
    exact StateRel.trans hstep₁ hstep₂

/-- Computable multi-variable clearing. -/
def clearVars? (Ω : State) : List (Var × Ty) → Option State
  | [] => some Ω
  | (x, τ) :: xs =>
    match clearVarStep? Ω x τ with
    | some Ω₁ => clearVars? Ω₁ xs
    | none => none

theorem stateRel_of_clearVars? {Ω Ω' : State} {xs : List (Var × Ty)}
    (h : clearVars? Ω xs = some Ω') : StateRel Ω Ω' := by
  induction xs generalizing Ω with
  | nil =>
    simp only [clearVars?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons p xs ih =>
    rcases p with ⟨x, τ⟩
    simp only [clearVars?] at h
    split at h <;> try contradiction
    rename_i Ω₁ h₁
    exact .trans (stateRel_of_clearVarStep? h₁) (ih h)

/-- Split a list of values at the first occurrence of `target`. -/
def splitAtVal (target : Val) : List Val → List Val × List Val
  | [] => ([], [])
  | v :: vs =>
    if v == target then ([], vs)
    else
      let (pre, suf) := splitAtVal target vs
      (v :: pre, suf)

/-- Find the inner value `v` of a top-level `.loanShr ℓ v` in a list of abstraction values. -/
def findLoanShrVal? (ℓ : Loan) : List Val → Option Val
  | [] => none
  | .loanShr ℓ' v :: rest => if ℓ' == ℓ then some v else findLoanShrVal? ℓ rest
  | _ :: rest => findLoanShrVal? ℓ rest

theorem mem_loanShr_of_findLoanShrVal? {ℓ : Loan} {vals : List Val} {v : Val}
    (h : findLoanShrVal? ℓ vals = some v) : .loanShr ℓ v ∈ vals := by
  induction vals with
  | nil => simp [findLoanShrVal?] at h
  | cons hd tl ih =>
    cases hd with
    | loanShr ℓ' w =>
      simp only [findLoanShrVal?] at h
      split at h
      · rename_i hEq
        injection h with hv; subst hv
        rw [eq_of_beq hEq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | _ =>
      simp only [findLoanShrVal?] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- High-level `StateRel` step descriptor. -/
inductive StateRelStep where
  | eraseAnon (u : Unnamed)
  | eraseAllAnons
  | clearVar (x : Var) (τ : Ty)
  | clearVars (vars : List (Var × Ty))
  | toSym (h : Hole) (σ : SymId) (τ : Ty)
  | moveVarToAnon (x : Var) (τ : Ty) (u : Unnamed)
  | anonMutBorToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | anonMutBorMutLoanToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | anonShrBorToAbs (u : Unnamed) (absId : AbsId) (regions : List RegionVar := [])
  | reborrowMutBorAbs (h : Hole) (ℓ_new : Loan) (absId : AbsId) (regions : List RegionVar := [])
  | reborrowMutLoanAbs (h : Hole) (ℓ_new : Loan) (absId : AbsId) (regions : List RegionVar := [])
  | freshMutLoanAbs (h : Hole) (ℓ_new : Loan) (absId : AbsId) (regions : List RegionVar := [])
  | mergeUnion (absId₀ absId₁ newAbsId : AbsId)
  | mergeMutCancel (absId₀ absId₁ newAbsId : AbsId) (ℓ : Loan) (τ : Ty := .int)
  | mergeShrCancel (absId₀ absId₁ newAbsId : AbsId) (ℓ : Loan)
  | absEndSharedLoan (h : Hole)
  | absClearValue (absId : AbsId) (idx : Nat)
  | absDeconstructPair (absId : AbsId) (idx : Nat)
  | absCommAppend (absId : AbsId) (k : Nat)
  | substLoan (ℓ_new ℓ_old : Loan)
  deriving DecidableEq, Repr

/-- Execute a single `StateRelStep`. -/
def runStateRelStep? (Ω : State) : StateRelStep → Option State
  | .eraseAnon u => eraseAnonStep? Ω u
  | .eraseAllAnons => eraseAnons? Ω Ω.allUnnamed
  | .clearVar x τ => clearVarStep? Ω x τ
  | .clearVars vars => clearVars? Ω vars
  | .toSym h σ τ =>
    match Ω.lookup h, Ω.update h (.sym σ τ) with
    | some v, some Ω' =>
      if v.isPlainVal && !Ω.hasSym σ && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ) &&
         decide (h.UniqueAbsIn Ω) then some Ω' else none
    | _, _ => none
  | .moveVarToAnon x τ u =>
    match Ω (.var x) with
    | some v =>
      let Ω₁ := Ω.set (.var x) (.bot τ)
      if !v.hasOuterLoan && decide (v.sizeof = τ.sizeof) && (Ω₁ (.unnamed u)).isNone then
        some (Ω₁.set (.unnamed u) v)
      else none
    | none => none
  | .anonMutBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ v) =>
      if v.hasNoBorrowsOrBot && v.hasNoLoansOrBorrows && !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }])
      else none
    | _ => none
  | .anonMutBorMutLoanToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }])
      else none
    | _ => none
  | .anonShrBorToAbs u absId regions =>
    match Ω (.unnamed u) with
    | some (.borrowShr ℓ) =>
      if !Ω.hasAbsId absId then
        some ((Ω.erase (.unnamed u)).pushAbsList
          [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }])
      else none
    | _ => none
  | .reborrowMutBorAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.borrowMut ℓ₀ v) =>
      match Ω.update h (.borrowMut ℓ_new v) with
      | some Ω₁ =>
        let u := Ω₁.nextUnnamed
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           decide (h.UniqueAbsIn Ω) then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored v.ty), .loanMut ℓ_new v.ty] })
        else none
      | none => none
    | _ => none
  | .reborrowMutLoanAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some (.loanMut ℓ₀ τ) =>
      match Ω.update h (.loanMut ℓ_new τ) with
      | some Ω₁ =>
        let u := Ω₁.nextUnnamed
        if !Ω.hasLoan ℓ_new && (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           !h.insideSharedValue && !h.insideAbs then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored τ), .loanMut ℓ₀ τ] })
        else none
      | none => none
    | _ => none
  | .freshMutLoanAbs h ℓ_new absId regions =>
    match Ω.lookup h with
    | some v =>
      match Ω.update h (.loanMut ℓ_new v.ty) with
      | some Ω₁ =>
        let u := Ω₁.nextUnnamed
        if v.hasNoLoansOrBorrows && v.hasNoBorrowsOrBot && !Ω.hasLoan ℓ_new &&
           (Ω₁ (.unnamed u)).isNone && !Ω₁.hasAbsId absId &&
           !h.insideSharedValue && !h.insideAbs then
          some (Ω₁.pushAbs
            { absId := absId, regions := regions, vals := [.borrowMut ℓ_new (.ignored v.ty)] })
        else none
      | none => none
    | none => none
  | .mergeUnion absId₀ absId₁ newAbsId =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId then
        some (Ω_rem.pushAbs
          { absId := newAbsId
            regions := A₀.regions ++ A₁.regions
            vals := A₀.vals ++ A₁.vals })
      else none
    | _, _ => none
  | .mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let (pre₀, suf₀) := splitAtVal (.loanMut ℓ τ) A₀.vals
      let (pre₁, suf₁) := splitAtVal (.borrowMut ℓ (.ignored τ)) A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A_new : RegionAbs :=
        { absId := newAbsId
          regions := A₀.regions ++ A₁.regions
          vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         A₀.vals == pre₀ ++ [.loanMut ℓ τ] ++ suf₀ &&
         A₁.vals == pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoan ℓ && !A_new.containsLoan ℓ then
        some (Ω_rem.pushAbs A_new)
      else none
    | _, _ => none
  | .mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      match findLoanShrVal? ℓ A₀.vals with
      | some _ =>
        let (pre₁, suf₁) := splitAtVal (.borrowShr ℓ) A₁.vals
        let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
        let A_new : RegionAbs :=
          { absId := newAbsId
            regions := A₀.regions ++ A₁.regions
            vals := A₀.vals ++ (pre₁ ++ suf₁) }
        if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
           A₁.vals == pre₁ ++ [.borrowShr ℓ] ++ suf₁ &&
           decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
           !Ω_rem.hasAbsId newAbsId && !Ω_rem.hasLoanShr ℓ then
          some (Ω_rem.pushAbs A_new)
        else none
      | none => none
    | _, _ => none
  | .absEndSharedLoan h_hole =>
    match Ω.lookup h_hole with
    | some (.loanShr ℓ v) =>
      if h_hole.insideAbs && !Ω.hasBorrowShrRes ℓ && decide (h_hole.UniqueAbsIn Ω) then
        match Ω.update h_hole v with
        | some Ω₁ => if !Ω₁.hasLoan ℓ then some Ω₁ else none
        | none => none
      else none
    | _ => none
  | .absClearValue absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some v =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v.hasNoLoansOrBorrows &&
           A.vals == pre ++ [v] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ suf))
        else none
      | none => none
    | none => none
  | .absDeconstructPair absId idx =>
    match Ω.findAbs? absId with
    | some A =>
      match A.vals[idx]? with
      | some (.pair v₀ v₁) =>
        let pre := A.vals.take idx
        let suf := A.vals.drop (idx + 1)
        if A.absId == absId && v₀.hasNoBorrows && v₁.hasNoBorrows &&
           A.vals == pre ++ [.pair v₀ v₁] ++ suf && decide (Ω.UniqueAbsAt absId) then
          some (Ω.updateAbsVals absId (pre ++ [v₀, v₁] ++ suf))
        else none
      | _ => none
    | none => none
  | .absCommAppend absId k =>
    match Ω.findAbs? absId with
    | some A =>
      let vs₁ := A.vals.take k
      let vs₂ := A.vals.drop k
      if A.absId == absId && A.vals == vs₁ ++ vs₂ && decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (vs₂ ++ vs₁))
      else none
    | none => none
  | .substLoan ℓ_new ℓ_old =>
    if !Ω.hasLoan ℓ_new && Ω.validSubstLoanBool ℓ_old then
      some (Ω.substLoanFast ℓ_new ℓ_old)
    else none

theorem stateRel_of_runStateRelStep? {Ω Ω' : State} {step : StateRelStep}
    (h : runStateRelStep? Ω step = some Ω' := by decide) : StateRel Ω Ω' := by
  cases step with
  | eraseAnon u => exact stateRel_of_eraseAnonStep? h
  | eraseAllAnons => exact stateRel_of_eraseAnons? h
  | clearVar x τ => exact stateRel_of_clearVarStep? h
  | clearVars vars => exact stateRel_of_clearVars? h
  | toSym h_hole σ τ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hlook hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hplain, hfresh⟩, hsz⟩, hty⟩, huniq⟩
    injection h with hEq; subst hEq
    exact .toSymbolic hlook hplain (State.freshSym_of_hasSym_false hfresh) hupd hsz hty huniq
  | moveVarToAnon x τ u =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hnoLoan, hsz⟩, hfresh⟩
    injection h with hEq; subst hEq
    exact .moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl
      (Option.isNone_iff_eq_none.mp hfresh) hsz
  | anonMutBorToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hnoBorBot, hnoLoanBor⟩, hfreshAbs⟩
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowMut ℓ v)
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored v.ty)] }] :=
      .mutBorrow absId regions hnoBorBot (.empty hnoLoanBor) (by simp) v.sizeof_ty.symm
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonMutBorMutLoanToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ ℓ₁ τ hlook
    split at h <;> try contradiction
    rename_i hfreshAbs
    simp only [Bool.not_eq_true'] at hfreshAbs
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
        [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }] :=
      .mutBorrow absId regions rfl (.mutLoan (absId + 1) [] ℓ₁ τ) (by simp) rfl
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | anonShrBorToAbs u absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ hlook
    split at h <;> try contradiction
    rename_i hfreshAbs
    simp only [Bool.not_eq_true'] at hfreshAbs
    injection h with hEq; subst hEq
    have htoAbs : ToAbs (.borrowShr ℓ)
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }] :=
      .sharedBorrow absId regions ℓ
    exact .toAbs hlook htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact State.freshAbsId_of_hasAbsId_false hfreshAbs)
  | reborrowMutBorAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hfreshLoan, hfreshAnon⟩, hfreshAbs⟩, huniq⟩
    injection h with hEq; subst hEq
    exact StateRel.le_reborrow_mutBorrow_abs hlook
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) v.sizeof_ty.symm huniq
  | reborrowMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ₀ τ hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hfreshLoan, hfreshAnon⟩, hfreshAbs⟩, hnotInShr⟩, hnotInAbs⟩
    injection h with hEq; subst hEq
    exact StateRel.le_reborrow_mutLoan_abs hlook
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) hnotInShr hnotInAbs
  | freshMutLoanAbs h_hole ℓ_new absId regions =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i v hlook
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hnoLoanBor, hnoBorBot⟩, hfreshLoan⟩, hfreshAnon⟩, hfreshAbs⟩, hnotInShr⟩, hnotInAbs⟩
    injection h with hEq; subst hEq
    exact StateRel.le_fresh_mutLoan_abs hlook hnoLoanBor hnoBorBot
      (State.freshLoan_of_hasLoan_false hfreshLoan) hupd
      (Option.isNone_iff_eq_none.mp hfreshAnon)
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) v.sizeof_ty.symm rfl hnotInShr hnotInAbs
  | mergeUnion absId₀ absId₁ newAbsId =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne (.union A₀ A₁ newAbsId) huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ hw) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con)
  | mergeMutCancel absId₀ absId₁ newAbsId ℓ τ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₀⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoLoanRem⟩, hnoLoanA⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne (.mutCancel hvals₀ hvals₁ (.union _ _ newAbsId)) huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₁ | rfl | hs₁
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp₁)) hw_con)
      · simp [Val.containsBorrowShrRes] at hw_con
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs₁)) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₀] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₀ | rfl | hs₀
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_left _ hp₀)) hw_con)
      · simp only [Val.containsLoanMut, beq_iff_eq] at hw_con
        subst hw_con
        exact ⟨State.freshLoan_of_hasLoan_false hnoLoanRem, hnoLoanA⟩
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ (List.mem_append_right _ hs₀)) hw_con)
  | mergeShrCancel absId₀ absId₁ newAbsId ℓ =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i v_loan hfindLoan
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfreshAbs⟩, hnoLoanShr⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne
      (.sharedCancel (mem_loanShr_of_findLoanShrVal? hfindLoan) hvals₁ (.union _ _ newAbsId))
      huniq₀ huniq₁
      (State.freshAbsId_of_hasAbsId_false hfreshAbs) ?_ ?_
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      rw [hvals₁] at hw
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hw
      rcases hw with hp₁ | rfl | hs₁
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_left _ hp₁)) hw_con)
      · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw_con
        subst hw_con
        exact State.not_containsLoanShr_of_hasLoanShr_false hnoLoanShr
      · exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_right _ (List.mem_append_right _ hs₁)) hw_con)
    · intro ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      exact False.elim (List.any_eq_false.mp h₂ w (List.mem_append_left _ hw) hw_con)
  | absEndSharedLoan h_hole =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i ℓ v hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hinAbs, hnoBor⟩, huniq⟩
    split at h <;> try contradiction
    rename_i Ω₁ hupd
    split at h <;> try contradiction
    rename_i hfresh
    simp only [Bool.not_eq_true'] at hfresh
    injection h with hEq; subst hEq
    exact .absEndSharedLoan hinAbs hlook
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor)
      hupd (State.freshLoan_of_hasLoan_false hfresh) huniq
  | absClearValue absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i v _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hId, hplain⟩, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair absId idx =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i v₀ v₁ _
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hId, hplain₀⟩, hplain₁⟩, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absCommAppend absId k =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact StateRel.absPerm_append_comm hA hvals huniq
  | substLoan ℓ_new ℓ_old =>
    simp only [runStateRelStep?] at h
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h with hEq; subst hEq
    rw [State.substLoanFast_eq_substLoan]
    exact .substLoan (State.freshLoan_of_hasLoan_false hcond.1)
      (State.validSubstLoan_of_validSubstLoanBool hcond.2)

/-- Execute a sequence of `StateRelStep`s and optionally verify extensional equality with target `Ω_target`. -/
def runStateRelSteps? (Ω : State) : List StateRelStep → Option State
  | [] => some Ω
  | s :: ss =>
    match runStateRelStep? Ω s with
    | some Ω₁ => runStateRelSteps? Ω₁ ss
    | none => none

theorem stateRel_of_runStateRelSteps? {Ω Ω' : State} {steps : List StateRelStep}
    (h : runStateRelSteps? Ω steps = some Ω' := by decide) : StateRel Ω Ω' := by
  induction steps generalizing Ω with
  | nil =>
    simp only [runStateRelSteps?, Option.some.injEq] at h; subst h; exact .refl Ω
  | cons s ss ih =>
    simp only [runStateRelSteps?] at h
    split at h <;> try contradiction
    rename_i Ω₁ hs
    exact .trans (stateRel_of_runStateRelStep? hs) (ih h)

/-- Check that running `steps` from `Ω` produces a state extensionally equal to `Ω_target`. -/
def checkStateRelToTarget (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Bool :=
  match runStateRelSteps? Ω steps with
  | some Ω' => Ω'.stateBeq Ω_target
  | none => Bool.false

theorem stateRel_of_checkStateRelToTarget {Ω Ω_target : State} {steps : List StateRelStep}
    (h : checkStateRelToTarget Ω steps Ω_target = Bool.true := by decide) :
    StateRel Ω Ω_target := by
  simp only [checkStateRelToTarget] at h
  split at h <;> try contradiction
  rename_i Ω' hrun
  exact .trans (stateRel_of_runStateRelSteps? hrun) (StateRel.of_stateBeq h)

/-! ## Computable `SymEvalStmt` & Modular Call (`InstSig`) Helpers -/

theorem SymEvalStmt.seq_singleton {prog : Prog} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {S : List (Outcome × State)}
    (h₀ : SymEvalStmt prog Ω₀ s₀ [(.unit, Ω₁)])
    (h₁ : SymEvalStmt prog Ω₁ s₁ S) :
    SymEvalStmt prog Ω₀ (.seq s₀ s₁) S := by
  simpa using SymEvalStmt.seq h₀ (.consUnit h₁ (.nil s₁))

theorem SymEvalStmtHLLC.seq_singleton {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr}
    {e₀ e₁ : HLLC.Expr}
    (h₀ : SymEvalStmtHLLC prog prog_hllc Ω₀ s₀ [(.unit, Ω₁)] [e₁] e₀)
    (h₁ : SymEvalStmtHLLC prog prog_hllc Ω₁ s₁ S K e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.seq s₀ s₁) S K e₀ := by
  simpa using SymEvalStmtHLLC.seq h₀ (.consUnit h₁ (.nil s₁))

/-- Computable single-step assignment `Ω ⊢_{llbc#} p := rv ⇝ [(.unit, Ω')]`. -/
def stepAssign? (Ω : State) (p : Place) (rv : Rval) : Option State :=
  match evalRval? Ω Ω.nextLoan Ω.nextSym rv with
  | some (v, Ω') =>
    match resolvePlace? Ω' .mut p with
    | some h =>
      match Ω'.lookup h, Ω'.update h v with
      | some v_p, some Ω'' =>
        let u := Ω''.nextUnnamed
        if v_p.canOverwriteInAssign && (Ω'' (.unnamed u)).isNone &&
           decide (v_p.sizeof = p.ty.sizeof) && decide (v.sizeof = p.ty.sizeof) then
          some (Ω''.set (.unnamed u) v_p)
        else none
      | _, _ => none
    | none => none
  | none => none

theorem symEvalStmt_assign_of_stepAssign? {prog : Prog} {Ω Ω' : State} {p : Place} {rv : Rval}
    (h : stepAssign? Ω p rv = some Ω' := by decide) :
    SymEvalStmt prog Ω (.assign p rv) [(.unit, Ω')] := by
  simp only [stepAssign?] at h
  split at h <;> try contradiction
  rename_i v Ω₁ hrv
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω₂ hlook hupd
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  exact .assign (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v

theorem symEvalStmtHLLC_assign_of_stepAssign? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {rv : Rval} {k : HLLC.Expr}
    (h : stepAssign? Ω p rv = some Ω' := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω')] [k]
      (.letIn p.rootVar (translatePlaceUpdate p (translateRval rv)) k) := by
  simp only [stepAssign?] at h
  split at h <;> try contradiction
  rename_i v Ω₁ hrv
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω₂ hlook hupd
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  exact .assign (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v

theorem symEvalStmtHLLC_assignRet_of_stepAssign? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {rv : Rval} {k : HLLC.Expr}
    (h : stepAssign? Ω p rv = some Ω' := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω')] [k] k := by
  simp only [stepAssign?] at h
  split at h <;> try contradiction
  rename_i v Ω₁ hrv
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω₂ hlook hupd
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  exact .assignRet (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v

/-- Computable single-step output `Ω ⊢_{llbc#} output p ⇝ [(.unit, Ω)]`. -/
def stepOutput? (Ω : State) (p : Place) : Option State :=
  match readPlace? Ω .imm p with
  | some v =>
    match copyVal? Ω Ω.nextSym v with
    | some _ => some Ω
    | none => none
  | none => none

theorem symEvalStmt_output_of_stepOutput? {prog : Prog} {Ω Ω' : State} {p : Place}
    (h : stepOutput? Ω p = some Ω' := by decide) :
    SymEvalStmt prog Ω (.output p) [(.unit, Ω')] := by
  simp only [stepOutput?] at h
  split at h <;> try contradiction
  rename_i v hrd
  split at h <;> try contradiction
  rename_i v' hcopy
  injection h with hEq; subst hEq
  exact .output (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)

theorem symEvalStmtHLLC_output_of_stepOutput? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {k : HLLC.Expr}
    (h : stepOutput? Ω p = some Ω' := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω (.output p) [(.unit, Ω')] [k] k := by
  simp only [stepOutput?] at h
  split at h <;> try contradiction
  rename_i v hrd
  split at h <;> try contradiction
  rename_i v' hcopy
  injection h with hEq; subst hEq
  exact .output (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)

/-- Computable argument list evaluation `EvalArgs .llbcSharp`. -/
def evalArgs? (Ω : State) : List Operand → Option (List Val × State)
  | [] => some ([], Ω)
  | op :: ops =>
    match evalOp? Ω Ω.nextSym op with
    | some (v, Ω₁) =>
      match evalArgs? Ω₁ ops with
      | some (vs, Ω₂) => some (v :: vs, Ω₂)
      | none => none
    | none => none

theorem evalArgs_of_evalArgs? {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (h : evalArgs? Ω ops = some (vs, Ω') := by decide) : EvalArgs .llbcSharp Ω ops vs Ω' := by
  induction ops generalizing Ω vs Ω' with
  | nil =>
    simp only [evalArgs?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .nil Ω
  | cons op ops ih =>
    simp only [evalArgs?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hop
    split at h <;> try contradiction
    rename_i vs₁ Ω₂ hops
    injection h with hEq; injection hEq with hvs hΩ; subst hvs hΩ
    exact .cons (evalOp_of_evalOp? hop) (ih hops)

/-- Computable `ProjInput ρ v τ`. -/
def projInput? (ρ : RegionVar) : Val → Ty → Option Val
  | v, .pair τ₀ τ₁ =>
    if !(.pair τ₀ τ₁ : Ty).containsRegion ρ then some (.ignored (.pair τ₀ τ₁))
    else match v with
    | .pair v₀ v₁ =>
      match projInput? ρ v₀ τ₀, projInput? ρ v₁ τ₁ with
      | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
      | _, _ => none
    | _ => none
  | v, .ref ρ' τ' =>
    if !(.ref ρ' τ' : Ty).containsRegion ρ then some (.ignored (.ref ρ' τ'))
    else match v with
    | .borrowShr ℓ => if ρ' == ρ && !τ'.hasBorrows then some (.borrowShr ℓ) else none
    | _ => none
  | v, .refMut ρ' τ' =>
    if !(.refMut ρ' τ' : Ty).containsRegion ρ then some (.ignored (.refMut ρ' τ'))
    else match v with
    | .borrowMut ℓ v₀ => if ρ' == ρ && v₀.hasNoBorrows then some (.borrowMut ℓ (.ignored τ')) else none
    | _ => none
  | _, τ =>
    if !τ.containsRegion ρ then some (.ignored τ) else none

theorem projInput_of_projInput? {ρ : RegionVar} {v v' : Val} {τ : Ty}
    (h : projInput? ρ v τ = some v') : ProjInput ρ v τ v' := by
  induction τ generalizing v v' with
  | bool | int | unit | sum _ _ =>
    simp only [projInput?] at h
    split at h <;> try contradiction
    rename_i hnoReg
    simp only [Bool.not_eq_true'] at hnoReg
    injection h with hEq; subst hEq
    exact .ignore hnoReg
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; subst hEq
      exact .ignore hnoReg
    · cases v <;> try contradiction
      rename_i v₀ v₁
      simp only at h
      split at h <;> try contradiction
      rename_i v'₀ v'₁ h₀ h₁
      injection h with hEq; subst hEq
      exact .pair (ih₀ h₀) (ih₁ h₁)
  | ref ρ' τ' _ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; subst hEq
      exact .ignore hnoReg
    · cases v <;> try contradiction
      rename_i ℓ
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hnoBor⟩
      injection h with hEq; subst hEq
      exact .shared hnoBor
  | refMut ρ' τ' _ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; subst hEq
      exact .ignore hnoReg
    · cases v <;> try contradiction
      rename_i ℓ v₀
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hnoBor⟩
      injection h with hEq; subst hEq
      exact .mut hnoBor

/-- Computable `ProjInputs ρ vs τs`. -/
def projInputs? (ρ : RegionVar) : List Val → List Ty → Option (List Val)
  | [], [] => some []
  | v :: vs, τ :: τs =>
    match projInput? ρ v τ, projInputs? ρ vs τs with
    | some v', some vs' => some (v' :: vs')
    | _, _ => none
  | _, _ => none

theorem projInputs_of_projInputs? {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (h : projInputs? ρ vs τs = some vs') : ProjInputs ρ vs τs vs' := by
  induction vs generalizing τs vs' with
  | nil =>
    cases τs <;> simp [projInputs?] at h
    subst h; exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [projInputs?] at h
    | cons τ τs =>
      simp only [projInputs?] at h
      split at h <;> try contradiction
      rename_i v' vs₁ hv hvs
      injection h with hEq; subst hEq
      exact .cons (projInput_of_projInput? hv) (ih hvs)

/-- Total wrapper around `projInputs?` for use in `InstSig`. -/
def projInputsMap (vs : List Val) (τs : List Ty) (ρ : RegionVar) : List Val :=
  (projInputs? ρ vs τs).getD []

/-- Computable `WellTypedArg Ω regions v τ`. -/
def wellTypedArg? (Ω : State) (regions : List RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    wellTypedArg? Ω regions v₀ τ₀ && wellTypedArg? Ω regions v₁ τ₁
  | .borrowMut _ v₀, .refMut ρ τ =>
    decide (ρ ∈ regions) && !τ.hasBorrows && v₀.isPlainVal && decide (v₀.sizeof = τ.sizeof) &&
    decide (v₀.ty = τ)
  | .borrowShr ℓ, .ref ρ τ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan =>
      match Ω.lookup h_loan with
      | some (.loanShr ℓ' v_shr) =>
        ℓ' == ℓ && decide (ρ ∈ regions) && !τ.hasBorrows && v_shr.isPlainVal &&
        decide (v_shr.sizeof = τ.sizeof) && decide (v_shr.ty = τ)
      | _ => Bool.false
    | none => Bool.false
  | v, τ =>
    !τ.hasBorrows && v.isPlainVal && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ)

theorem wellTypedArg_of_wellTypedArg? {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : wellTypedArg? Ω regions v τ = Bool.true) : WellTypedArg Ω regions v τ := by
  induction τ generalizing v with
  | bool | int | unit | sum _ _ =>
    cases v <;> simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h <;>
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [wellTypedArg?, Bool.and_eq_true] at h
      exact .pair (ih₀ h.1) (ih₁ h.2)
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | ref ρ τ₀ _ =>
    cases v with
    | borrowShr ℓ =>
      simp only [wellTypedArg?] at h
      split at h <;> try contradiction
      rename_i h_loan hfind
      split at h <;> try contradiction
      rename_i ℓ' v_shr hlook
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨rfl, hmem⟩, hnoBor⟩, hplain⟩, hsz⟩, hty⟩
      exact .shared hmem hnoBor hlook hplain hsz hty
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | refMut ρ τ₀ _ =>
    cases v with
    | borrowMut ℓ v₀ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .mut h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2

/-- Computable `List.Forall₂ (WellTypedArg Ω regions) vs τs`. -/
def wellTypedArgs? (Ω : State) (regions : List RegionVar) : List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs => wellTypedArg? Ω regions v τ && wellTypedArgs? Ω regions vs τs
  | _, _ => Bool.false

theorem wellTypedArgs_of_wellTypedArgs? {Ω : State} {regions : List RegionVar} {vs : List Val} {τs : List Ty}
    (h : wellTypedArgs? Ω regions vs τs = Bool.true) :
    List.Forall₂ (WellTypedArg Ω regions) vs τs := by
  induction vs generalizing τs with
  | nil =>
    cases τs <;> simp [wellTypedArgs?] at h
    exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [wellTypedArgs?] at h
    | cons τ τs =>
      simp only [wellTypedArgs?, Bool.and_eq_true] at h
      exact .cons (wellTypedArg_of_wellTypedArg? h.1) (ih h.2)

/-- Whether `v` contains any `borrow^s` or `borrow^r`. -/
def Val.hasAnyBorrowShrRes : Val → Bool
  | .borrowShr _ | .borrowRes _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasAnyBorrowShrRes
  | .pair v₀ v₁ => v₀.hasAnyBorrowShrRes || v₁.hasAnyBorrowShrRes
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.false

theorem Val.not_containsBorrowShrRes_of_hasAnyBorrowShrRes_false {v : Val}
    (h : v.hasAnyBorrowShrRes = Bool.false) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | borrowShr _ | borrowRes _ => simp [Val.hasAnyBorrowShrRes] at h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasAnyBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]

/-- Computable check that every `borrow^s ℓ` or `borrow^r ℓ` in `v` has a corresponding `loan^s ℓ` in `Ω`. -/
def Val.allBorrowShrResHaveLoan (Ω : State) : Val → Bool
  | .borrowShr ℓ | .borrowRes ℓ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan =>
      match Ω.lookup h_loan with
      | some (.loanShr ℓ' _) => ℓ' == ℓ
      | _ => Bool.false
    | none => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.allBorrowShrResHaveLoan Ω
  | .pair v₀ v₁ => v₀.allBorrowShrResHaveLoan Ω && v₁.allBorrowShrResHaveLoan Ω
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.true

theorem Val.lookup_loanShr_of_allBorrowShrResHaveLoan {Ω : State} {v : Val}
    (h : v.allBorrowShrResHaveLoan Ω = Bool.true) {ℓ : Loan}
    (hbor : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ h_loan v_shr, Ω.lookup h_loan = some (.loanShr ℓ v_shr) := by
  induction v with
  | borrowShr ℓ₀ | borrowRes ℓ₀ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hbor
    subst hbor
    simp only [Val.allBorrowShrResHaveLoan] at h
    split at h <;> try contradiction
    rename_i h_loan _
    split at h <;> try contradiction
    rename_i ℓ' v_shr hlook
    simp only [beq_iff_eq] at h
    subst h
    exact ⟨h_loan, v_shr, hlook⟩
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at hbor
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h hbor
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.allBorrowShrResHaveLoan, Bool.and_eq_true] at h
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbor
    rcases hbor with hb₀ | hb₁
    · exact ih₀ h.1 hb₀
    · exact ih₁ h.2 hb₁

/-- Region abstraction loan map produced by `projOutputVal?`. -/
def projOutputAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val
  | .ref ρ τ₀, ρ' => if ρ' == ρ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []
  | .refMut ρ τ₀, ρ' => if ρ' == ρ then [.loanMut ℓ₀ τ₀] else []
  | .pair (.refMut ρ₀ τ₀) (.refMut ρ₁ τ₁), ρ' =>
    (if ρ' == ρ₀ then [.loanMut ℓ₀ τ₀] else []) ++
    (if ρ' == ρ₁ then [.loanMut (ℓ₀ + 1) τ₁] else [])
  | _, _ => []

/-- Computable `ProjOutput` value generator. -/
def projOutputVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Option Val
  | .ref _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowShr ℓ₀)
    else none
  | .refMut _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowMut ℓ₀ (.sym σ₀ τ₀))
    else none
  | .pair (.refMut _ τ₀) (.refMut _ τ₁) =>
    if !τ₀.hasBorrows && !τ₁.hasBorrows &&
       !Ω.hasSym σ₀ && !Ω.hasSym (σ₀ + 1) &&
       !Ω.hasLoan ℓ₀ && !Ω.hasLoan (ℓ₀ + 1) then
      some (.pair (.borrowMut ℓ₀ (.sym σ₀ τ₀)) (.borrowMut (ℓ₀ + 1) (.sym (σ₀ + 1) τ₁)))
    else none
  | τ =>
    if !τ.hasBorrows && !Ω.hasSym σ₀ then
      some (.sym σ₀ τ)
    else none

theorem projOutput_of_projOutputVal? {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutput Ω τ v_out (projOutputAbs σ₀ ℓ₀ τ) := by
  cases τ with
  | bool | int | unit | sum _ _ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    exact .symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2)
  | ref ρ τ₀ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    exact .shared hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2)
  | refMut ρ τ₀ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    exact .mut hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2)
  | pair τ₀ τ₁ =>
    cases τ₀ with
    | refMut ρ₀ τ₀' =>
      cases τ₁ with
      | refMut ρ₁ τ₁' =>
        simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
        split at h <;> try contradiction
        rename_i hcond
        rcases hcond with ⟨⟨⟨⟨⟨hno₀, hno₁⟩, hsym₀⟩, hsym₁⟩, hloan₀⟩, hloan₁⟩
        injection h with hEq; subst hEq
        refine .pair
          (.mut hno₀ (State.freshSym_of_hasSym_false hsym₀) (State.freshLoan_of_hasLoan_false hloan₀))
          (.mut hno₁ (State.freshSym_of_hasSym_false hsym₁) (State.freshLoan_of_hasLoan_false hloan₁))
          ⟨?_, ?_⟩
        · intro σ hσ
          have hEqσ : σ = σ₀ := by
            rcases hσ with h₁ | ⟨ρ, w, hw, h₂⟩
            · simp only [Val.containsSym, beq_iff_eq] at h₁
              exact h₁
            · by_cases hρ : ρ == ρ₀
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
                subst hw; simp [Val.containsSym] at h₂
              · simp [hρ] at hw
          rw [hEqσ]
          refine ⟨by simp [Val.containsSym, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self σ₀))], ?_⟩
          rintro ⟨ρ, w, hw, h₂⟩
          by_cases hρ : ρ == ρ₁
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw; simp [Val.containsSym] at h₂
          · simp [hρ] at hw
        · intro ℓ hℓ
          have hEqℓ : ℓ = ℓ₀ := by
            rcases hℓ with h₁ | ⟨ρ, w, hw, h₂⟩
            · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₁
              exact h₁
            · by_cases hρ : ρ == ρ₀
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
                subst hw; simp [Val.containsLoan] at h₂; exact h₂
              · simp [hρ] at hw
          rw [hEqℓ]
          refine ⟨by simp [Val.containsLoan, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self ℓ₀))], ?_⟩
          rintro ⟨ρ, w, hw, h₂⟩
          by_cases hρ : ρ == ρ₁
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw
            simp only [Val.containsLoan, beq_iff_eq] at h₂
            exact Nat.ne_of_lt (Nat.lt_succ_self ℓ₀) h₂
          · simp [hρ] at hw
      | _ =>
        simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
        split at h <;> try contradiction
        rename_i hcond
        injection h with hEq; subst hEq
        exact .symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2)
    | _ =>
      simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
      split at h <;> try contradiction
      rename_i hcond
      injection h with hEq; subst hEq
      exact .symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2)

/-- Enumerate all loan IDs (`loan^m`, `loan^s`, `borrow^m`, `borrow^s`, `borrow^r`) in `v`. -/
def Val.allLoans : Val → List Loan
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ => [ℓ]
  | .borrowMut ℓ v | .loanShr ℓ v => ℓ :: v.allLoans
  | .left v _ | .right v _ => v.allLoans
  | .pair v₀ v₁ => v₀.allLoans ++ v₁.allLoans
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => []

theorem Val.mem_allLoans_iff {v : Val} {ℓ : Loan} :
    ℓ ∈ v.allLoans ↔ v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.allLoans, Val.containsLoan, List.mem_singleton, beq_iff_eq]
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.allLoans, Val.containsLoan, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | left v _ ih | right v _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.allLoans, Val.containsLoan, List.mem_append, Bool.or_eq_true, ih₀, ih₁]
  | lit _ | bot _ | sym _ _ | ignored _ =>
    simp [Val.allLoans, Val.containsLoan]

/-- Computable check that no loan ID in `v₁` appears in `v₂`. -/
def Val.disjointLoans (v₁ v₂ : Val) : Bool :=
  v₁.allLoans.all (fun ℓ => !v₂.containsLoan ℓ)

theorem Val.containsLoan_false_of_disjointLoans {v₁ v₂ : Val}
    (h : v₁.disjointLoans v₂ = Bool.true) {ℓ : Loan}
    (h₁ : v₁.containsLoan ℓ = Bool.true) :
    v₂.containsLoan ℓ = Bool.false := by
  simp only [Val.disjointLoans, List.all_eq_true, Bool.not_eq_true'] at h
  exact h ℓ (Val.mem_allLoans_iff.mpr h₁)

/-- Computable modular call step `SymEvalStmt.callSymbolic`. -/
def stepCall? (prog : Prog) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand) : Option State :=
  match prog.findFun? fnName with
  | some fd =>
    match evalArgs? Ω₀ args with
    | some (argVals, Ω_n) =>
      let paramTys := fd.params.map Prod.snd
      let absIds := List.range' Ω_n.nextAbsId fd.regions.length
      let σ₀ := Ω_n.nextSym
      let ℓ₀ := argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan
      match projOutputVal? Ω_n σ₀ ℓ₀ fd.retTy with
      | some v_out =>
        if absIds.all (fun id => !Ω_n.hasAbsId id) &&
           wellTypedArgs? Ω_n fd.regions argVals paramTys &&
           fd.regions.all (fun ρ => (projInputs? ρ argVals paramTys).isSome) &&
           argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
           argVals.all (fun v => v_out.disjointLoans v) then
          let A_in := projInputsMap argVals paramTys
          let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
          let As := (absIds.zip fd.regions).map (fun (id, ρ) =>
            { absId := id
              regions := [ρ]
              vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
          let Ω_abs := Ω_n.pushAbsList As
          match resolvePlace? Ω_abs .mut dest with
          | some h =>
            match Ω_abs.lookup h, Ω_abs.update h v_out with
            | some v_p, some Ω' =>
              let u := Ω'.nextUnnamed
              if v_p.canOverwriteInAssign && (Ω' (.unnamed u)).isNone &&
                 decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) then
                some (Ω'.set (.unnamed u) v_p)
              else none
            | _, _ => none
          | none => none
        else none
      | none => none
    | none => none
  | none => none

theorem symEvalStmt_call_of_stepCall? {prog : Prog} {Ω₀ Ω_post : State}
    {dest : Place} {fnName : FunName} {args : List Operand}
    (h : stepCall? prog Ω₀ dest fnName args = some Ω_post := by decide) :
    SymEvalStmt prog Ω₀ (.call dest fnName args) [(.unit, Ω_post)] := by
  simp only [stepCall?] at h
  split at h <;> try contradiction
  rename_i fd hfd
  split at h <;> try contradiction
  rename_i argVals Ω_n hargs
  split at h <;> try contradiction
  rename_i v_out hout
  split at h <;> try contradiction
  rename_i hcond₁
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond₁
  rcases hcond₁ with ⟨⟨⟨⟨hfreshAbs, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω' hlook hupd
  split at h <;> try contradiction
  rename_i hcond₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
  rcases hcond₂ with ⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  let paramTys := fd.params.map Prod.snd
  let absIds := List.range' Ω_n.nextAbsId fd.regions.length
  let σ₀ := Ω_n.nextSym
  let ℓ₀ := argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan
  let A_in := projInputsMap argVals paramTys
  let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
  let As : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
    { absId := id
      regions := [ρ]
      vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
  have hinst : InstSig Ω_n fd.regions paramTys argVals fd.retTy As v_out := by
    refine .mk (List.length_range') (List.nodup_range')
      (fun id hid => State.freshAbsId_of_hasAbsId_false (hfreshAbs id hid))
      (wellTypedArgs_of_wellTypedArgs? htyped)
      (fun ρ hρ => ?_)
      (projOutput_of_projOutputVal? hout)
      (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
      (fun v hv _ hout_l => Val.containsLoan_false_of_disjointLoans (hdisjOut v hv) hout_l)
    · obtain ⟨vs', hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      change ProjInputs ρ argVals (fd.params.map Prod.snd) ((projInputs? ρ argVals (fd.params.map Prod.snd)).getD [])
      rw [hvs']
      exact projInputs_of_projInputs? hvs'
  exact .callSymbolic hfd (evalArgs_of_evalArgs? hargs) hinst rfl
    (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfreshAnon) hsz_p hsz_v

theorem symEvalStmtHLLC_call_of_stepCall? {prog : Prog} {prog_hllc : HLLC.Prog} {Ω₀ Ω_post : State}
    {dest : Place} {fnName : FunName} {args : List Operand} {k : HLLC.Expr} {backVars : List Var}
    (h : stepCall? prog Ω₀ dest fnName args = some Ω_post := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω_post)] [k]
      (buildCallExpr dest.rootVar fnName args backVars k) := by
  simp only [stepCall?] at h
  split at h <;> try contradiction
  rename_i fd hfd
  split at h <;> try contradiction
  rename_i argVals Ω_n hargs
  split at h <;> try contradiction
  rename_i v_out hout
  split at h <;> try contradiction
  rename_i hcond₁
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond₁
  rcases hcond₁ with ⟨⟨⟨⟨hfreshAbs, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω' hlook hupd
  split at h <;> try contradiction
  rename_i hcond₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
  rcases hcond₂ with ⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  let paramTys := fd.params.map Prod.snd
  let absIds := List.range' Ω_n.nextAbsId fd.regions.length
  let σ₀ := Ω_n.nextSym
  let ℓ₀ := argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan
  let A_in := projInputsMap argVals paramTys
  let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
  let As : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
    { absId := id
      regions := [ρ]
      vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
  have hinst : InstSig Ω_n fd.regions paramTys argVals fd.retTy As v_out := by
    refine .mk (List.length_range') (List.nodup_range')
      (fun id hid => State.freshAbsId_of_hasAbsId_false (hfreshAbs id hid))
      (wellTypedArgs_of_wellTypedArgs? htyped)
      (fun ρ hρ => ?_)
      (projOutput_of_projOutputVal? hout)
      (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
      (fun v hv _ hout_l => Val.containsLoan_false_of_disjointLoans (hdisjOut v hv) hout_l)
    · obtain ⟨vs', hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      change ProjInputs ρ argVals (fd.params.map Prod.snd) ((projInputs? ρ argVals (fd.params.map Prod.snd)).getD [])
      rw [hvs']
      exact projInputs_of_projInputs? hvs'
  exact .callSymbolic (backVars := backVars) hfd (evalArgs_of_evalArgs? hargs) hinst rfl
    (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfreshAnon) hsz_p hsz_v

/-! ## Automatic Reorganization Heuristic and Multi-Statement Evaluator (`evalStmtAuto?`) -/

/-- Find the first loan (`loan^m` or `loan^s`) occurring in a value `v`. -/
def Val.firstLoan? : Val → Option Loan
  | .loanMut ℓ _ | .loanShr ℓ _ => some ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.firstLoan?
  | .pair v₀ v₁ => v₀.firstLoan?.orElse (fun _ => v₁.firstLoan?)
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => none

/-- If `h` is nested inside a mutable borrow (`h.insideBorrowedValue == true`),
    return the loan ID of the outermost enclosing `borrow^m` along `h`. -/
def enclosingMutBorrowLoan? (Ω : State) : Hole → Option Loan
  | .id _ | .abs _ _ => none
  | .step h' s =>
    match enclosingMutBorrowLoan? Ω h' with
    | some ℓ => some ℓ
    | none =>
      if s == .borrowMut then
        match Ω.lookup h' with
        | some (.borrowMut ℓ _) => some ℓ
        | _ => none
      else none

/-- Find any non-abstraction `borrow^m ℓ` hole in `Ω` (even if nested inside another `borrow^m`). -/
def State.findAnyMutBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowMut ℓ' _) => ℓ' == ℓ && !h.insideAbs
    | _ => Bool.false

/-- Find any non-abstraction `borrow^s ℓ` hole in `Ω` (even if nested inside a `borrow^m`). -/
def State.findAnyShrBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowShr ℓ') => ℓ' == ℓ && !h.insideAbs
    | _ => Bool.false

/-- Heuristic to find the next `ReorgStep` needed to end loan `ℓ` in `Ω`. -/
def stepToEndLoan? (fixedAbs : List AbsId) (Ω : State) : Nat → Loan → Option ReorgStep
  | 0, _ => none
  | fuel + 1, ℓ =>
    match Ω.findMutLoanHole? ℓ with
    | some _ =>
      match Ω.findAnyMutBorrowHole? ℓ with
      | some h_bor =>
        match enclosingMutBorrowLoan? Ω h_bor with
        | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel ℓ_outer
        | none =>
          match Ω.lookup h_bor with
          | some (.borrowMut _ v) =>
            if v.canEndMutBor then some (.endMut ℓ)
            else
              match v.firstLoan? with
              | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
              | none => none
          | _ => none
      | none =>
        match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && A.vals.any (fun w => match w with | .borrowMut ℓ' _ => ℓ' == ℓ | _ => Bool.false)) with
        | some A =>
          match A.vals.findSome? Val.firstLoan? with
          | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
          | none => some (.endAbs A.absId)
        | none => none
    | none =>
      match Ω.findSharedLoanHole? ℓ with
      | some _ =>
        match Ω.findAnyShrBorrowHole? ℓ with
        | some h_bor =>
          match enclosingMutBorrowLoan? Ω h_bor with
          | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel ℓ_outer
          | none => some (.endShrBor ℓ)
        | none =>
          match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && A.containsBorrowShrRes ℓ) with
          | some A =>
            match A.vals.findSome? Val.firstLoan? with
            | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
            | none => some (.endAbs A.absId)
          | none =>
            if !Ω.hasBorrowShrRes ℓ then some (.endShrLoan ℓ) else none
      | none => none

/-- Trace a place `p` under capability `k` to find either its target hole or a blocking loan `ℓ`. -/
def tracePlaceBlocking? (Ω : State) (k : Cap) : Place → Option (Hole ⊕ Loan)
  | .var x _ =>
    if (Ω (.var x)).isSome then some (.inl (.id (.var x))) else none
  | .proj q f =>
    match tracePlaceBlocking? Ω k q with
    | some (.inr ℓ) => some (.inr ℓ)
    | some (.inl h₀) =>
      match Ω.lookup h₀ with
      | some (.loanMut ℓ _) => some (.inr ℓ)
      | some (.loanShr ℓ _) =>
        if k != .imm then some (.inr ℓ)
        else
          let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
          match f, Ω.lookup h with
          | .fst, some (.pair _ _) => some (.inl (.step h .fst))
          | .snd, some (.pair _ _) => some (.inl (.step h .snd))
          | .left, some (.left _ _) => some (.inl (.step h .left))
          | .right, some (.right _ _) => some (.inl (.step h .right))
          | _, some (.loanMut ℓ' _) => some (.inr ℓ')
          | _, _ => none
      | some (.pair _ _) =>
        match f with
        | .fst => some (.inl (.step h₀ .fst))
        | .snd => some (.inl (.step h₀ .snd))
        | _ => none
      | some (.left _ _) => if f == .left then some (.inl (.step h₀ .left)) else none
      | some (.right _ _) => if f == .right then some (.inl (.step h₀ .right)) else none
      | _ => none
    | none => none
  | .deref q =>
    match tracePlaceBlocking? Ω k q with
    | some (.inr ℓ) => some (.inr ℓ)
    | some (.inl h₀) =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
      match Ω.lookup h with
      | some (.loanMut ℓ _) => some (.inr ℓ)
      | some (.loanShr ℓ _) => some (.inr ℓ)
      | some (.borrowMut _ _) => some (.inl (.step h .borrowMut))
      | some (.borrowShr ℓ) =>
        match Ω.findSharedLoanHole? ℓ with
        | some h_loan => some (.inl h_loan)
        | none => none
      | _ => none
    | _ => none

/-- Find a loan blocking access `(k, p)` in `Ω`. -/
def findBlockingLoanForPlace? (Ω : State) (k : Cap) (p : Place) : Option Loan :=
  match tracePlaceBlocking? Ω k p with
  | some (.inr ℓ) => some ℓ
  | some (.inl h) =>
    match Ω.lookup h with
    | some v => v.firstLoan?
    | none => none
  | none => none

/-- Find a loan blocking operand evaluation in `Ω`. -/
def findBlockingLoanForOp? (Ω : State) : Operand → Option Loan
  | .move p => findBlockingLoanForPlace? Ω .mov p
  | .copy p => findBlockingLoanForPlace? Ω .imm p
  | .lit _ => none
  | .left op _ | .right op _ => findBlockingLoanForOp? Ω op
  | .pair op₀ op₁ => (findBlockingLoanForOp? Ω op₀).orElse (fun _ => findBlockingLoanForOp? Ω op₁)

/-- Find a loan blocking rvalue evaluation in `Ω`. -/
def findBlockingLoanForRval? (Ω : State) : Rval → Option Loan
  | .op o | .unop _ o => findBlockingLoanForOp? Ω o
  | .binop _ o₀ o₁ => (findBlockingLoanForOp? Ω o₀).orElse (fun _ => findBlockingLoanForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findBlockingLoanForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findBlockingLoanForPlace? Ω .imm p

/-- Find a symbolic pair hole blocking field projection along `p` in `Ω`. -/
def findExpandPairHoleForPlace? (Ω : State) (k : Cap) : Place → Option Hole
  | .var _ _ => none
  | .proj q f =>
    match findExpandPairHoleForPlace? Ω k q with
    | some h => some h
    | none =>
      if f == .fst || f == .snd then
        match resolvePlace? Ω k q with
        | some h₀ =>
          let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
          match Ω.lookup h with
          | some (.sym _ (.pair _ _)) => some h
          | _ => none
        | none => none
      else none
  | .deref q => findExpandPairHoleForPlace? Ω k q

/-- Find a symbolic pair hole blocking operand evaluation in `Ω`. -/
def findExpandPairHoleForOp? (Ω : State) : Operand → Option Hole
  | .move p => findExpandPairHoleForPlace? Ω .mov p
  | .copy p => findExpandPairHoleForPlace? Ω .imm p
  | .lit _ => none
  | .left op _ | .right op _ => findExpandPairHoleForOp? Ω op
  | .pair op₀ op₁ => (findExpandPairHoleForOp? Ω op₀).orElse (fun _ => findExpandPairHoleForOp? Ω op₁)

/-- Find a symbolic pair hole blocking rvalue evaluation in `Ω`. -/
def findExpandPairHoleForRval? (Ω : State) : Rval → Option Hole
  | .op o | .unop _ o => findExpandPairHoleForOp? Ω o
  | .binop _ o₀ o₁ => (findExpandPairHoleForOp? Ω o₀).orElse (fun _ => findExpandPairHoleForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findExpandPairHoleForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findExpandPairHoleForPlace? Ω .imm p

/-- Heuristic selecting the next `ReorgStep` when statement `s` is blocked by a loan or symbolic pair in `Ω`. -/
def pickReorgForStmt? (fixedAbs : List AbsId) (Ω : State) : Stmt → Option ReorgStep
  | .assign p rv =>
    match (findBlockingLoanForRval? Ω rv).orElse (fun _ => findBlockingLoanForPlace? Ω .mut p) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      ((findExpandPairHoleForRval? Ω rv).orElse (fun _ => findExpandPairHoleForPlace? Ω .mut p)).map .expandPair
  | .output p | .matchSum p _ _ =>
    match findBlockingLoanForPlace? Ω .imm p with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none => (findExpandPairHoleForPlace? Ω .imm p).map .expandPair
  | .ite cond _ _ =>
    match findBlockingLoanForOp? Ω cond with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none => (findExpandPairHoleForOp? Ω cond).map .expandPair
  | .call dest _ args =>
    match (args.findSome? (findBlockingLoanForOp? Ω)).orElse (fun _ => findBlockingLoanForPlace? Ω .mut dest) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      ((args.findSome? (findExpandPairHoleForOp? Ω)).orElse (fun _ => findExpandPairHoleForPlace? Ω .mut dest)).map .expandPair
  | .ret =>
    match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.firstLoan?) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match Ω.abs.find? (fun A => !fixedAbs.contains A.absId) with
      | some A =>
        match A.vals.findSome? Val.firstLoan? with
        | some ℓ' => stepToEndLoan? fixedAbs Ω 10 ℓ'
        | none => some (.endAbs A.absId)
      | none => none
  | _ => none

/-- Continuation evaluator for `SymEvalCont`. -/
def evalContAuto? (eval : State → Stmt → Option (List (Outcome × State))) :
    List (Outcome × State) → Stmt → Option (List (Outcome × State))
  | [], _ => some []
  | (r, Ω) :: rest, s₁ =>
    if r == .unit then
      match eval Ω s₁, evalContAuto? eval rest s₁ with
      | some S₁, some S_rest => some (S₁ ++ S_rest)
      | _, _ => none
    else
      match evalContAuto? eval rest s₁ with
      | some S_rest => some ((r, Ω) :: S_rest)
      | none => none

theorem symEvalCont_of_evalContAuto? {prog : Prog} {eval : State → Stmt → Option (List (Outcome × State))}
    (heval : ∀ Ω s S, eval Ω s = some S → SymEvalStmt prog Ω s S)
    {S₀ S : List (Outcome × State)} {s₁ : Stmt}
    (h : evalContAuto? eval S₀ s₁ = some S) :
    SymEvalCont prog S₀ s₁ S := by
  induction S₀ generalizing S with
  | nil =>
    simp only [evalContAuto?, Option.some.injEq] at h
    subst h; exact .nil s₁
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAuto?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr
      subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ S_rest h₁ hrest
      injection h with hEq; subst hEq
      exact .consUnit (heval Ω s₁ S₁ h₁) (ih hrest)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      split at h <;> try contradiction
      rename_i S_rest hrest
      injection h with hEq; subst hEq
      exact .consNonUnit hr_ne (ih hrest)

/-- Continuation evaluator for `loop s` over exit outcome branches (`r ≠ .cont 0`). -/
def evalLoopContAuto? : List (Outcome × State) → Option (List (Outcome × State))
  | [] => some []
  | (.brk 0, Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.unit, Ω) :: S_rest)
    | none => none
  | (.brk (i + 1), Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.brk i, Ω) :: S_rest)
    | none => none
  | (.cont (i + 1), Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.cont i, Ω) :: S_rest)
    | none => none
  | (.panic, Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.panic, Ω) :: S_rest)
    | none => none
  | (.ret, Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.ret, Ω) :: S_rest)
    | none => none
  | _ :: _ => none

theorem symEvalLoopCont_of_evalLoopContAuto? {prog : Prog} {S_exit S : List (Outcome × State)} {s : Stmt}
    (h : evalLoopContAuto? S_exit = some S) :
    SymEvalLoopCont prog S_exit s S := by
  induction S_exit generalizing S with
  | nil =>
    simp only [evalLoopContAuto?, Option.some.injEq] at h
    subst h; exact .nil s
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases r with
    | brk i =>
      cases i with
      | zero =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consBreakInner (ih hrest)
      | succ i =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consBreakOuter (ih hrest)
    | cont i =>
      cases i with
      | zero =>
        simp [evalLoopContAuto?] at h
      | succ i =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consContinueOuter (ih hrest)
    | panic =>
      simp only [evalLoopContAuto?] at h
      split at h <;> try contradiction
      rename_i S_rest hrest
      injection h with hEq; subst hEq
      exact .consPanic (ih hrest)
    | ret =>
      simp only [evalLoopContAuto?] at h
      split at h <;> try contradiction
      rename_i S_rest hrest
      injection h with hEq; subst hEq
      exact .consReturn (ih hrest)
    | unit =>
      simp [evalLoopContAuto?] at h

/-- Continuation evaluator for `SymEvalContHLLC`. -/
def evalContAutoHLLC? (eval : State → Stmt → List HLLC.Expr → Option (List (Outcome × State) × HLLC.Expr))
    (evalAuto : State → Stmt → Option (List (Outcome × State))) :
    List (Outcome × State) → Stmt → List HLLC.Expr → Option (List (Outcome × State) × List HLLC.Expr)
  | [], _, [] => some ([], [])
  | (r, Ω) :: rest, s₁, K =>
    if r == .unit then
      match evalAuto Ω s₁ with
      | some S₁ =>
        let K₁ := K.take S₁.length
        let K_rest := K.drop S₁.length
        match eval Ω s₁ K₁, evalContAutoHLLC? eval evalAuto rest s₁ K_rest with
        | some (S₁', k_unit), some (S_rest, K₀_rest) =>
          some (S₁' ++ S_rest, k_unit :: K₀_rest)
        | _, _ => none
      | none => none
    else
      match K with
      | k :: ks =>
        match evalContAutoHLLC? eval evalAuto rest s₁ ks with
        | some (S_rest, K₀_rest) =>
          some ((r, Ω) :: S_rest, k :: K₀_rest)
        | none => none
      | [] => none
  | _, _, _ => none

/-- Continuation evaluator for `SymEvalLoopContHLLC` over exit outcome branches (`r ≠ .cont 0`). -/
def evalLoopContAutoHLLC? :
    List (Outcome × State) → List HLLC.Expr → Option (List (Outcome × State) × List HLLC.Expr)
  | [], [] => some ([], [])
  | (.brk 0, Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.unit, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.brk (i + 1), Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.brk i, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.cont (i + 1), Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.cont i, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.panic, Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.panic, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.ret, Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.ret, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | _, _ => none

theorem symEvalLoopContHLLC_of_evalLoopContAutoHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (h : evalLoopContAutoHLLC? S_exit K = some (S, K_exit)) :
    SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit := by
  induction S_exit generalizing S K K_exit with
  | nil =>
    cases K with
    | nil =>
      simp only [evalLoopContAutoHLLC?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .nil s
    | cons _ _ => simp [evalLoopContAutoHLLC?] at h
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases K with
    | nil => simp [evalLoopContAutoHLLC?] at h
    | cons k ks =>
      cases r with
      | brk i =>
        cases i with
        | zero =>
          simp only [evalLoopContAutoHLLC?] at h
          split at h <;> try contradiction
          rename_i res hrest
          injection h with hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact .consBreakInner (ih hrest)
        | succ i =>
          simp only [evalLoopContAutoHLLC?] at h
          split at h <;> try contradiction
          rename_i res hrest
          injection h with hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact .consBreakOuter (ih hrest)
      | cont i =>
        cases i with
        | zero => simp [evalLoopContAutoHLLC?] at h
        | succ i =>
          simp only [evalLoopContAutoHLLC?] at h
          split at h <;> try contradiction
          rename_i res hrest
          injection h with hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact .consContinueOuter (ih hrest)
      | panic =>
        simp only [evalLoopContAutoHLLC?] at h
        split at h <;> try contradiction
        rename_i res hrest
        injection h with hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact .consPanic (ih hrest)
      | ret =>
        simp only [evalLoopContAutoHLLC?] at h
        split at h <;> try contradiction
        rename_i res hrest
        injection h with hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact .consReturn (ih hrest)
      | unit => simp [evalLoopContAutoHLLC?] at h

theorem symEvalContHLLC_of_evalContAutoHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {eval : State → Stmt → List HLLC.Expr → Option (List (Outcome × State) × HLLC.Expr)}
    {evalAuto : State → Stmt → Option (List (Outcome × State))}
    (heval : ∀ Ω s K S e, eval Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (h : evalContAutoHLLC? eval evalAuto S₀ s₁ K = some (S, K₀)) :
    SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀ := by
  induction S₀ generalizing S K K₀ with
  | nil =>
    cases K with
    | nil =>
      simp only [evalContAutoHLLC?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .nil s₁
    | cons _ _ => simp [evalContAutoHLLC?] at h
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAutoHLLC?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr
      subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ _
      split at h <;> try contradiction
      rename_i S₁' k_unit S_rest K₀_rest h₁ hrest
      injection h with hEq
      rcases hEq with ⟨rfl, rfl⟩
      have hK : K = (K.take S₁.length) ++ (K.drop S₁.length) := (List.take_append_drop S₁.length K).symm
      rw [hK]
      exact .consUnit (heval Ω s₁ (K.take S₁.length) S₁' k_unit h₁) (ih hrest)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      cases K with
      | nil => simp at h
      | cons k ks =>
        simp only at h
        split at h <;> try contradiction
        rename_i S_rest K₀_rest hrest
        injection h with hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact .consNonUnit hr_ne (ih hrest)

/-- Select loop invariant abstraction and steps for a mutable borrow variable `p`. -/
def pickLoopInvariant (fixedAbs : List AbsId) (Ω : State) (p : Var) (ℓ_cur : Loan) (v₀ : Val) :
    AbsId × Loan × List StateRelStep :=
  let τ := v₀.ty
  match Ω.abs.find? (fun A => !fixedAbs.contains A.absId) with
  | some A =>
    if v₀ == .sym 0 τ then
      (A.absId, ℓ_cur, [])
    else
      let ℓ := Ω.nextLoan
      let a := Ω.nextAbsId
      (a, ℓ, [.eraseAllAnons,
              .reborrowMutBorAbs (.id (.var p)) ℓ a,
              .toSym (.step (.id (.var p)) .borrowMut) 0 τ])
  | none =>
    let ℓ := Ω.nextLoan
    let a := Ω.nextAbsId
    (a, ℓ, [.eraseAllAnons,
            .reborrowMutBorAbs (.id (.var p)) ℓ a,
            .toSym (.step (.id (.var p)) .borrowMut) 0 τ])

/-- Multi-path symbolic statement evaluator with automatic loan/abstraction reorganization. -/
def evalStmtAuto? (fixedAbs : List AbsId) : Nat → Prog → State → Stmt → Option (List (Outcome × State))
  | 0, _, _, _ => none
  | fuel + 1, prog, Ω, s =>
    match s with
    | .skip => some [(.unit, Ω)]
    | .panic => some [(.panic, Ω)]
    | .brk i => some [(.brk i, Ω)]
    | .cont i => some [(.cont i, Ω)]
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret with
      | some step =>
        match runReorgStep? Ω step with
        | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ .ret
        | none => some [(.ret, Ω)]
      | none => some [(.ret, Ω)]
    | .seq s₀ s₁ =>
      match evalStmtAuto? fixedAbs fuel prog Ω s₀ with
      | some S₀ => evalContAuto? (evalStmtAuto? fixedAbs fuel prog) S₀ s₁
      | none => none
    | .assign p rv =>
      match stepAssign? Ω p rv with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.assign p rv) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.assign p rv)
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.output p) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.output p)
          | none => none
        | none => none
    | .call dest fnName args =>
      match stepCall? prog Ω dest fnName args with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.call dest fnName args)
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      match evalOp? Ω Ω.nextSym cond with
      | some (v, Ω') =>
        match v with
        | .lit (.bool Bool.true) => evalStmtAuto? fixedAbs fuel prog Ω' s₀
        | .lit (.bool Bool.false) => evalStmtAuto? fixedAbs fuel prog Ω' s₁
        | _ =>
          match v.stripLoans with
          | .sym σ .bool =>
            match evalStmtAuto? fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀,
                  evalStmtAuto? fixedAbs fuel prog (Ω'.substSymFast σ .false) s₁ with
            | some S₀, some S₁ => some (S₀ ++ S₁)
            | _, _ => none
          | _ => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.ite cond s₀ s₁)
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtAuto? fixedAbs fuel prog Ω s₀
        | .right _ _ => evalStmtAuto? fixedAbs fuel prog Ω s₁
        | .sym σ (.sum τ₀ τ₁) =>
          let σ₀ := Ω.nextSym
          let σ₁ := Ω.nextSym + 1
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtAuto? fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀,
                  evalStmtAuto? fixedAbs fuel prog (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ with
            | some S₀, some S₁ => some (S₀ ++ S₁)
            | _, _ => none
          else none
        | _ =>
          match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
          | some step =>
            match runReorgStep? Ω step with
            | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁)
            | none => none
          | none => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁)
          | none => none
        | none => none
    | .loop body =>
      match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, v) =>
        match id, v with
        | .var p, .borrowMut ℓ_cur v₀ => some (p, ℓ_cur, v₀)
        | _, _ => none) with
      | some (p, ℓ_cur, v₀) =>
        let τ := v₀.ty
        let invInfo := pickLoopInvariant fixedAbs Ω p ℓ_cur v₀
        let abs_inv := invInfo.1
        let ℓ_inv := invInfo.2.1
        let steps_init := invInfo.2.2
        match runStateRelSteps? Ω steps_init with
        | some Ω_inv =>
          match evalStmtAuto? fixedAbs fuel prog Ω_inv body with
          | some S_body =>
            let abs_tmp := Ω_inv.nextAbsId
            let cont_branches := S_body.filter (fun (r, _) => r == Outcome.cont 0)
            let exit_branches := S_body.filter (fun (r, _) => r != Outcome.cont 0)
            let checkContBranch : Outcome × State → Bool := fun (_, Ω_body) =>
              let u_mut := ((Iris.Std.FiniteMap.toList (M := StateF) Ω_body.env).findSome? (fun (id, v) =>
                match id, v with
                | Ident.unnamed u, .borrowMut _ (.loanMut _ _) => some u
                | _, _ => none)).getD 0
              let ℓ_step := match Ω_body (.var p) with
                | some (.borrowMut ℓ' _) => ℓ'
                | _ => ℓ_inv + 1
              let clearSteps : List StateRelStep :=
                (Iris.Std.FiniteMap.toList (M := StateF) Ω_inv.env).filterMap (fun (id, v) =>
                  match id, v with
                  | .var x, .bot τ_x =>
                    if x != p && Ω_body (.var x) != some (.bot τ_x) then
                      some (StateRelStep.clearVar x τ_x)
                    else none
                  | _, _ => none)
              let steps_inv : List StateRelStep :=
                [.anonMutBorMutLoanToAbs u_mut abs_tmp] ++
                clearSteps ++
                [.eraseAllAnons,
                 .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_inv τ,
                 .reborrowMutBorAbs (.id (.var p)) ℓ_inv abs_tmp,
                 .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_step τ,
                 .toSym (.step (.id (.var p)) .borrowMut) 0 τ]
              checkStateRelToTarget Ω_body steps_inv Ω_inv
            if cont_branches.all checkContBranch then
              evalLoopContAuto? exit_branches
            else none
          | none => none
        | none => none
      | none => none

theorem symEvalStmt_of_evalStmtAuto? {fixedAbs : List AbsId} {fuel : Nat} {prog : Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)}
    (h : evalStmtAuto? fixedAbs fuel prog Ω s = some S := by decide) :
    SymEvalStmt prog Ω s S := by
  induction fuel generalizing Ω s S with
  | zero => simp [evalStmtAuto?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .skip Ω
    | panic =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .panic Ω
    | brk i =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .brk Ω i
    | cont i =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .cont Ω i
    | ret =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ hstep
          exact .reorg (reorg_of_runReorgStep? hstep) (ih h)
        · injection h with hEq; subst hEq; exact .ret Ω
      · injection h with hEq; subst hEq; exact .ret Ω
    | seq s₀ s₁ =>
      simp only [evalStmtAuto?] at h
      split at h <;> try contradiction
      rename_i S₀ hs₀
      exact .seq (ih hs₀) (symEvalCont_of_evalContAuto? (fun _ _ _ h' => ih h') h)
    | assign p rv =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_assign_of_stepAssign? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | output p =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_output_of_stepOutput? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | call dest fnName args =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_call_of_stepCall? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | ite cond s₀ s₁ =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i v Ω' hcond
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h)
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h)
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ S₁ hs₀ hs₁
          injection h with hEq; subst hEq
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact .ifSymbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁'
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | matchSum p s₀ s₁ =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i v hrd
        split at h <;> try contradiction
        · rename_i v' τ₁ hstrip
          exact .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih h)
        · rename_i v' τ₀ hstrip
          exact .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih h)
        · rename_i σ τ₀ τ₁ hstrip
          split at h <;> try contradiction
          rename_i hfresh
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
          split at h <;> try contradiction
          rename_i S₀ S₁ hs₀ hs₁
          injection h with hEq; subst hEq
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact .matchSymbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1)
            (State.freshSym_of_hasSym_false hfresh.2)
            hs₀' hs₁'
        · split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i Ω₁ hreorg
          exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | loop body =>
      simp only [evalStmtAuto?] at h
      split at h <;> try contradiction
      rename_i p ℓ_cur v₀ _
      split at h <;> try contradiction
      rename_i Ω_inv hinit
      split at h <;> try contradiction
      rename_i S_body hbody
      split at h <;> try contradiction
      rename_i hcont_ok
      refine .loopFixpoint (S_exit := S_body.filter (fun (r, _) => r != Outcome.cont 0))
        (stateRel_of_runStateRelSteps? hinit)
        (ih hbody)
        (by
          intro r Ω' hmem
          by_cases hr : (r == Outcome.cont 0)
          · have hr_eq : r = Outcome.cont 0 := eq_of_beq hr
            subst hr_eq
            have hmem_cont : (Outcome.cont 0, Ω') ∈ S_body.filter (fun (r, _) => r == Outcome.cont 0) :=
              List.mem_filter.mpr ⟨hmem, by simp⟩
            have hrel := List.all_eq_true.mp hcont_ok (Outcome.cont 0, Ω') hmem_cont
            exact Or.inl ⟨rfl, stateRel_of_checkStateRelToTarget hrel⟩
          · have hr_bne : (r != Outcome.cont 0) = Bool.true := by
              simp only [bne, hr, Bool.not_false]
            exact Or.inr (List.mem_filter.mpr ⟨hmem, hr_bne⟩))
        (by
          intro r Ω' hmem
          exact (List.mem_filter.mp hmem).1)
        (symEvalLoopCont_of_evalLoopContAuto? h)

/-! ## Multi-Path Evaluator with HLLC Translation (`evalStmtAutoHLLC?`) -/

/-- Helper to construct loop body continuations for accumulator variable `p`. -/
def makeLoopBodyContinuations (p : Var) (m : Nat) (S_body : List (Outcome × State))
    (exit_branches : List (Outcome × State)) : List HLLC.Expr :=
  S_body.map (fun (r, Ω) =>
    if r == Outcome.cont 0 then
      HLLC.Expr.inl (HLLC.Expr.var p)
    else
      let j := exit_branches.findIdx (fun (r', Ω') => r' == r && Ω'.stateBeq Ω)
      HLLC.Expr.inr (sumInj j m (HLLC.Expr.var p)))

/-- Check whether a type contains mutable borrows. -/
def Ty.hasMutBorrows : Ty → Bool
  | .refMut _ _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrows || τ₁.hasMutBorrows
  | .ref _ τ => τ.hasMutBorrows
  | _ => false

/-- Helper to evaluate a symbolic function call step with HLLC functional translation. -/
def evalCallHLLC? (prog : Prog) (Ω : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (K : List HLLC.Expr) : Option (List (Outcome × State) × HLLC.Expr) :=
  match stepCall? prog Ω dest fnName args with
  | some Ω' =>
    let backVars := match prog.findFun? fnName with
      | some fd =>
        if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
          match evalArgs? Ω args with
          | some (_, Ω_n) => (List.range' Ω_n.nextAbsId fd.regions.length).map (fun id => s!"back_{id}")
          | none => fd.regions.map (fun ρ => s!"back_{ρ}")
        else []
      | none => []
    match K with
    | [k] => some ([(.unit, Ω')], buildCallExpr dest.rootVar fnName args backVars k)
    | _ => none
  | none => none

theorem symEvalStmtHLLC_call_of_evalCallHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {dest : Place} {fnName : FunName} {args : List Operand} {K : List HLLC.Expr}
    {res : List (Outcome × State) × HLLC.Expr}
    (h : evalCallHLLC? prog Ω dest fnName args K = some res) :
    SymEvalStmtHLLC prog prog_hllc Ω (.call dest fnName args) res.1 K res.2 := by
  simp only [evalCallHLLC?] at h
  split at h <;> try contradiction
  rename_i Ω' hstep
  cases K with
  | nil => simp at h
  | cons k ks =>
    cases ks with
    | nil =>
      injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_call_of_stepCall? hstep
    | cons _ _ => simp at h

theorem symEvalStmtHLLC_ite_symbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {n : Nat}
    (hcond : EvalOp .llbcSharp Ω op v Ω')
    (hsym : v.stripLoans = .sym σ .bool)
    (hlen : S₀.length = n)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ (K.take n) e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ (K.drop n) e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) K
      (.ite (translateOperand op) e₀ e₁) := by
  have hK : K = (K.take n) ++ (K.drop n) := (List.take_append_drop n K).symm
  subst hlen
  rw [hK]
  exact .ifSymbolic hcond hsym heval₀ heval₁

theorem symEvalStmtHLLC_matchSum_symbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {n : Nat}
    (hread : ReadPlace Ω .imm p v)
    (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hlen : S₀.length = n)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ (K.take n) e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ (K.drop n) e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K
      (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁) := by
  have hK : K = (K.take n) ++ (K.drop n) := (List.take_append_drop n K).symm
  subst hlen
  rw [hK]
  exact .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁

theorem symEvalStmtHLLC_loopFixpoint_helper {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω_inv : State} {body : Stmt} {S_body S : List (Outcome × State)}
    {p : Var} {m : Nat} {e_body : HLLC.Expr} {K K_exit : List HLLC.Expr}
    (hinit : StateRel Ω₀ Ω_inv)
    (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv body S_body
      (makeLoopBodyContinuations p m S_body (S_body.filter (fun (r, _) => r != Outcome.cont 0))) e_body)
    (hinv : ∀ r Ω', (r, Ω') ∈ S_body → (r = .cont 0 ∧ StateRel Ω' Ω_inv) ∨
      (r, Ω') ∈ S_body.filter (fun (r, _) => r != Outcome.cont 0))
    (hloop : SymEvalLoopContHLLC prog prog_hllc (S_body.filter (fun (r, _) => r != Outcome.cont 0)) body S K K_exit) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.loop body) S K
      (.letIn "_exit" (.loop (.var p) p e_body) (matchExit (.var "_exit") (bindExitVars p K 0))) :=
  .loopFixpoint hinit hbody hinv (fun _ _ h => (List.mem_filter.mp h).1) hloop

theorem symEvalStmtHLLC_seq_helper {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s₀ s₁ : Stmt} {S₀ S₀' S : List (Outcome × State)}
    {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
    (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀' K₀ e₀)
    (hS : S₀' = S₀)
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
    SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e₀ := by
  subst hS
  exact .seq heval₀ hcont

inductive ReorgBackBinding where
  | none
  | letIn (x : Var) (rhs : HLLC.Expr)
  | endAbs (x y : Var) (absId : AbsId) (p : Var)

def applyReorgBackBinding (b : ReorgBackBinding) (e : HLLC.Expr) : HLLC.Expr :=
  match b with
  | .none => e
  | .letIn x rhs => .letIn x rhs e
  | .endAbs x y absId p => HLLC.Expr.letPair x y (.app (.var s!"back_{absId}") (.var p)) e

def reorgBackBindingStep (Ω : State) : ReorgStep → ReorgBackBinding
  | .endMut ℓ =>
    match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ with
    | some (.id (.var x)), some (.id (.var p)) =>
      if x != p then .letIn x (.var p) else .none
    | some (.step (.step (.id (.var x)) .borrowMut) .right), some (.id (.var p)) =>
      .letIn x (.inr (.var p))
    | some (.step (.step (.id (.var x)) .borrowMut) .left), some (.id (.var p)) =>
      .letIn x (.inl (.var p))
    | _, _ => .none
  | .endAbs absId =>
    match Ω.findAbs? absId with
    | some A =>
      let loanVars := A.vals.filterMap (fun v =>
        match v with
        | .borrowMut ℓ _ =>
          (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, val) =>
            match id with
            | .var x => if val.containsLoan ℓ then some x else none
            | _ => none)
        | _ => none)
      let p := match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, _) =>
        match id with
        | .var "pz" => some "pz"
        | _ => none) with
        | some name => name
        | none => "pz"
      match loanVars.eraseDups with
      | [x, y] => .endAbs x y absId p
      | [x] =>
        if A.regions.isEmpty then .letIn x (.var "p")
        else if loanVars.length == 2 then .letIn x (.app (.var s!"back_{absId}") (.var "pz"))
        else if A.vals.length == 1 then .letIn x (.app (.var s!"back_{absId}") (.val .unit))
        else if A.regions == [1] then .letIn x (.app (.var s!"back_{absId}") (.fst (.var "r")))
        else if A.regions == [0] && (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun (id, _) => id == .var "r") then
          .letIn x (.app (.var s!"back_{absId}") (.snd (.var "r")))
        else .none
      | _ => .none
    | none => .none
  | _ => .none

theorem symEvalStmtHLLC_reorg_binding {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e)
    (b : ReorgBackBinding) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ s S K (applyReorgBackBinding b e) := by
  cases b with
  | none => exact .reorg hreorg heval
  | letIn x rhs => exact .reorgEndMut hreorg heval
  | endAbs x y absId p => exact .reorgEndAbs hreorg heval

theorem symEvalStmtHLLC_assign_step {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {rv : Rval} {K : List HLLC.Expr}
    {res : List (Outcome × State) × HLLC.Expr}
    (hstep : stepAssign? Ω p rv = some Ω')
    (hK : (match K with
          | [k] => some ([(.unit, Ω')], if p.rootVar == "ret" && !k.hasVar "ret" then k else .letIn p.rootVar (translatePlaceUpdate p (translateRval rv)) k)
          | _ => none) = some res) :
    SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) res.1 K res.2 := by
  cases K with
  | nil => simp at hK
  | cons k ks =>
    cases ks with
    | nil =>
      injection hK with hEq; rcases hEq with ⟨rfl, rfl⟩
      split
      · exact symEvalStmtHLLC_assignRet_of_stepAssign? hstep
      · exact symEvalStmtHLLC_assign_of_stepAssign? hstep
    | cons _ _ => simp at hK

theorem symEvalStmtHLLC_output_step {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {K : List HLLC.Expr}
    {res : List (Outcome × State) × HLLC.Expr}
    (hstep : stepOutput? Ω p = some Ω')
    (hK : (match K with | [k] => some ([(.unit, Ω')], k) | _ => none) = some res) :
    SymEvalStmtHLLC prog prog_hllc Ω (.output p) res.1 K res.2 := by
  cases K with
  | nil => simp at hK
  | cons k ks =>
    cases ks with
    | nil =>
      injection hK with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_output_of_stepOutput? hstep
    | cons _ _ => simp at hK

/-- Multi-path symbolic statement evaluator computing the elaborated HLLC expression alongside branches. -/
def evalStmtAutoHLLC? (fixedAbs : List AbsId) :
    Nat → Prog → HLLC.Prog → State → Stmt → List HLLC.Expr → Option (List (Outcome × State) × HLLC.Expr)
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, prog_hllc, Ω, s, K =>
    match s with
    | .skip => match K with | [k] => some ([(.unit, Ω)], k) | _ => none
    | .panic => match K with | [_] => some ([(.panic, Ω)], .panic) | _ => none
    | .brk i => match K with | [k] => some ([(.brk i, Ω)], k) | _ => none
    | .cont i => match K with | [k] => some ([(.cont i, Ω)], k) | _ => none
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret with
      | some step => match runReorgStep? Ω step with
        | some Ω₁ =>
          let b := reorgBackBindingStep Ω step
          match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ .ret K with
          | some (S', e') => some (S', applyReorgBackBinding b e')
          | none => none
        | none => match K with | [k] => some ([(.ret, Ω)], k) | _ => none
      | none => match K with | [k] => some ([(.ret, Ω)], k) | _ => none
    | .seq s₀ s₁ =>
      match evalStmtAuto? fixedAbs fuel prog Ω s₀ with
      | some S₀ =>
        match evalContAutoHLLC? (evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc)
                                (evalStmtAuto? fixedAbs fuel prog) S₀ s₁ K with
        | some (S, K₀) => match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₀ K₀ with
          | some (S₀', e₀) => if decide (branchListBeq S₀' S₀) then some (S, e₀) else none
          | none => none
        | none => none
      | none => none
    | .assign p rv =>
      match stepAssign? Ω p rv with
      | some Ω' => match K with
        | [k] =>
          let expr := if p.rootVar == "ret" && !k.hasVar "ret" then k else .letIn p.rootVar (translatePlaceUpdate p (translateRval rv)) k
          some ([(.unit, Ω')], expr)
        | _ => none
      | none => match pickReorgForStmt? fixedAbs Ω (.assign p rv) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            let b := reorgBackBindingStep Ω step
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.assign p rv) K with
            | some (S', e') => some (S', applyReorgBackBinding b e')
            | none => none
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => match K with | [k] => some ([(.unit, Ω')], k) | _ => none
      | none => match pickReorgForStmt? fixedAbs Ω (.output p) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            let b := reorgBackBindingStep Ω step
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.output p) K with
            | some (S', e') => some (S', applyReorgBackBinding b e')
            | none => none
          | none => none
        | none => none
    | .call dest fnName args =>
      match evalCallHLLC? prog Ω dest fnName args K with
      | some res => some res
      | none => match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            let b := reorgBackBindingStep Ω step
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.call dest fnName args) K with
            | some (S', e') => some (S', applyReorgBackBinding b e')
            | none => none
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      match evalOp? Ω Ω.nextSym cond with
      | some (v, Ω') => match v with
        | .lit (.bool Bool.true) => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω' s₀ K
        | .lit (.bool Bool.false) => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω' s₁ K
        | _ => match v.stripLoans with
          | .sym σ .bool => match evalStmtAuto? fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀ with
            | some S₀ =>
              let K₀ := K.take S₀.length; let K₁ := K.drop S₀.length
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ .true) s₀ K₀,
                    evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ .false) s₁ K₁ with
              | some (S₀', e₀), some (S₁', e₁) =>
                if decide (S₀'.length == S₀.length) then some (S₀' ++ S₁', .ite (translateOperand cond) e₀ e₁) else none
              | _, _ => none
            | none => none
          | _ => none
      | none => match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            let b := reorgBackBindingStep Ω step
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.ite cond s₀ s₁) K with
            | some (S', e') => some (S', applyReorgBackBinding b e')
            | none => none
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v => match v.stripLoans with
        | .left _ _ => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₀ K
        | .right _ _ => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₁ K
        | .sym σ (.sum τ₀ τ₁) =>
          let σ₀ := Ω.nextSym; let σ₁ := Ω.nextSym + 1
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtAuto? fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ with
            | some S₀ =>
              let K₀ := K.take S₀.length; let K₁ := K.drop S₀.length
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ K₀,
                    evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ K₁ with
              | some (S₀', e₀), some (S₁', e₁) =>
                if decide (S₀'.length == S₀.length) then some (S₀' ++ S₁', .matchSum (translatePlace p) p.rootVar e₀ p.rootVar e₁) else none
              | _, _ => none
            | none => none
          else none
        | _ => match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
          | some step => match runReorgStep? Ω step with
            | some Ω₁ =>
              let b := reorgBackBindingStep Ω step
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.matchSum p s₀ s₁) K with
              | some (S', e') => some (S', applyReorgBackBinding b e')
              | none => none
            | none => none
          | none => none
      | none => match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            let b := reorgBackBindingStep Ω step
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.matchSum p s₀ s₁) K with
            | some (S', e') => some (S', applyReorgBackBinding b e')
            | none => none
          | none => none
        | none => none
    | .loop body =>
      match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, v) =>
        match id, v with | .var p, .borrowMut ℓ_cur v₀ => some (p, ℓ_cur, v₀) | _, _ => none) with
      | some (p, ℓ_cur, v₀) =>
        let τ := v₀.ty; let invInfo := pickLoopInvariant fixedAbs Ω p ℓ_cur v₀
        let abs_inv := invInfo.1; let ℓ_inv := invInfo.2.1; let steps_init := invInfo.2.2
        match runStateRelSteps? Ω steps_init with
        | some Ω_inv => match evalStmtAuto? fixedAbs fuel prog Ω_inv body with
          | some S_body =>
            let abs_tmp := Ω_inv.nextAbsId
            let cont_branches := S_body.filter (fun (r, _) => r == Outcome.cont 0)
            let exit_branches := S_body.filter (fun (r, _) => r != Outcome.cont 0)
            let checkContBranch : Outcome × State → Bool := fun (_, Ω_body) =>
              let u_mut := ((Iris.Std.FiniteMap.toList (M := StateF) Ω_body.env).findSome? (fun (id, v) =>
                match id, v with | Ident.unnamed u, .borrowMut _ (.loanMut _ _) => some u | _, _ => none)).getD 0
              let ℓ_step := match Ω_body (.var p) with | some (.borrowMut ℓ' _) => ℓ' | _ => ℓ_inv + 1
              let clearSteps : List StateRelStep :=
                (Iris.Std.FiniteMap.toList (M := StateF) Ω_inv.env).filterMap (fun (id, v) =>
                  match id, v with | .var x, .bot τ_x => if x != p && Ω_body (.var x) != some (.bot τ_x) then some (StateRelStep.clearVar x τ_x) else none | _, _ => none)
              let steps_inv : List StateRelStep :=
                [.anonMutBorMutLoanToAbs u_mut abs_tmp] ++ clearSteps ++
                [.eraseAllAnons, .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_inv τ,
                 .reborrowMutBorAbs (.id (.var p)) ℓ_inv abs_tmp,
                 .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_step τ,
                 .toSym (.step (.id (.var p)) .borrowMut) 0 τ]
              checkStateRelToTarget Ω_body steps_inv Ω_inv
            if cont_branches.all checkContBranch then
              let m := exit_branches.length
              let K_body := makeLoopBodyContinuations p m S_body exit_branches
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω_inv body K_body with
              | some (S_body', e_body) =>
                if decide (branchListBeq S_body' S_body) then
                  match evalLoopContAutoHLLC? exit_branches K with
                  | some (S, _) => some (S, .letIn "_exit" (.loop (.var p) p e_body) (matchExit (.var "_exit") (bindExitVars p K 0)))
                  | none => none
                else none
              | none => none
            else none
          | none => none
        | none => none
      | none => none

theorem symEvalStmtHLLC_ite_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {cond : Operand} {s₀ s₁ : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.ite cond s₀ s₁) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.ite cond s₀ s₁) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h
  · rename_i v Ω' hcond
    split at h
    · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h)
    · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h)
    · split at h <;> try contradiction
      rename_i σ hstrip
      split at h <;> try contradiction
      rename_i S₀ hs₀
      generalize hres₀ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ Val.true) s₀ (K.take S₀.length) = res₀ at h
      generalize hres₁ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ Val.false) s₁ (K.drop S₀.length) = res₁ at h
      cases res₀ with
      | none => contradiction
      | some r₀ =>
        rcases r₀ with ⟨S₀', e₀⟩
        cases res₁ with
        | none => contradiction
        | some r₁ =>
          rcases r₁ with ⟨S₁', e₁⟩
          dsimp only at h
          split at h <;> try contradiction
          rename_i hlen
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          have hs₀' := ih hres₀
          have hs₁' := ih hres₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtHLLC_ite_symbolic (evalOp_of_evalOp? hcond) hstrip
            (decide_eq_true_eq.mp hlen) hs₀' hs₁'
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i Ω₁ hreorg
    split at h <;> try contradiction
    rename_i res heval_next
    injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
    exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hreorg) (ih heval_next) _

theorem symEvalStmtHLLC_matchSum_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {p : Place} {s₀ s₁ : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.matchSum p s₀ s₁) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h
  · rename_i v hrd
    split at h <;> try contradiction
    · rename_i v' τ₁ hstrip
      exact .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih h)
    · rename_i v' τ₀ hstrip
      exact .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih h)
    · rename_i σ τ₀ τ₁ hstrip
      split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
      split at h <;> try contradiction
      rename_i S₀ hs₀
      generalize hres₀ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ ((Val.sym Ω.nextSym τ₀).left τ₁)) s₀ (K.take S₀.length) = res₀ at h
      generalize hres₁ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ ((Val.sym (Ω.nextSym + 1) τ₁).right τ₀)) s₁ (K.drop S₀.length) = res₁ at h
      cases res₀ with
      | none => contradiction
      | some r₀ =>
        rcases r₀ with ⟨S₀', e₀⟩
        cases res₁ with
        | none => contradiction
        | some r₁ =>
          rcases r₁ with ⟨S₁', e₁⟩
          dsimp only at h
          split at h <;> try contradiction
          rename_i hlen
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          have hs₀' := ih hres₀
          have hs₁' := ih hres₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtHLLC_matchSum_symbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1) (State.freshSym_of_hasSym_false hfresh.2)
            (decide_eq_true_eq.mp hlen) hs₀' hs₁'
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i Ω₁ hreorg
      split at h <;> try contradiction
      rename_i res heval_next
      injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hreorg) (ih heval_next) _
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i Ω₁ hreorg
    split at h <;> try contradiction
    rename_i res heval_next
    injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
    exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hreorg) (ih heval_next) _

theorem symEvalStmtHLLC_loop_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {body : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.loop body) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.loop body) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h <;> try contradiction
  rename_i p ℓ_cur v₀ _
  split at h <;> try contradiction
  rename_i Ω_inv hinit
  split at h <;> try contradiction
  rename_i S_body hbody
  split at h <;> try contradiction
  rename_i hcont_ok
  generalize hbody_hllc : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω_inv body
      (makeLoopBodyContinuations p (S_body.filter (fun (r, _) => r != Outcome.cont 0)).length S_body (S_body.filter (fun (r, _) => r != Outcome.cont 0))) = res_body at h
  cases res_body with
  | none => contradiction
  | some r_body =>
    rcases r_body with ⟨S_body', e_body⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbeq
    have hbeq_eq : S_body' = S_body := branchList_eq_of_beq (decide_eq_true_eq.mp hbeq)
    subst hbeq_eq
    generalize hloop : evalLoopContAutoHLLC? (S_body'.filter (fun (r, _) => r != Outcome.cont 0)) K = res_loop at h
    cases res_loop with
    | none => contradiction
    | some r_loop =>
      rcases r_loop with ⟨S_loop, K_exit⟩
      dsimp only at h
      injection h with hEq
      injection hEq with hS he
      subst hS; subst he
      exact symEvalStmtHLLC_loopFixpoint_helper (stateRel_of_runStateRelSteps? hinit)
        (ih hbody_hllc)
        (by
          intro r Ω' hmem
          by_cases hr : (r == Outcome.cont 0)
          · have hr_eq : r = Outcome.cont 0 := eq_of_beq hr
            subst hr_eq
            have hmem_cont : (Outcome.cont 0, Ω') ∈ S_body'.filter (fun (r, _) => r == Outcome.cont 0) :=
              List.mem_filter.mpr ⟨hmem, by simp⟩
            have hrel := List.all_eq_true.mp hcont_ok (Outcome.cont 0, Ω') hmem_cont
            exact Or.inl ⟨rfl, stateRel_of_checkStateRelToTarget hrel⟩
          · have hr_bne : (r != Outcome.cont 0) = Bool.true := by
              simp only [bne, hr, Bool.not_false]
            exact Or.inr (List.mem_filter.mpr ⟨hmem, hr_bne⟩))
        (symEvalLoopContHLLC_of_evalLoopContAutoHLLC? hloop)

theorem symEvalStmtHLLC_seq_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s₀ s₁ : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.seq s₀ s₁) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h <;> try contradiction
  rename_i S₀ hs₀
  generalize heval_cont : evalContAutoHLLC? (evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc)
                            (evalStmtAuto? fixedAbs fuel prog) S₀ s₁ K = res_cont at h
  cases res_cont with
  | none => contradiction
  | some r_cont =>
    rcases r_cont with ⟨S_cont, K₀⟩
    dsimp only at h
    generalize heval₀ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₀ K₀ = res₀ at h
    cases res₀ with
    | none => contradiction
    | some r₀ =>
      rcases r₀ with ⟨S₀', e₀⟩
      dsimp only at h
      split at h <;> try contradiction
      rename_i hbeq
      have hS : S₀' = S₀ := branchList_eq_of_beq (decide_eq_true_eq.mp hbeq)
      injection h with hEq
      injection hEq with hS_res he_res
      subst hS_res; subst he_res
      exact symEvalStmtHLLC_seq_helper (ih heval₀) hS
        (symEvalContHLLC_of_evalContAutoHLLC? (fun _ _ _ _ _ h' => ih h') heval_cont)

theorem symEvalStmtHLLC_of_evalStmtAutoHLLC? {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (h : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  induction fuel generalizing Ω s K S e with
  | zero => simp [evalStmtAutoHLLC?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .skip Ω k
        | cons _ _ => contradiction
    | panic =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .panic Ω k
        | cons _ _ => contradiction
    | brk i =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .brk Ω i k
        | cons _ _ => contradiction
    | cont i =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .cont Ω i k
        | cons _ _ => contradiction
    | ret =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ hstep
          split at h <;> try contradiction
          rename_i res heval_next
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hstep) (ih heval_next) _
        · cases K with
          | nil => contradiction
          | cons k ks =>
            cases ks with
            | nil =>
              injection h with hEq; injection hEq with hS he; subst hS; subst he
              exact .ret Ω k
            | cons _ _ => contradiction
      · cases K with
        | nil => contradiction
        | cons k ks =>
          cases ks with
          | nil =>
            injection h with hEq; injection hEq with hS he; subst hS; subst he
            exact .ret Ω k
          | cons _ _ => contradiction
    | seq s₀ s₁ =>
      exact symEvalStmtHLLC_seq_case ih h
    | assign p rv =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' hstep
        exact symEvalStmtHLLC_assign_step hstep h
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        split at h <;> try contradiction
        rename_i res heval_next
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hreorg) (ih heval_next) _
    | output p =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' hstep
        exact symEvalStmtHLLC_output_step hstep h
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        split at h <;> try contradiction
        rename_i res heval_next
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hreorg) (ih heval_next) _
    | call dest fnName args =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i res hcall
        injection h with hEq; subst hEq
        exact symEvalStmtHLLC_call_of_evalCallHLLC? hcall
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        split at h <;> try contradiction
        rename_i res heval_next
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        exact symEvalStmtHLLC_reorg_binding (reorg_of_runReorgStep? hreorg) (ih heval_next) _
    | ite cond s₀ s₁ =>
      exact symEvalStmtHLLC_ite_case ih h
    | matchSum p s₀ s₁ =>
      exact symEvalStmtHLLC_matchSum_case ih h
    | loop body =>
      exact symEvalStmtHLLC_loop_case ih h

/-- Translate a function body into an HLLC expression using symbolic execution. -/
def translateFunDeclBody? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl)
    (absIds : List AbsId) (Ω₀ : State) (fuel : Nat := 200) :
    Option (List (Outcome × State) × List HLLC.Expr × HLLC.Expr) :=
  match evalStmtAuto? absIds fuel prog Ω₀ fd.body with
  | some S =>
    let K := makeFunBodyContinuations fd S
    match evalStmtAutoHLLC? absIds fuel prog prog_hllc Ω₀ fd.body K with
    | some (S', e) =>
      if decide (branchListBeq S' S) then some (S, K, e) else none
    | none => none
  | none => none

theorem symEvalStmtHLLC_of_translateFunDeclBody? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {Ω₀ : State} {fuel : Nat}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : translateFunDeclBody? prog prog_hllc fd absIds Ω₀ fuel = some (S, K, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e := by
  simp only [translateFunDeclBody?] at h
  split at h <;> try contradiction
  rename_i S_auto h_auto
  generalize heval_hllc : evalStmtAutoHLLC? absIds fuel prog prog_hllc Ω₀ fd.body (makeFunBodyContinuations fd S_auto) = res_hllc at h
  cases res_hllc with
  | none => contradiction
  | some r_hllc =>
    rcases r_hllc with ⟨S', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbeq
    have hS : S' = S_auto := branchList_eq_of_beq (decide_eq_true_eq.mp hbeq)
    subst hS
    injection h with hEq
    injection hEq with hS_res h_rest
    injection h_rest with hK_res he_res
    subst hS_res; subst hK_res; subst he_res
    exact symEvalStmtHLLC_of_evalStmtAutoHLLC? heval_hllc

theorem continuations_of_translateFunDeclBody? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {Ω₀ : State} {fuel : Nat}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : translateFunDeclBody? prog prog_hllc fd absIds Ω₀ fuel = some (S, K, e)) :
    K = makeFunBodyContinuations fd S := by
  simp only [translateFunDeclBody?] at h
  split at h <;> try contradiction
  rename_i S_auto h_auto
  generalize heval_hllc : evalStmtAutoHLLC? absIds fuel prog prog_hllc Ω₀ fd.body (makeFunBodyContinuations fd S_auto) = res_hllc at h
  cases res_hllc with
  | none => contradiction
  | some r_hllc =>
    rcases r_hllc with ⟨S', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    injection h with hEq
    injection hEq with hS_res h_rest
    injection h_rest with hK_res he_res
    subst hS_res; subst hK_res
    rfl

/-! ## High-Level `InitSym`, `FinalSym`, and `BorrowChecks` Verifiers -/

/-- Empty signature abstractions `A_in` for `fd.regions` when `fd` has no borrow parameters. -/
def FunDecl.emptyRegionsAbs (fd : FunDecl) : List RegionAbs :=
  (fd.regions.zip fd.regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] })

/-- Initial symbolic state `Ω₀` for a parameterless function `fd`. -/
def FunDecl.initStateNoParams (fd : FunDecl) : State :=
  fd.initSymState [] fd.emptyRegionsAbs

theorem InitSym.of_no_params {fd : FunDecl}
    (hparams : fd.params = [])
    (hnodup : fd.regions.Nodup)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd fd.regions (fun _ => []) [] fd.initStateNoParams := by
  have h₁ : InitExternList State.empty (fd.params.map Prod.snd) (fun _ => []) := by
    rw [hparams]; exact .nil
  have h₂ : ProjOutputList State.empty (fd.params.map Prod.snd) [] (fun _ => []) := by
    rw [hparams]; exact .nil
  exact .mk rfl hnodup h₁ h₂ (by intro ℓ ⟨ρ, w, hw, _⟩; simp at hw) rfl hnodupVars hnodup

/-- Check that a branch `(r, Ω')` of a function `fd` (with no external borrows and borrow-free return type)
    either panics or refines `fd.finalSymState`. -/
def checkBranchNoExtBorrow (fd : FunDecl) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) fd.emptyRegionsAbs
    let steps : List StateRelStep :=
      [.eraseAllAnons, .clearVars (fd.params ++ fd.locals), .toSym (.id (.var fd.retVar)) σ_ret fd.retTy]
    !fd.retTy.hasBorrows && !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

theorem branch_ok_of_checkBranchNoExtBorrow {fd : FunDecl} {Ω₀ : State} {res : Outcome × State}
    (h : checkBranchNoExtBorrow fd Ω₀ res = Bool.true) :
    (∃ Ω', res = (.panic, Ω')) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions (fun _ => []) Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ =>
    simp [checkBranchNoExtBorrow] at h
  | panic =>
    exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchNoExtBorrow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hnoBor, hfresh₀⟩, hfresh'⟩, hrel⟩
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) fd.emptyRegionsAbs
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    exact .mk
      (.symbolic hnoBor (State.freshSym_of_hasSym_false hfresh₀))
      (.symbolic hnoBor (State.freshSym_of_hasSym_false hfresh'))
      rfl

/-- Computable end-to-end `BorrowChecks` checker for a parameterless function `fd` (e.g. `main`). -/
def checkBorrowChecksNoParams (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  fd.params.isEmpty && decide fd.regions.Nodup &&
  decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
  let Ω₀ := fd.initStateNoParams
  match evalStmtAuto? fd.regions fuel prog Ω₀ fd.body with
  | some S => S.all (checkBranchNoExtBorrow fd Ω₀)
  | none => Bool.false

theorem borrowChecks_of_checkBorrowChecksNoParams {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksNoParams prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksNoParams, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hparams, hnodup⟩, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  exact ⟨fd.regions, fun _ => [], [], fd.initStateNoParams, S,
    InitSym.of_no_params hparams hnodup hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => branch_ok_of_checkBranchNoExtBorrow (hbody res hres)⟩

/-- Translate an LLBC type to an HLLC type (erasing borrow references). -/
def translateTy : Ty → HLLC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (translateTy τ₀) (translateTy τ₁)
  | .sum τ₀ τ₁ => .sum (translateTy τ₀) (translateTy τ₁)
  | .ref _ τ => translateTy τ
  | .refMut _ τ => translateTy τ

/-- Synthesize the translated HLLC function declaration for a parameterless function `fd` (e.g. `main`). -/
def synthesizeFunDeclNoParamsHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  if fd.params.isEmpty && decide fd.regions.Nodup &&
     decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
    let Ω₀ := fd.initStateNoParams
    match translateFunDeclBody? prog prog_hllc fd fd.regions Ω₀ fuel with
    | some (S, K, e) =>
      if S.all (checkBranchNoExtBorrow fd Ω₀) then
        some ({ name := fd.name, params := [], retTy := translateTy fd.retTy, body := e }, S, K)
      else none
    | none => none
  else none

theorem borrowChecksHLLC_of_synthesizeFunDeclNoParamsHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclNoParamsHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclNoParamsHLLC?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hparams, hnodup⟩, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd fd.regions fd.initStateNoParams fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨fd.regions, fun _ => [], [], fd.initStateNoParams, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_no_params hparams hnodup hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      exact branch_ok_of_checkBranchNoExtBorrow (hbranches res hres)

/-- Synthesize the translated HLLC function declaration for a parameterless function `fd` (e.g. `main`). -/
def translateFunDeclNoParams? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclNoParamsHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclNoParams? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclNoParams? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclNoParams?] at h
  generalize hsynth : synthesizeFunDeclNoParamsHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclNoParamsHLLC? hsynth

/-- Initial symbolic state `Ω₀` for a function `fd` with a single borrow-free parameter `(x, τ)`. -/
def FunDecl.initStateOnePlainParam (fd : FunDecl) (τ : Ty) : State :=
  fd.initSymState [.sym 0 τ] fd.emptyRegionsAbs

theorem InitSym.of_one_plain_param {fd : FunDecl} {x : Var} {τ : Ty}
    (hparams : fd.params = [(x, τ)])
    (hnodup : fd.regions.Nodup)
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd fd.regions (fun _ => []) [.sym 0 τ] (fd.initStateOnePlainParam τ) := by
  have h₁ : InitExternList State.empty (fd.params.map Prod.snd) (fun _ => []) := by
    rw [hparams]
    simpa using InitExternList.cons (.symbolic hnoBor) .nil (by intro ℓ ⟨_, _, hw, _⟩; simp at hw)
  have h₂ : ProjOutputList State.empty (fd.params.map Prod.snd) [.sym 0 τ] (fun _ => []) := by
    rw [hparams]
    refine by
      simpa using ProjOutputList.cons
        (.symbolic hnoBor (State.freshSym_of_hasSym_false (Ω := State.empty) rfl))
        .nil
        ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
         fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  exact .mk rfl hnodup h₁ h₂ (by intro ℓ ⟨_, _, hw, _⟩; simp at hw) rfl hnodupVars hnodup

/-- Computable `BorrowChecks` checker for a function `fd` with a single borrow-free parameter `(x, τ)`
    and borrow-free return type (e.g. `call_choose`). -/
def checkBorrowChecksOnePlainParam (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.params with
  | [(_, τ)] =>
    !τ.hasBorrows && decide fd.regions.Nodup &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOnePlainParam τ
    match evalStmtAuto? fd.regions fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchNoExtBorrow fd Ω₀)
    | none => Bool.false
  | _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOnePlainParam {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOnePlainParam prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOnePlainParam] at h
  split at h <;> try contradiction
  rename_i x τ hparams
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnoBor, hnodup⟩, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  exact ⟨fd.regions, fun _ => [], [.sym 0 τ], fd.initStateOnePlainParam τ, S,
    InitSym.of_one_plain_param hparams hnodup hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => branch_ok_of_checkBranchNoExtBorrow (hbody res hres)⟩

/-- Synthesize the translated HLLC function declaration for a function `fd` with a single plain borrow-free parameter. -/
def synthesizeFunDeclOnePlainParamHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.params with
  | [(x, τ)] =>
    if !τ.hasBorrows && decide fd.regions.Nodup &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOnePlainParam τ
      match translateFunDeclBody? prog prog_hllc fd fd.regions Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchNoExtBorrow fd Ω₀) then
          some ({ name := fd.name, params := [(x, translateTy τ)], retTy := translateTy fd.retTy, body := e }, S, K)
        else none
      | none => none
    else none
  | _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOnePlainParamHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOnePlainParamHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOnePlainParamHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ hparams
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hnoBor, hnodup⟩, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd fd.regions (fd.initStateOnePlainParam τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨fd.regions, fun _ => [], [.sym 0 τ], fd.initStateOnePlainParam τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_one_plain_param hparams hnodup hnoBor hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      exact branch_ok_of_checkBranchNoExtBorrow (hbranches res hres)

/-- Synthesize the translated HLLC function declaration for a function `fd` with a single plain borrow-free parameter. -/
def translateFunDeclOnePlainParam? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOnePlainParamHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOnePlainParam? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOnePlainParam? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOnePlainParam?] at h
  generalize hsynth : synthesizeFunDeclOnePlainParamHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOnePlainParamHLLC? hsynth

/-- External borrow map for a single `&'0 mut τ` parameter. -/
def extOneRefMut (τ : Ty) : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.borrowMut 0 (.ignored τ)] else []) ++ []

/-- Input loan map for a single `&'0 mut τ` parameter. -/
def outOneRefMut (τ : Ty) : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.loanMut 1 τ] else []) ++ []

/-- Initial signature abstractions `A_in` for a single `&'0 mut τ` parameter. -/
def absInOneRefMut (τ : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extOneRefMut τ ρ ++ outOneRefMut τ ρ })

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def absFinalOneRefMut (τ : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] ++ extOneRefMut τ ρ })

/-- Initial symbolic state `Ω₀` for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def FunDecl.initStateOneRefMut (fd : FunDecl) (τ : Ty) : State :=
  fd.initSymState [.borrowMut 1 (.sym 0 τ)] (absInOneRefMut τ)

theorem InitSym.of_one_refMut {fd : FunDecl} {x : Var} {τ : Ty}
    (hregs : fd.regions = [0])
    (hparams : fd.params = [(x, .refMut 0 τ)])
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0] (extOneRefMut τ) [.borrowMut 1 (.sym 0 τ)] (fd.initStateOneRefMut τ) := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) (extOneRefMut τ) := by
    rw [hparams]
    exact .cons
      (.mut hnoBor (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw)
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) [.borrowMut 1 (.sym 0 τ)] (outOneRefMut τ) := by
    rw [hparams]
    exact .cons
      (.mut hnoBor
        (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
        (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
       fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInOneRefMut])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ0 : ℓ = 0 := by
    by_cases hρ : ρ == 0
    · simp only [extOneRefMut, hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
      subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
    · simp [extOneRefMut, hρ] at hw
  subst hℓ0
  refine ⟨by rfl, ?_⟩
  rintro ⟨ρ', w', hw', hℓ'⟩
  by_cases hρ' : ρ' == 0
  · simp only [outOneRefMut, hρ', ↓reduceIte, List.append_nil, List.mem_singleton] at hw'
    subst hw'; simp [Val.containsLoan] at hℓ'
  · simp [outOneRefMut, hρ'] at hw'

/-- Branch checker for `fn f<'0>(x: &'0 mut τ) -> ()` (e.g. `ref_incr`, `OptionMatch.f`). -/
def checkBranchOneRefMutUnit (fd : FunDecl) (x : Var) (τ : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret .unit) (absFinalOneRefMut τ)
    let steps : List StateRelStep :=
      [.eraseAllAnons, .moveVarToAnon x (.refMut 0 τ) 0, .anonMutBorToAbs 0 1,
       .mergeMutCancel 0 1 0 1 τ,
       .clearVars (fd.params ++ fd.locals),
       .toSym (.id (.var fd.retVar)) σ_ret .unit]
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret && checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `fn f<'0>(x: &'0 mut τ) -> ()` (e.g. `ref_incr`, `OptionMatch.f`). -/
def checkBorrowChecksOneRefMutUnit (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(x, .refMut 0 τ)], .unit =>
    !τ.hasBorrows &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOneRefMut τ
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchOneRefMutUnit fd x τ Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOneRefMutUnit {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOneRefMutUnit prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOneRefMutUnit] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams hret
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨hnoBor, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0], extOneRefMut τ, [.borrowMut 1 (.sym 0 τ)], fd.initStateOneRefMut τ, S,
    InitSym.of_one_refMut hregs hparams hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchOneRefMutUnit] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchOneRefMutUnit, Bool.and_eq_true, Bool.not_eq_true'] at hbr
    rcases hbr with ⟨⟨hfresh₀, hfresh'⟩, hrel⟩
    let σ_ret := max (fd.initStateOneRefMut τ).nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret .unit) (absFinalOneRefMut τ)
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput (fd.initStateOneRefMut τ) fd.retTy (.sym σ_ret .unit) (fun _ => []) := by
      rw [hret]
      exact .symbolic rfl (State.freshSym_of_hasSym_false hfresh₀)
    have hret' : ProjOutput Ω' fd.retTy (.sym σ_ret .unit) (fun _ => []) := by
      rw [hret]
      exact .symbolic rfl (State.freshSym_of_hasSym_false hfresh')
    exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefMut])

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def synthesizeFunDeclOneRefMutUnitHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(x, .refMut 0 τ)], .unit =>
    if !τ.hasBorrows &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOneRefMut τ
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchOneRefMutUnit fd x τ Ω₀) then
          some ({ name := fd.name, params := [(x, translateTy τ)], retTy := .pair .unit (.fn .unit (translateTy τ)), body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOneRefMutUnitHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOneRefMutUnitHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOneRefMutUnitHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams hret
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] (fd.initStateOneRefMut τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0], extOneRefMut τ, [.borrowMut 1 (.sym 0 τ)], fd.initStateOneRefMut τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_one_refMut hregs hparams hnoBor hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      have hbr := hbranches res hres
      rcases res with ⟨r, Ω'⟩
      cases r with
      | unit | brk _ | cont _ => simp [checkBranchOneRefMutUnit] at hbr
      | panic => exact Or.inl ⟨Ω', rfl⟩
      | ret =>
        simp only [checkBranchOneRefMutUnit, Bool.and_eq_true, Bool.not_eq_true'] at hbr
        rcases hbr with ⟨⟨hfresh₀, hfresh'⟩, hrel⟩
        let σ_ret := max (fd.initStateOneRefMut τ).nextSym Ω'.nextSym
        let Ω₁ := fd.finalSymState (.sym σ_ret .unit) (absFinalOneRefMut τ)
        refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
        have hret₀ : ProjOutput (fd.initStateOneRefMut τ) fd.retTy (.sym σ_ret .unit) (fun _ => []) := by
          rw [hret]
          exact .symbolic rfl (State.freshSym_of_hasSym_false hfresh₀)
        have hret' : ProjOutput Ω' fd.retTy (.sym σ_ret .unit) (fun _ => []) := by
          rw [hret]
          exact .symbolic rfl (State.freshSym_of_hasSym_false hfresh')
        exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefMut])

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def translateFunDeclOneRefMutUnit? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOneRefMutUnitHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOneRefMutUnit? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOneRefMutUnit? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOneRefMutUnit?] at h
  generalize hsynth : synthesizeFunDeclOneRefMutUnitHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOneRefMutUnitHLLC? hsynth

/-- External borrow map for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int)`. -/
def extChoose : RegionVar → List Val :=
  fun ρ => [] ++
    ((if ρ == 0 then [.borrowMut 0 (.ignored .int)] else []) ++
     ((if ρ == 0 then [.borrowMut 1 (.ignored .int)] else []) ++ []))

/-- Input loan map for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int)`. -/
def outChoose : RegionVar → List Val :=
  fun ρ => [] ++
    ((if ρ == 0 then [.loanMut 2 .int] else []) ++
     ((if ρ == 0 then [.loanMut 3 .int] else []) ++ []))

/-- Initial signature abstractions `A_in` for `choose`. -/
def absInChoose : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extChoose ρ ++ outChoose ρ })

/-- Initial symbolic parameter values for `choose`. -/
def paramValsChoose : List Val :=
  [.sym 0 .bool, .borrowMut 2 (.sym 1 .int), .borrowMut 3 (.sym 2 .int)]

/-- Initial symbolic state `Ω₀` for `choose`. -/
def FunDecl.initStateChoose (fd : FunDecl) : State :=
  fd.initSymState paramValsChoose absInChoose

theorem InitSym.of_choose {fd : FunDecl} {b x y : Var}
    (hregs : fd.regions = [0])
    (hparams : fd.params = [(b, .bool), (x, .refMut 0 .int), (y, .refMut 0 .int)])
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0] extChoose paramValsChoose fd.initStateChoose := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) extChoose := by
    rw [hparams]
    refine .cons (.symbolic rfl) (.cons
      (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      (.cons (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl)) .nil
        (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw))
      ?_) (by intro ℓ ⟨_, _, hw, _⟩; simp at hw)
    intro ℓ ⟨ρ, w, hw, hℓ⟩ ⟨ρ', w', hw', hℓ'⟩
    have hℓ0 : ℓ = 0 := by
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
      · simp [hρ] at hw
    subst hℓ0
    by_cases hρ' : ρ' == 0
    · simp only [hρ', ↓reduceIte, List.append_nil, List.mem_singleton] at hw'
      subst hw'; simp [Val.containsLoan] at hℓ'
    · simp [hρ'] at hw'
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) paramValsChoose outChoose := by
    rw [hparams]
    refine .cons
      (.symbolic rfl (State.freshSym_of_hasSym_false (Ω := State.empty) rfl))
      (.cons
        (.mut rfl
          (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
          (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
        (.cons
          (.mut rfl
            (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
            (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
          .nil
          ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
           fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩)
        ⟨?_, ?_⟩)
      ⟨?_, ?_⟩
    · intro σ hσ
      have hσ1 : σ = 1 := by
        rcases hσ with h₁ | ⟨ρ, w, hw, h₂⟩
        · simp [Val.containsSym] at h₁; exact h₁
        · by_cases hρ : ρ == 0
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw; simp [Val.containsSym] at h₂
          · simp [hρ] at hw
      subst hσ1
      refine ⟨by decide, ?_⟩
      rintro ⟨ρ, w, hw, h₂⟩
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
        subst hw; simp [Val.containsSym] at h₂
      · simp [hρ] at hw
    · intro ℓ hℓ
      have hℓ2 : ℓ = 2 := by
        rcases hℓ with h₁ | ⟨ρ, w, hw, h₂⟩
        · simp [Val.containsLoan] at h₁; exact h₁
        · by_cases hρ : ρ == 0
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw; simp [Val.containsLoan] at h₂; exact h₂
          · simp [hρ] at hw
      subst hℓ2
      refine ⟨by decide, ?_⟩
      rintro ⟨ρ, w, hw, h₂⟩
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
        subst hw; simp [Val.containsLoan] at h₂
      · simp [hρ] at hw
    · intro σ hσ
      have hσ0 : σ = 0 := by
        rcases hσ with h₁ | ⟨_, _, hw, _⟩
        · simp [Val.containsSym] at h₁; exact h₁
        · simp at hw
      subst hσ0
      refine ⟨by decide, ?_⟩
      rintro ⟨ρ, w, hw, h₂⟩
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp [Val.containsSym] at h₂
      · simp [hρ] at hw
    · intro ℓ hℓ
      rcases hℓ with h₁ | ⟨_, _, hw, _⟩
      · simp [Val.containsLoan] at h₁
      · simp at hw
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInChoose])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ01 : ℓ = 0 ∨ ℓ = 1 := by
    by_cases hρ : ρ == 0
    · simp only [extChoose, hρ, ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simp [Val.containsLoan] at hℓ; exact Or.inl hℓ
      · simp [Val.containsLoan] at hℓ; exact Or.inr hℓ
    · simp [extChoose, hρ] at hw
  rcases hℓ01 with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ' : ρ' == 0
    · simp only [outChoose, hρ', ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [Val.containsLoan] at hℓ'
    · simp [outChoose, hρ'] at hw'
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ' : ρ' == 0
    · simp only [outChoose, hρ', ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [Val.containsLoan] at hℓ'
    · simp [outChoose, hρ'] at hw'

/-- Branch checker for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int) -> &'0 mut int`. -/
def checkBranchChoose (fd : FunDecl) (x y : Var) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let ℓ_ret := max Ω₀.nextLoan Ω'.nextLoan
    let A_sig : List RegionAbs :=
      ([0].zip [0]).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (if ρ == 0 then [.loanMut ℓ_ret .int] else []) ++ extChoose ρ })
    let Ω₁ := fd.finalSymState (.borrowMut ℓ_ret (.sym σ_ret .int)) A_sig
    let steps : List StateRelStep :=
      if Ω' (.var x) == some (.bot (.refMut 0 .int)) then
        [.eraseAllAnons, .moveVarToAnon y (.refMut 0 .int) 0, .anonMutBorToAbs 0 1,
         .mergeMutCancel 0 1 0 3 .int,
         .reborrowMutBorAbs (.id (.var fd.retVar)) ℓ_ret 1,
         .mergeMutCancel 0 1 0 2 .int, .absCommAppend 0 2,
         .toSym (.step (.id (.var fd.retVar)) .borrowMut) σ_ret .int,
         .clearVars (fd.params ++ fd.locals)]
      else
        [.eraseAllAnons, .moveVarToAnon x (.refMut 0 .int) 0, .anonMutBorToAbs 0 1,
         .mergeMutCancel 0 1 0 2 .int,
         .reborrowMutBorAbs (.id (.var fd.retVar)) ℓ_ret 1,
         .mergeMutCancel 0 1 0 3 .int, .absCommAppend 0 2,
         .toSym (.step (.id (.var fd.retVar)) .borrowMut) σ_ret .int,
         .clearVars (fd.params ++ fd.locals)]
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    !Ω₀.hasLoan ℓ_ret && !Ω'.hasLoan ℓ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `choose`. -/
def checkBorrowChecksChoose (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(_, .bool), (x, .refMut 0 .int), (y, .refMut 0 .int)], .refMut 0 .int =>
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateChoose
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchChoose fd x y Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksChoose {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksChoose prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksChoose] at h
  split at h <;> try contradiction
  rename_i b x y hregs hparams hret
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hnodupVars, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0], extChoose, paramValsChoose, fd.initStateChoose, S,
    InitSym.of_choose hregs hparams hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchChoose] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchChoose, Bool.and_eq_true, Bool.not_eq_true'] at hbr
    rcases hbr with ⟨⟨⟨⟨hfreshSym₀, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
    let σ_ret := max fd.initStateChoose.nextSym Ω'.nextSym
    let ℓ_ret := max fd.initStateChoose.nextLoan Ω'.nextLoan
    let A_sig : List RegionAbs :=
      ([0].zip [0]).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (if ρ == 0 then [.loanMut ℓ_ret .int] else []) ++ extChoose ρ })
    let Ω₁ := fd.finalSymState (.borrowMut ℓ_ret (.sym σ_ret .int)) A_sig
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput fd.initStateChoose fd.retTy (.borrowMut ℓ_ret (.sym σ_ret .int))
        (fun ρ => if ρ == 0 then [.loanMut ℓ_ret .int] else []) := by
      rw [hret]
      exact .mut rfl (State.freshSym_of_hasSym_false hfreshSym₀) (State.freshLoan_of_hasLoan_false hfreshLoan₀)
    have hret' : ProjOutput Ω' fd.retTy (.borrowMut ℓ_ret (.sym σ_ret .int))
        (fun ρ => if ρ == 0 then [.loanMut ℓ_ret .int] else []) := by
      rw [hret]
      exact .mut rfl (State.freshSym_of_hasSym_false hfreshSym') (State.freshLoan_of_hasLoan_false hfreshLoan')
    exact .mk hret₀ hret' (by simp [hregs, A_sig])

/-- Synthesize the translated HLLC function declaration for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int) -> &'0 mut int`. -/
def synthesizeFunDeclChooseHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(b, .bool), (x, .refMut 0 .int), (y, .refMut 0 .int)], .refMut 0 .int =>
    if decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateChoose
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchChoose fd x y Ω₀) then
          some ({ name := fd.name,
                  params := [(b, .bool), (x, .int), (y, .int)],
                  retTy := .pair .int (.fn .int (.pair .int .int)),
                  body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclChooseHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclChooseHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclChooseHLLC?] at h
  split at h <;> try contradiction
  rename_i b x y hregs hparams hret
  split at h <;> try contradiction
  rename_i hnodupVars
  simp only [decide_eq_true_eq] at hnodupVars
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] fd.initStateChoose fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0], extChoose, paramValsChoose, fd.initStateChoose, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_choose hregs hparams hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      have hbr := hbranches res hres
      rcases res with ⟨r, Ω'⟩
      cases r with
      | unit | brk _ | cont _ => simp [checkBranchChoose] at hbr
      | panic => exact Or.inl ⟨Ω', rfl⟩
      | ret =>
        simp only [checkBranchChoose, Bool.and_eq_true, Bool.not_eq_true'] at hbr
        rcases hbr with ⟨⟨⟨⟨hfreshSym₀, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
        let σ_ret := max fd.initStateChoose.nextSym Ω'.nextSym
        let ℓ_ret := max fd.initStateChoose.nextLoan Ω'.nextLoan
        let A_sig : List RegionAbs :=
          ([0].zip [0]).map (fun (id, ρ) =>
            { absId := id, regions := [ρ],
              vals := (if ρ == 0 then [.loanMut ℓ_ret .int] else []) ++ extChoose ρ })
        let Ω₁ := fd.finalSymState (.borrowMut ℓ_ret (.sym σ_ret .int)) A_sig
        refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
        have hret₀ : ProjOutput fd.initStateChoose fd.retTy (.borrowMut ℓ_ret (.sym σ_ret .int))
            (fun ρ => if ρ == 0 then [.loanMut ℓ_ret .int] else []) := by
          rw [hret]
          exact .mut rfl (State.freshSym_of_hasSym_false hfreshSym₀) (State.freshLoan_of_hasLoan_false hfreshLoan₀)
        have hret' : ProjOutput Ω' fd.retTy (.borrowMut ℓ_ret (.sym σ_ret .int))
            (fun ρ => if ρ == 0 then [.loanMut ℓ_ret .int] else []) := by
          rw [hret]
          exact .mut rfl (State.freshSym_of_hasSym_false hfreshSym') (State.freshLoan_of_hasLoan_false hfreshLoan')
        exact .mk hret₀ hret' (by simp [hregs, A_sig])

/-- Synthesize the translated HLLC function declaration for `choose`. -/
def translateFunDeclChoose? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclChooseHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclChoose? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclChoose? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclChoose?] at h
  generalize hsynth : synthesizeFunDeclChooseHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclChooseHLLC? hsynth

/-- External borrow map for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int))`. -/
def extSwap : RegionVar → List Val :=
  fun ρ => ((if ρ == 0 then [.borrowMut 0 (.ignored .int)] else []) ++
            (if ρ == 1 then [.borrowMut 1 (.ignored .int)] else [])) ++ []

/-- Input loan map for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int))`. -/
def outSwap : RegionVar → List Val :=
  fun ρ => ((if ρ == 0 then [.loanMut 2 .int] else []) ++
            (if ρ == 1 then [.loanMut 3 .int] else [])) ++ []

/-- Initial signature abstractions `A_in` for `swap`. -/
def absInSwap : List RegionAbs :=
  ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extSwap ρ ++ outSwap ρ })

/-- Initial symbolic parameter values for `swap`. -/
def paramValsSwap : List Val :=
  [.pair (.borrowMut 2 (.sym 0 .int)) (.borrowMut 3 (.sym 1 .int))]

/-- Initial symbolic state `Ω₀` for `swap`. -/
def FunDecl.initStateSwap (fd : FunDecl) : State :=
  fd.initSymState paramValsSwap absInSwap

theorem InitSym.of_swap {fd : FunDecl} {z : Var}
    (hregs : fd.regions = [0, 1])
    (hparams : fd.params = [(z, .pair (.refMut 0 .int) (.refMut 1 .int))])
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0, 1] extSwap paramValsSwap fd.initStateSwap := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) extSwap := by
    rw [hparams]
    refine .cons
      (.pair
        (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
        (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
        ?_)
      .nil
      (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw)
    intro ℓ ⟨ρ, w, hw, hℓ⟩ ⟨ρ', w', hw', hℓ'⟩
    have hℓ0 : ℓ = 0 := by
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
      · simp [hρ] at hw
    have hℓ1 : ℓ = 1 := by
      by_cases hρ' : ρ' == 1
      · simp only [hρ', ↓reduceIte, List.mem_singleton] at hw'
        subst hw'; simp [Val.containsLoan] at hℓ'; exact hℓ'
      · simp [hρ'] at hw'
    rw [hℓ0] at hℓ1
    contradiction
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) paramValsSwap outSwap := by
    rw [hparams]
    have hp : ProjOutput State.empty (.pair (.refMut 0 .int) (.refMut 1 .int))
        (.pair (.borrowMut 2 (.sym 0 .int)) (.borrowMut 3 (.sym 1 .int)))
        (projOutputAbs 0 2 (.pair (.refMut 0 .int) (.refMut 1 .int))) :=
      projOutput_of_projOutputVal? (Ω := State.empty) (σ₀ := 0) (ℓ₀ := 2) (τ := .pair (.refMut 0 .int) (.refMut 1 .int)) rfl
    exact .cons hp .nil
      ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
       fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInSwap])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ01 : ℓ = 0 ∨ ℓ = 1 := by
    by_cases hρ0 : ρ == 0
    · rw [beq_iff_eq] at hρ0; subst hρ0
      simp [extSwap] at hw
      subst hw; simp [Val.containsLoan] at hℓ; exact Or.inl hℓ
    · by_cases hρ1 : ρ == 1
      · rw [beq_iff_eq] at hρ1; subst hρ1
        simp [extSwap] at hw
        subst hw; simp [Val.containsLoan] at hℓ; exact Or.inr hℓ
      · simp [extSwap, hρ0, hρ1] at hw
  rcases hℓ01 with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ0 : ρ' == 0
    · rw [beq_iff_eq] at hρ0; subst hρ0
      simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
    · by_cases hρ1 : ρ' == 1
      · rw [beq_iff_eq] at hρ1; subst hρ1
        simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
      · simp [outSwap, hρ0, hρ1] at hw'
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ0 : ρ' == 0
    · rw [beq_iff_eq] at hρ0; subst hρ0
      simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
    · by_cases hρ1 : ρ' == 1
      · rw [beq_iff_eq] at hρ1; subst hρ1
        simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
      · simp [outSwap, hρ0, hρ1] at hw'

/-- Branch checker for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int)) -> (&'1 mut int, &'0 mut int)`. -/
def checkBranchSwap (fd : FunDecl) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ₀ := max Ω₀.nextSym Ω'.nextSym
    let ℓ₀ := max Ω₀.nextLoan Ω'.nextLoan
    let retTySwap : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)
    match projOutputVal? Ω₀ σ₀ ℓ₀ retTySwap, projOutputVal? Ω' σ₀ ℓ₀ retTySwap with
    | some v_out, some v_out' =>
      v_out == v_out' &&
      let A_out_ret := projOutputAbs σ₀ ℓ₀ retTySwap
      let A_sig : List RegionAbs :=
        ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
          { absId := id, regions := [ρ],
            vals := A_out_ret ρ ++ extSwap ρ })
      let Ω₁ := fd.finalSymState v_out A_sig
      let steps : List StateRelStep :=
        [.eraseAllAnons,
         .reborrowMutBorAbs (.step (.id (.var fd.retVar)) .snd) (ℓ₀ + 1) 2,
         .mergeMutCancel 0 2 0 2 .int, .absCommAppend 0 1,
         .toSym (.step (.step (.id (.var fd.retVar)) .snd) .borrowMut) (σ₀ + 1) .int,
         .reborrowMutBorAbs (.step (.id (.var fd.retVar)) .fst) ℓ₀ 2,
         .mergeMutCancel 1 2 1 3 .int, .absCommAppend 1 1,
         .toSym (.step (.step (.id (.var fd.retVar)) .fst) .borrowMut) σ₀ .int,
         .clearVars (fd.params ++ fd.locals)]
      checkStateRelToTarget Ω' steps Ω₁
    | _, _ => Bool.false
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `swap`. -/
def checkBorrowChecksSwap (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0, 1], [(_, .pair (.refMut 0 .int) (.refMut 1 .int))], .pair (.refMut 1 .int) (.refMut 0 .int) =>
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateSwap
    match evalStmtAuto? [0, 1] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchSwap fd Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksSwap {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksSwap prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksSwap] at h
  split at h <;> try contradiction
  rename_i z hregs hparams hret
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hnodupVars, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0, 1], extSwap, paramValsSwap, fd.initStateSwap, S,
    InitSym.of_swap hregs hparams hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchSwap] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchSwap] at hbr
    split at hbr <;> try contradiction
    rename_i v_out v_out' hout₀ hout'
    simp only [Bool.and_eq_true, beq_iff_eq] at hbr
    rcases hbr with ⟨rfl, hrel⟩
    let σ₀ := max fd.initStateSwap.nextSym Ω'.nextSym
    let ℓ₀ := max fd.initStateSwap.nextLoan Ω'.nextLoan
    let retTySwap : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)
    let A_out_ret := projOutputAbs σ₀ ℓ₀ retTySwap
    let A_sig : List RegionAbs :=
      ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := A_out_ret ρ ++ extSwap ρ })
    let Ω₁ := fd.finalSymState v_out A_sig
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput fd.initStateSwap fd.retTy v_out A_out_ret := by
      rw [hret]; exact projOutput_of_projOutputVal? hout₀
    have hret' : ProjOutput Ω' fd.retTy v_out A_out_ret := by
      rw [hret]; exact projOutput_of_projOutputVal? hout'
    exact .mk hret₀ hret' (by simp [hregs, A_sig])

/-- Synthesize the translated HLLC function declaration for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int)) -> (&'1 mut int, &'0 mut int)`. -/
def synthesizeFunDeclSwapHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0, 1], [(z, .pair (.refMut 0 .int) (.refMut 1 .int))], .pair (.refMut 1 .int) (.refMut 0 .int) =>
    if decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateSwap
      match translateFunDeclBody? prog prog_hllc fd [0, 1] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchSwap fd Ω₀) then
          some ({ name := fd.name,
                  params := [(z, .pair .int .int)],
                  retTy := .pair (.pair .int .int) (.pair (.fn .int .int) (.fn .int .int)),
                  body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclSwapHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclSwapHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclSwapHLLC?] at h
  split at h <;> try contradiction
  rename_i z hregs hparams hret
  split at h <;> try contradiction
  rename_i hnodupVars
  simp only [decide_eq_true_eq] at hnodupVars
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0, 1] fd.initStateSwap fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0, 1], extSwap, paramValsSwap, fd.initStateSwap, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_swap hregs hparams hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      have hbr := hbranches res hres
      rcases res with ⟨r, Ω'⟩
      cases r with
      | unit | brk _ | cont _ => simp [checkBranchSwap] at hbr
      | panic => exact Or.inl ⟨Ω', rfl⟩
      | ret =>
        simp only [checkBranchSwap] at hbr
        split at hbr <;> try contradiction
        rename_i v_out v_out' hout₀ hout'
        simp only [Bool.and_eq_true, beq_iff_eq] at hbr
        rcases hbr with ⟨rfl, hrel⟩
        let σ₀ := max fd.initStateSwap.nextSym Ω'.nextSym
        let ℓ₀ := max fd.initStateSwap.nextLoan Ω'.nextLoan
        let retTySwap : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)
        let A_out_ret := projOutputAbs σ₀ ℓ₀ retTySwap
        let A_sig : List RegionAbs :=
          ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
            { absId := id, regions := [ρ],
              vals := A_out_ret ρ ++ extSwap ρ })
        let Ω₁ := fd.finalSymState v_out A_sig
        refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
        have hret₀ : ProjOutput fd.initStateSwap fd.retTy v_out A_out_ret := by
          rw [hret]; exact projOutput_of_projOutputVal? hout₀
        have hret' : ProjOutput Ω' fd.retTy v_out A_out_ret := by
          rw [hret]; exact projOutput_of_projOutputVal? hout'
        exact .mk hret₀ hret' (by simp [hregs, A_sig])

/-- Synthesize the translated HLLC function declaration for `swap`. -/
def translateFunDeclSwap? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclSwapHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclSwap? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclSwap? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclSwap?] at h
  generalize hsynth : synthesizeFunDeclSwapHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclSwapHLLC? hsynth

/-- External borrow map for a single `&'0 τ` parameter. -/
def extOneRefShr : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.borrowShr 0] else []) ++ []

/-- Input loan map for a single `&'0 τ` parameter. -/
def outOneRefShr (τ : Ty) : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.loanShr 1 (.sym 0 τ)] else []) ++ []

/-- Initial signature abstractions `A_in` for a single `&'0 τ` parameter. -/
def absInOneRefShr (τ : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extOneRefShr ρ ++ outOneRefShr τ ρ })

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 τ) -> &'0 τ_ret`. -/
def absFinalOneRefShr (ℓ_ret : Loan) (σ_ret : SymId) (τ_ret : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ],
      vals := (if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) ++ extOneRefShr ρ })

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 τ) -> τ_ret` (borrow-free `τ_ret`). -/
def absFinalOneRefShrPlain : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] ++ extOneRefShr ρ })

/-- Initial symbolic state `Ω₀` for `fn f<'0>(x: &'0 τ) -> ...`. -/
def FunDecl.initStateOneRefShr (fd : FunDecl) (τ : Ty) : State :=
  fd.initSymState [.borrowShr 1] (absInOneRefShr τ)

theorem InitSym.of_one_refShr {fd : FunDecl} {x : Var} {τ : Ty}
    (hregs : fd.regions = [0])
    (hparams : fd.params = [(x, .ref 0 τ)])
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0] extOneRefShr [.borrowShr 1] (fd.initStateOneRefShr τ) := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) extOneRefShr := by
    rw [hparams]
    exact .cons
      (.shared hnoBor (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw)
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) [.borrowShr 1] (outOneRefShr τ) := by
    rw [hparams]
    exact .cons
      (.shared hnoBor
        (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
        (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
       fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInOneRefShr])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ0 : ℓ = 0 := by
    by_cases hρ : ρ == 0
    · simp only [extOneRefShr, hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
      subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
    · simp [extOneRefShr, hρ] at hw
  subst hℓ0
  refine ⟨by rfl, ?_⟩
  rintro ⟨ρ', w', hw', hℓ'⟩
  by_cases hρ' : ρ' == 0
  · simp only [outOneRefShr, hρ', ↓reduceIte, List.append_nil, List.mem_singleton] at hw'
    subst hw'; simp [Val.containsLoan] at hℓ'
  · simp [outOneRefShr, hρ'] at hw'

/-- Branch checker for `fn f<'0>(x: &'0 τ) -> &'0 τ_ret` (e.g. `id_shr`, `get_fst`). -/
def checkBranchOneRefShr (fd : FunDecl) (x : Var) (τ τ_ret : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let ℓ_ret := max Ω₀.nextLoan Ω'.nextLoan
    let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefShr ℓ_ret σ_ret τ_ret)
    let absorbParamSteps : List StateRelStep :=
      if Ω' (.var x) == some (.borrowShr 1) then
        [.moveVarToAnon x (.ref 0 τ) 0, .anonShrBorToAbs 0 1, .mergeShrCancel 0 1 0 1]
      else []
    let finishSteps : List StateRelStep :=
      match Ω' (.var fd.retVar) with
      | some (.borrowShr ℓ_sub) =>
        if ℓ_sub == 1 then
          [.toSym (.step (.abs 0 1) .loanShr) σ_ret τ_ret,
           .substLoan ℓ_ret 1,
           .absCommAppend 0 1,
           .clearVars (fd.params ++ fd.locals)]
        else
          let clearIdx :=
            match Ω'.lookup (.step (.step (.abs 0 1) .loanShr) .fst) with
            | some (.loanShr ℓ' _) => if ℓ' == ℓ_sub then 2 else 1
            | _ => 2
          [.absEndSharedLoan (.abs 0 1),
           .absDeconstructPair 0 1,
           .absClearValue 0 clearIdx,
           .toSym (.step (.abs 0 1) .loanShr) σ_ret τ_ret,
           .substLoan ℓ_ret ℓ_sub,
           .absCommAppend 0 1,
           .clearVars (fd.params ++ fd.locals)]
      | _ => []
    let steps : List StateRelStep :=
      [.eraseAllAnons] ++ absorbParamSteps ++ finishSteps
    !τ_ret.hasBorrows &&
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    !Ω₀.hasLoan ℓ_ret && !Ω'.hasLoan ℓ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Branch checker for `fn f<'0>(x: &'0 τ) -> τ_ret` when `τ_ret` has no borrows. -/
def checkBranchOneRefShrPlain (fd : FunDecl) (x : Var) (τ : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) absFinalOneRefShrPlain
    let absorbParamSteps : List StateRelStep :=
      if Ω' (.var x) == some (.borrowShr 1) then
        [.moveVarToAnon x (.ref 0 τ) 0, .anonShrBorToAbs 0 1, .mergeShrCancel 0 1 0 1]
      else []
    let steps : List StateRelStep :=
      [.eraseAllAnons] ++ absorbParamSteps ++
      [.absEndSharedLoan (.abs 0 1),
       .absClearValue 0 1,
       .clearVars (fd.params ++ fd.locals),
       .toSym (.id (.var fd.retVar)) σ_ret fd.retTy]
    !fd.retTy.hasBorrows && !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for a function with a single shared-reference parameter
    `fn f<'0>(x: &'0 τ) -> ...` (returning either `&'0 τ_ret` or a borrow-free type `τ_ret`). -/
def checkBorrowChecksOneRefShr (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params with
  | [0], [(x, .ref 0 τ)] =>
    !τ.hasBorrows &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOneRefShr τ
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S =>
      match fd.retTy with
      | .ref 0 τ_ret => S.all (checkBranchOneRefShr fd x τ τ_ret Ω₀)
      | _ => S.all (checkBranchOneRefShrPlain fd x τ Ω₀)
    | none => Bool.false
  | _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOneRefShr {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOneRefShr prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOneRefShr] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨hnoBor, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  refine ⟨[0], extOneRefShr, [.borrowShr 1], fd.initStateOneRefShr τ, S,
    InitSym.of_one_refShr hregs hparams hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  split at hbody
  · rename_i τ_ret hret
    simp only [List.all_eq_true] at hbody
    have hbr := hbody res hres
    rcases res with ⟨r, Ω'⟩
    cases r with
    | unit | brk _ | cont _ => simp [checkBranchOneRefShr] at hbr
    | panic => exact Or.inl ⟨Ω', rfl⟩
    | ret =>
      simp only [checkBranchOneRefShr, Bool.and_eq_true, Bool.not_eq_true'] at hbr
      rcases hbr with ⟨⟨⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
      let σ_ret := max (fd.initStateOneRefShr τ).nextSym Ω'.nextSym
      let ℓ_ret := max (fd.initStateOneRefShr τ).nextLoan Ω'.nextLoan
      let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefShr ℓ_ret σ_ret τ_ret)
      refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
      have hret₀ : ProjOutput (fd.initStateOneRefShr τ) fd.retTy (.borrowShr ℓ_ret)
          (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
        rw [hret]
        exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
          (State.freshLoan_of_hasLoan_false hfreshLoan₀)
      have hret' : ProjOutput Ω' fd.retTy (.borrowShr ℓ_ret)
          (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
        rw [hret]
        exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
          (State.freshLoan_of_hasLoan_false hfreshLoan')
      exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefShr])
  · simp only [List.all_eq_true] at hbody
    have hbr := hbody res hres
    rcases res with ⟨r, Ω'⟩
    cases r with
    | unit | brk _ | cont _ => simp [checkBranchOneRefShrPlain] at hbr
    | panic => exact Or.inl ⟨Ω', rfl⟩
    | ret =>
      simp only [checkBranchOneRefShrPlain, Bool.and_eq_true, Bool.not_eq_true'] at hbr
      rcases hbr with ⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hrel⟩
      let σ_ret := max (fd.initStateOneRefShr τ).nextSym Ω'.nextSym
      let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) absFinalOneRefShrPlain
      refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
      have hret₀ : ProjOutput (fd.initStateOneRefShr τ) fd.retTy (.sym σ_ret fd.retTy) (fun _ => []) :=
        .symbolic hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
      have hret' : ProjOutput Ω' fd.retTy (.sym σ_ret fd.retTy) (fun _ => []) :=
        .symbolic hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
      exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefShrPlain])

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 τ) -> ...`. -/
def synthesizeFunDeclOneRefShrHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params with
  | [0], [(x, .ref 0 τ)] =>
    if !τ.hasBorrows &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOneRefShr τ
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        match fd.retTy with
        | .ref 0 τ_ret =>
          if S.all (checkBranchOneRefShr fd x τ τ_ret Ω₀) then
            some ({ name := fd.name,
                    params := [(x, translateTy τ)],
                    retTy := translateTy fd.retTy,
                    body := e }, S, K)
          else none
        | _ =>
          if S.all (checkBranchOneRefShrPlain fd x τ Ω₀) then
            some ({ name := fd.name,
                    params := [(x, translateTy τ)],
                    retTy := translateTy fd.retTy,
                    body := e }, S, K)
          else none
      | none => none
    else none
  | _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOneRefShrHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOneRefShrHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOneRefShrHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] (fd.initStateOneRefShr τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h
    · rename_i τ_ret hret
      split at h <;> try contradiction
      rename_i hbranches
      simp only [List.all_eq_true] at hbranches
      injection h with hEq
      injection hEq with hfd_res h_rest
      injection h_rest with hS_res hK_res
      subst hfd_res; subst hS_res; subst hK_res
      refine ⟨[0], extOneRefShr, [.borrowShr 1], fd.initStateOneRefShr τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
      · exact InitSym.of_one_refShr hregs hparams hnoBor hnodupVars
      · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
      · intro res hres
        have hbr := hbranches res hres
        rcases res with ⟨r, Ω'⟩
        cases r with
        | unit | brk _ | cont _ => simp [checkBranchOneRefShr] at hbr
        | panic => exact Or.inl ⟨Ω', rfl⟩
        | ret =>
          simp only [checkBranchOneRefShr, Bool.and_eq_true, Bool.not_eq_true'] at hbr
          rcases hbr with ⟨⟨⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
          let σ_ret := max (fd.initStateOneRefShr τ).nextSym Ω'.nextSym
          let ℓ_ret := max (fd.initStateOneRefShr τ).nextLoan Ω'.nextLoan
          let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefShr ℓ_ret σ_ret τ_ret)
          refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
          have hret₀ : ProjOutput (fd.initStateOneRefShr τ) fd.retTy (.borrowShr ℓ_ret)
              (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
            rw [hret]
            exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
              (State.freshLoan_of_hasLoan_false hfreshLoan₀)
          have hret' : ProjOutput Ω' fd.retTy (.borrowShr ℓ_ret)
              (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
            rw [hret]
            exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
              (State.freshLoan_of_hasLoan_false hfreshLoan')
          exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefShr])
    · rename_i hret
      split at h <;> try contradiction
      rename_i hbranches
      simp only [List.all_eq_true] at hbranches
      injection h with hEq
      injection hEq with hfd_res h_rest
      injection h_rest with hS_res hK_res
      subst hfd_res; subst hS_res; subst hK_res
      refine ⟨[0], extOneRefShr, [.borrowShr 1], fd.initStateOneRefShr τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
      · exact InitSym.of_one_refShr hregs hparams hnoBor hnodupVars
      · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
      · intro res hres
        have hbr := hbranches res hres
        rcases res with ⟨r, Ω'⟩
        cases r with
        | unit | brk _ | cont _ => simp [checkBranchOneRefShrPlain] at hbr
        | panic => exact Or.inl ⟨Ω', rfl⟩
        | ret =>
          simp only [checkBranchOneRefShrPlain, Bool.and_eq_true, Bool.not_eq_true'] at hbr
          rcases hbr with ⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hrel⟩
          let σ_ret := max (fd.initStateOneRefShr τ).nextSym Ω'.nextSym
          let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) absFinalOneRefShrPlain
          refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
          have hret₀ : ProjOutput (fd.initStateOneRefShr τ) fd.retTy (.sym σ_ret fd.retTy) (fun _ => []) :=
            .symbolic hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
          have hret' : ProjOutput Ω' fd.retTy (.sym σ_ret fd.retTy) (fun _ => []) :=
            .symbolic hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
          exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefShrPlain])

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 τ) -> ...`. -/
def translateFunDeclOneRefShr? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOneRefShrHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOneRefShr? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOneRefShr? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOneRefShr?] at h
  generalize hsynth : synthesizeFunDeclOneRefShrHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOneRefShrHLLC? hsynth

/-- Unified computable `BorrowChecks` checker dispatching across supported function signatures. -/
def checkBorrowChecks (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  checkBorrowChecksNoParams prog fd fuel ||
  checkBorrowChecksOnePlainParam prog fd fuel ||
  checkBorrowChecksOneRefMutUnit prog fd fuel ||
  checkBorrowChecksOneRefShr prog fd fuel ||
  checkBorrowChecksChoose prog fd fuel ||
  checkBorrowChecksSwap prog fd fuel

theorem borrowChecks_of_checkBorrowChecks {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecks prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecks, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact borrowChecks_of_checkBorrowChecksNoParams fuel h
  · exact borrowChecks_of_checkBorrowChecksOnePlainParam fuel h
  · exact borrowChecks_of_checkBorrowChecksOneRefMutUnit fuel h
  · exact borrowChecks_of_checkBorrowChecksOneRefShr fuel h
  · exact borrowChecks_of_checkBorrowChecksChoose fuel h
  · exact borrowChecks_of_checkBorrowChecksSwap fuel h

/-- Unified computable HLLC translation dispatching across supported function signatures. -/
def translateFunDecl? (prog : Prog) (prog_hllc : HLLC.Prog := []) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match translateFunDeclNoParams? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOnePlainParam? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOneRefMutUnit? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOneRefShr? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclChoose? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclSwap? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDecl? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDecl? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDecl?] at h
  generalize h₁ : translateFunDeclNoParams? prog prog_hllc fd fuel = r₁ at h
  cases r₁ with
  | some fd' =>
    injection h with hEq; subst hEq
    exact borrowChecksHLLC_of_translateFunDeclNoParams? fuel h₁
  | none =>
    dsimp only at h
    generalize h₂ : translateFunDeclOnePlainParam? prog prog_hllc fd fuel = r₂ at h
    cases r₂ with
    | some fd' =>
      injection h with hEq; subst hEq
      exact borrowChecksHLLC_of_translateFunDeclOnePlainParam? fuel h₂
    | none =>
      dsimp only at h
      generalize h₃ : translateFunDeclOneRefMutUnit? prog prog_hllc fd fuel = r₃ at h
      cases r₃ with
      | some fd' =>
        injection h with hEq; subst hEq
        exact borrowChecksHLLC_of_translateFunDeclOneRefMutUnit? fuel h₃
      | none =>
        dsimp only at h
        generalize h₄ : translateFunDeclOneRefShr? prog prog_hllc fd fuel = r₄ at h
        cases r₄ with
        | some fd' =>
          injection h with hEq; subst hEq
          exact borrowChecksHLLC_of_translateFunDeclOneRefShr? fuel h₄
        | none =>
          dsimp only at h
          generalize h₅ : translateFunDeclChoose? prog prog_hllc fd fuel = r₅ at h
          cases r₅ with
          | some fd' =>
            injection h with hEq; subst hEq
            exact borrowChecksHLLC_of_translateFunDeclChoose? fuel h₅
          | none =>
            dsimp only at h
            generalize h₆ : translateFunDeclSwap? prog prog_hllc fd fuel = r₆ at h
            cases r₆ with
            | some fd' =>
              injection h with hEq; subst hEq
              exact borrowChecksHLLC_of_translateFunDeclSwap? fuel h₆
            | none => contradiction

/-- Helper to translate a list of function declarations from `fullProg`. -/
def translateProgAux? (fullProg : Prog) (prog_hllc : HLLC.Prog) (fuel : Nat) : Prog → Option HLLC.Prog
  | [] => some []
  | fd :: fds =>
    match translateFunDecl? fullProg prog_hllc fd fuel with
    | some fd_hllc =>
      match translateProgAux? fullProg prog_hllc fuel fds with
      | some fds_hllc => some (fd_hllc :: fds_hllc)
      | none => none
    | none => none

/-- Translate an entire LLBC program into an HLLC program. -/
def translateProg? (prog : Prog) (prog_hllc : HLLC.Prog := []) (fuel : Nat := 200) : Option HLLC.Prog :=
  translateProgAux? prog prog_hllc fuel prog

theorem borrowChecksHLLC_of_translateProgAux? {fullProg : Prog} {p_env : HLLC.Prog} {fuel : Nat}
    {fds : Prog} {fds_hllc : HLLC.Prog}
    (h : translateProgAux? fullProg p_env fuel fds = some fds_hllc) :
    ∀ fd ∈ fds, ∃ fd_hllc ∈ fds_hllc, BorrowChecksHLLC fullProg p_env fd fd_hllc := by
  intro fd hmem
  induction fds generalizing fds_hllc with
  | nil => contradiction
  | cons hd tl ih =>
    simp only [translateProgAux?] at h
    split at h <;> try contradiction
    rename_i hd_hllc hhd
    split at h <;> try contradiction
    rename_i tl_hllc htl
    injection h with hEq; subst hEq
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl_mem
    · exact ⟨hd_hllc, by simp, borrowChecksHLLC_of_translateFunDecl? fuel hhd⟩
    · obtain ⟨fd_hllc, hmem_tl, hbc⟩ := ih htl htl_mem
      exact ⟨fd_hllc, by simp [hmem_tl], hbc⟩

theorem borrowChecksHLLC_of_translateProg? {prog : Prog} {prog_hllc : HLLC.Prog} {p_env : HLLC.Prog} {fuel : Nat}
    (h : translateProg? prog p_env fuel = some prog_hllc) :
    ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog p_env fd fd_hllc :=
  borrowChecksHLLC_of_translateProgAux? h

theorem borrowChecksProgHLLC_of_translateProg? {prog : Prog} {prog_hllc : HLLC.Prog} (fuel : Nat := 200)
    (h : translateProg? prog prog_hllc fuel = some prog_hllc := by rfl) :
    ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc :=
  borrowChecksHLLC_of_translateProg? h

theorem borrowChecksProgHLLC_singleton {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC [fd] [fd_hllc] fd fd_hllc) :
    ∀ fd' ∈ [fd], ∃ fd'_hllc ∈ [fd_hllc], BorrowChecksHLLC [fd] [fd_hllc] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact ⟨fd_hllc, List.mem_singleton_self _, hbc⟩

theorem borrowChecksProgHLLC_pair {fd₁ fd₂ : FunDecl} {fd_hllc₁ fd_hllc₂ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd₁ fd_hllc₁)
    (h₂ : BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd₂ fd_hllc₂) :
    ∀ fd' ∈ [fd₁, fd₂], ∃ fd'_hllc ∈ [fd_hllc₁, fd_hllc₂], BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨fd_hllc₁, by simp, h₁⟩
  · exact ⟨fd_hllc₂, by simp, h₂⟩

theorem borrowChecksProgHLLC_triple {fd₁ fd₂ fd₃ : FunDecl} {fd_hllc₁ fd_hllc₂ fd_hllc₃ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₁ fd_hllc₁)
    (h₂ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₂ fd_hllc₂)
    (h₃ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₃ fd_hllc₃) :
    ∀ fd' ∈ [fd₁, fd₂, fd₃], ∃ fd'_hllc ∈ [fd_hllc₁, fd_hllc₂, fd_hllc₃],
      BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨fd_hllc₁, by simp, h₁⟩
  · exact ⟨fd_hllc₂, by simp, h₂⟩
  · exact ⟨fd_hllc₃, by simp, h₃⟩

/-- End-to-end adequacy theorem for a program with borrow-checked functions. -/
theorem progAdequate_of_borrowChecks {prog : LeanDev.LLBC.Prog}
    (hbc : ∀ fd' ∈ toSymbolic prog, BorrowChecks (toSymbolic prog) fd') :
    LeanDev.ProgAdequate prog :=
  LeanDev.progAdequate_of_borrowChecks hbc

theorem progAdequate_singleton {fd : LeanDev.LLBC.FunDecl}
    (hbc : BorrowChecks (toSymbolic [fd]) (toSymbolic fd)) :
    LeanDev.ProgAdequate [fd] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_singleton] at hmem
    subst hmem
    exact hbc)

theorem progAdequate_pair {fd₁ fd₂ : LeanDev.LLBC.FunDecl}
    (h₁ : BorrowChecks (toSymbolic [fd₁, fd₂]) (toSymbolic fd₁))
    (h₂ : BorrowChecks (toSymbolic [fd₁, fd₂]) (toSymbolic fd₂)) :
    LeanDev.ProgAdequate [fd₁, fd₂] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact h₁
    · exact h₂)

theorem progAdequate_triple {fd₁ fd₂ fd₃ : LeanDev.LLBC.FunDecl}
    (h₁ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₁))
    (h₂ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₂))
    (h₃ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₃)) :
    LeanDev.ProgAdequate [fd₁, fd₂, fd₃] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃)

end LeanDev.LLBCSharp

namespace LeanDev.LLBC.Ergonomics

def printExample (name : String) (prog : Prog) (prog_hllc : HLLC.Prog) : IO Unit := do
  IO.println s!"=== {name} ==="
  IO.println s!"LLBC:\n{Prog.toStr prog}\n"
  IO.println s!"Translated HLLC:\n{HLLC.Prog.toStr prog_hllc}\n"
  IO.println s!"Compiled PL:\n{PL.Prog.toStr (PL.compileLLBCToPLProg prog)}\n"

end LeanDev.LLBC.Ergonomics
