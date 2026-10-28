import LeanDev.LLBC
import LeanDev.PL

namespace LeanDev.LLBC

/-! ## Pretty-Printing (`ToString`) Matching Rust's `Display` -/

instance : ToString Ident where
  toString
    | .var x => x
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
  let localsStr := String.intercalate ", " (d.locals.map fun (x, τ) => s!"{x} : {τ}")
  s!"fn {d.name}{regionsStr}({paramsStr}) locals({localsStr}) -> ({d.retVar} : {d.retTy}) \{\n{d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

def Prog.toStr (p : Prog) : String :=
  String.intercalate "\n\n" (p.map toString)

end LeanDev.LLBC

namespace LeanDev.PL

def Place.toStr : Place → String
  | .var x _ => x
  | .deref p => s!"*{p.toStr}"
  | .proj p off _ => s!"({p.toStr} + {off})"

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

def Addr.toStr (a : Addr) : String := s!"({a.blockId}, {a.offset})"

instance : ToString Addr where
  toString := Addr.toStr

def Ty.toStr : Ty → String
  | .bool => "bool"
  | .int => "int"
  | .unit => "()"
  | .pair τ₀ τ₁ => s!"({τ₀.toStr} × {τ₁.toStr})"
  | .sum τ₀ τ₁ => s!"({τ₀.toStr} + {τ₁.toStr})"
  | .ptr τ => s!"*const {τ.toStr}"

instance : ToString Ty where
  toString := Ty.toStr

def Cell.toStr : Cell → String
  | .lit l => toString l
  | .tag Bool.false => "tag(Left)"
  | .tag Bool.true => "tag(Right)"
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
  let paramsStr := String.intercalate ", " (d.params.map fun (x, τ) => s!"{x} : {τ}")
  let localsStr := String.intercalate ", " (d.locals.map fun (x, τ) => s!"{x} : {τ}")
  s!"fn {d.name}({paramsStr}) locals({localsStr}) -> ({d.retVar} : {d.retTy}) \{\n{d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

def Prog.toStr (p : Prog) : String :=
  String.intercalate "\n\n" (p.map toString)

end LeanDev.PL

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

def printExample (name : String) (prog : Prog) : IO Unit := do
  IO.println s!"=== {name} ==="
  IO.println s!"LLBC:\n{Prog.toStr prog}\n"
  IO.println s!"Compiled PL:\n{PL.Prog.toStr (PL.compileLLBCToPLProg prog)}\n"

end LeanDev.LLBC.Ergonomics
