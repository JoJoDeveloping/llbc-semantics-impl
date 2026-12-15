import LeanDev.PL.Syntax
import LeanDev.Examples.Utils.FormatLLBC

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
  | .abort => s!"{indent}abort"
  | .loop s => s!"{indent}loop \{\n{s.toStr (indent ++ "  ")}\n{indent}}"
  | .brk i => s!"{indent}break {i}"
  | .cont i => s!"{indent}continue {i}"
  | .call dest fnName args onUnwind =>
    let base := s!"{indent}{dest} := {fnName}({String.intercalate ", " (args.map toString)})"
    if onUnwind == .panic then base
    else s!"{base} [unwind ->\n{onUnwind.toStr (indent ++ "  ")}\n{indent}]"
  | .alloc dest sz => s!"{indent}{dest} := alloc({sz})"
  | .allocDyn dest sz => s!"{indent}{dest} := alloc({sz})"
  | .free ptr => s!"{indent}free({ptr})"
  | .atomicLoad dest ptr => s!"{indent}{dest} := atomic_load({ptr})"
  | .atomicStore ptr val => s!"{indent}atomic_store({ptr}, {val})"
  | .cas dest ptr exp des => s!"{indent}{dest} := cas({ptr}, {exp}, {des})"
  | .fork fnName args none =>
    s!"{indent}fork {fnName}({String.intercalate ", " (args.map toString)})"
  | .fork fnName args (some chan) =>
    s!"{indent}fork({chan}) {fnName}({String.intercalate ", " (args.map toString)})"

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
  | .abort => "abort"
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
