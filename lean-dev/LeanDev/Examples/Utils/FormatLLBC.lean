import LeanDev.LLBC.Syntax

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
  | .rawPtr bi off => s!"ptr({bi}, {off})"
  | .unsafeCell _ cid _ => s!"UnsafeCell#{cid}"
  | .unsafeCellShr _ cid γ_sh => s!"UnsafeCellShr#{cid}@{γ_sh}"
  | .adt s mv _ _ => s!"{s.name}({reprStr mv})"
  | .adtShr s mv _ => s!"{s.name}@shr({reprStr mv})"

instance : ToString Val where
  toString := Val.toStr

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
  | .abort => s!"{indent}abort"
  | .loop s => s!"{indent}loop \{\n{s.toStr (indent ++ "  ")}\n{indent}}"
  | .brk i => s!"{indent}break {i}"
  | .cont i => s!"{indent}continue {i}"
  | .call dest fnName args onUnwind =>
    let base := s!"{indent}{dest} := {fnName}({String.intercalate ", " (args.map toString)})"
    if onUnwind == .panic then base
    else s!"{base} [unwind ->\n{onUnwind.toStr (indent ++ "  ")}\n{indent}]"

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
  | .rawPtr τ => s!"*mut {τ.toStr}"
  | .unsafeCell τ => s!"UnsafeCell<{τ.toStr}>"
  | .adt s => s.name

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
