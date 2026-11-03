import LeanDev.HLLC.Syntax
import LeanDev.Examples.Utils.FormatLLBC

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
