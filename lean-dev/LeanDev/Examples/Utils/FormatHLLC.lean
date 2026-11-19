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
  | .rawPtr τ => s!"*mut {τ.toStr}"

instance : ToString Ty where
  toString := Ty.toStr

/-- Display-only prettification of the canonical unary-underscore variable names synthesized by the
HLLC translation (`_tmp_` / `_tmp_assn_` / `_sym_` / `_back_` / `_unnamed_` followed by `n` underscores encode
index `n`): `_tmp_______` is rendered as `_tmp_7`. Program variables (`v_x`) and any other names are unchanged. -/
def prettyVar (x : String) : String :=
  let tryPrefix (pre : String) : Option String :=
    if x.startsWith pre then
      let rest := x.toList.drop pre.length
      if rest.all (· == '_') then some (pre ++ toString rest.length) else none
    else none
  match tryPrefix "_tmp_assn_" with
  | some s => s
  | none =>
  match tryPrefix "_tmp_" with
  | some s => s
  | none =>
    match tryPrefix "_sym_" with
    | some s => s
    | none =>
      match tryPrefix "_back_" with
      | some s => s
      | none =>
        match tryPrefix "_unnamed_" with
        | some s => s
        | none => x

mutual
  def Val.isMultiline : Val → Bool
    | .lam _ body => Expr.isMultiline body
    | _ => false

  def Expr.isMultiline : Expr → Bool
    | .val v => Val.isMultiline v
    | .letIn .. | .ite .. | .matchSum .. | .loop .. => true
    | .lam _ body => Expr.isMultiline body
    | _ => false
end

mutual
  def Val.toStr (indent : String := "") : Val → String
    | .lit .unit => "()"
    | .lit (.bool Bool.true) => "true"
    | .lit (.bool Bool.false) => "false"
    | .lit (.int n) => toString n
    | .rawPtr bi off => s!"ptr({bi}, {off})"
    | .pair v₀ v₁ => s!"({v₀.toStr indent}, {v₁.toStr indent})"
    | .inl v => s!"inl({v.toStr indent})"
    | .inr v => s!"inr({v.toStr indent})"
    | .lam x body =>
      if body.isMultiline then
        s!"(λ {prettyVar x} =>\n{indent}  {body.toStr (indent ++ "  ")})"
      else
        s!"(λ {prettyVar x} => {body.toStr indent})"

  def Expr.toStr (indent : String := "") : Expr → String
    | .val v => v.toStr indent
    | .var x => prettyVar x
    | .unop op e => s!"{op}{e.toStr indent}"
    | .binop op e₀ e₁ => s!"({e₀.toStr indent} {op} {e₁.toStr indent})"
    | .pair e₀ e₁ => s!"({e₀.toStr indent}, {e₁.toStr indent})"
    | .fst e => s!"{e.toStr indent}.fst"
    | .snd e => s!"{e.toStr indent}.snd"
    | .inl e => s!"inl({e.toStr indent})"
    | .inr e => s!"inr({e.toStr indent})"
    | .matchSum e x₀ e₀ x₁ e₁ =>
      s!"match {e.toStr indent} with\n{indent}  | inl {prettyVar x₀} => {e₀.toStr (indent ++ "  ")}\n{indent}  | inr {prettyVar x₁} => {e₁.toStr (indent ++ "  ")}"
    | .ite ec et ee =>
      s!"if {ec.toStr indent} then\n{indent}  {et.toStr (indent ++ "  ")}\n{indent}else\n{indent}  {ee.toStr (indent ++ "  ")}"
    | .letIn x e₁ e₂ =>
      s!"let {prettyVar x} = {e₁.toStr indent} in\n{indent}{e₂.toStr indent}"
    | .lam x body =>
      if body.isMultiline then
        s!"(λ {prettyVar x} =>\n{indent}  {body.toStr (indent ++ "  ")})"
      else
        s!"(λ {prettyVar x} => {body.toStr indent})"
    | .app ef ea => s!"({ef.toStr indent} {ea.toStr indent})"
    | .call fn args => s!"{fn}({String.intercalate ", " (args.map (fun a => a.toStr indent))})"
    | .magic op _ args => s!"magic! {op}({String.intercalate ", " (args.map (fun a => a.toStr indent))})"
    | .loop e_init x_acc e_body =>
      s!"loop ({e_init.toStr indent}) (λ {prettyVar x_acc} =>\n{indent}  {e_body.toStr (indent ++ "  ")})"
    | .panic => "panic"
    | .ub => "ub"
end

instance : ToString Val where
  toString v := v.toStr ""

instance : ToString Expr where
  toString e := e.toStr ""

def FunDecl.toStr (d : FunDecl) : String :=
  let paramsStr := String.intercalate ", " (d.params.map fun (x, τ) => s!"{prettyVar x} : {τ.toStr}")
  s!"fn {d.name}({paramsStr}) -> {d.retTy.toStr} \{\n  {d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

def Prog.toStr (p : Prog) : String :=
  String.intercalate "\n\n" (p.map FunDecl.toStr)

instance : ToString Prog where
  toString := Prog.toStr

end LeanDev.HLLC
