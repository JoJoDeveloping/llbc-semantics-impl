import LeanDev.HLLC.Syntax

namespace LeanDev.HLLC
open LeanDev.LLBC (Var)

/-- An expression is syntactically simple (duplicable/substitutable without duplicating work)
if it is a value or a variable. -/
def Expr.isSimple : Expr → Bool
  | .val _ => true
  | .var _ => true
  | _ => false

/-- Shadow-safe check ensuring that replacing free occurrences of `x` with `y` does not
capture `y` under an inner binder or touch `.val` closures. -/
def Expr.canSubstVar (x y : Var) : Expr → Bool
  | .val _ => true
  | .var _ => true
  | .unop _ e => e.canSubstVar x y
  | .binop _ e₀ e₁ => e₀.canSubstVar x y && e₁.canSubstVar x y
  | .pair e₀ e₁ => e₀.canSubstVar x y && e₁.canSubstVar x y
  | .fst e | .snd e | .inl e | .inr e => e.canSubstVar x y
  | .letIn z e₁ e₂ =>
      e₁.canSubstVar x y &&
      (if z == x then true
       else if z == y then !e₂.hasVar x
       else e₂.canSubstVar x y)
  | .lam z body =>
      if z == x then true
      else if z == y then !body.hasVar x
      else body.canSubstVar x y
  | .matchSum e x₀ e₀ x₁ e₁ =>
      e.canSubstVar x y &&
      (if x₀ == x then true else if x₀ == y then !e₀.hasVar x else e₀.canSubstVar x y) &&
      (if x₁ == x then true else if x₁ == y then !e₁.hasVar x else e₁.canSubstVar x y)
  | .ite ec et ee => ec.canSubstVar x y && et.canSubstVar x y && ee.canSubstVar x y
  | .app ef ea => ef.canSubstVar x y && ea.canSubstVar x y
  | .call _ args => (args.map (·.canSubstVar x y)).all id
  | .loop e_init x_acc e_body =>
      e_init.canSubstVar x y &&
      (if x_acc == x then true
       else if x_acc == y then !e_body.hasVar x
       else e_body.canSubstVar x y)
  | .panic => true

/-- Replace free occurrences of `.var x` with `.var y`. -/
def Expr.substVar (x y : Var) : Expr → Expr
  | .var z => if z == x then .var y else .var z
  | .val v => .val v
  | .unop op e => .unop op (e.substVar x y)
  | .binop op e₀ e₁ => .binop op (e₀.substVar x y) (e₁.substVar x y)
  | .pair e₀ e₁ => .pair (e₀.substVar x y) (e₁.substVar x y)
  | .fst e => .fst (e.substVar x y)
  | .snd e => .snd (e.substVar x y)
  | .inl e => .inl (e.substVar x y)
  | .inr e => .inr (e.substVar x y)
  | .matchSum e x₀ e₀ x₁ e₁ =>
      .matchSum (e.substVar x y)
        x₀ (if x₀ == x then e₀ else e₀.substVar x y)
        x₁ (if x₁ == x then e₁ else e₁.substVar x y)
  | .ite ec et ee => .ite (ec.substVar x y) (et.substVar x y) (ee.substVar x y)
  | .letIn z e₁ e₂ =>
      .letIn z (e₁.substVar x y) (if z == x then e₂ else e₂.substVar x y)
  | .lam z body =>
      .lam z (if z == x then body else body.substVar x y)
  | .app ef ea => .app (ef.substVar x y) (ea.substVar x y)
  | .call fn args => .call fn (args.map (·.substVar x y))
  | .loop e_init x_acc e_body =>
      .loop (e_init.substVar x y) x_acc (if x_acc == x then e_body else e_body.substVar x y)
  | .panic => .panic

/-- Substitute a simple RHS (`Val` or `Var`) for `x` in `e_tail` when shadow-safe. -/
def Expr.substSimple : Var → Expr → Expr → Option Expr
  | x, .val v, e_tail => some (e_tail.subst x v)
  | x, .var y, e_tail => if e_tail.canSubstVar x y then some (e_tail.substVar x y) else none
  | _, _, _ => none

/-- Non-recursive root peephole reductions (`let` of simple RHS, `app` of `lam`). -/
def simplifyHead : Expr → Expr
  | .letIn x e₁ e₂ =>
      if e₁.isSimple then
        match Expr.substSimple x e₁ e₂ with
        | some e' => e'
        | none    => .letIn x e₁ e₂
      else .letIn x e₁ e₂
  | .app (.lam x body) ea =>
      if ea.isSimple then
        match Expr.substSimple x ea body with
        | some e' => e'
        | none    => .letIn x ea body
      else match body with
        | .var y => if y == x then ea else .app (.lam x (.var y)) ea
        | _      => .app (.lam x body) ea
  | e => e

/-- Bottom-up structural HLLC simplifier applying `simplifyHead` at every node. -/
def simplify : Expr → Expr
  | .unop op e => simplifyHead (.unop op (simplify e))
  | .binop op e₀ e₁ => simplifyHead (.binop op (simplify e₀) (simplify e₁))
  | .pair e₀ e₁ => simplifyHead (.pair (simplify e₀) (simplify e₁))
  | .fst e => simplifyHead (.fst (simplify e))
  | .snd e => simplifyHead (.snd (simplify e))
  | .inl e => simplifyHead (.inl (simplify e))
  | .inr e => simplifyHead (.inr (simplify e))
  | .matchSum e x₀ e₀ x₁ e₁ => simplifyHead (.matchSum (simplify e) x₀ (simplify e₀) x₁ (simplify e₁))
  | .ite ec et ee => simplifyHead (.ite (simplify ec) (simplify et) (simplify ee))
  | .letIn x e₁ e₂ => simplifyHead (.letIn x (simplify e₁) (simplify e₂))
  | .lam x body => simplifyHead (.lam x (simplify body))
  | .app ef ea => simplifyHead (.app (simplify ef) (simplify ea))
  | .call fn args => simplifyHead (.call fn (args.map simplify))
  | .loop e_init x_acc e_body => simplifyHead (.loop (simplify e_init) x_acc (simplify e_body))
  | e => e

def simplifyFunDecl (fd : FunDecl) : FunDecl :=
  { fd with body := simplify fd.body }

def simplifyProg (prog : Prog) : Prog :=
  prog.map simplifyFunDecl

end LeanDev.HLLC
