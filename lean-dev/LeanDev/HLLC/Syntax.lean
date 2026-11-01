import LeanDev.LLBC.Syntax

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## Types -/

inductive Ty where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : Ty)
  | sum  (τ₀ τ₁ : Ty)
  | fn   (τ_arg τ_ret : Ty)
  deriving DecidableEq, Repr, Inhabited

/-! ## Expressions and Values (Iris Style) -/

mutual
  inductive Expr where
    | val      (v : Val)
    | var      (x : Var)
    | unop     (op : UnOp) (e : Expr)
    | binop    (op : BinOp) (e₀ e₁ : Expr)
    | pair     (e₀ e₁ : Expr)
    | fst      (e : Expr)
    | snd      (e : Expr)
    | inl      (e : Expr)
    | inr      (e : Expr)
    | matchSum (e : Expr) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    | ite      (e_cond e_then e_else : Expr)
    | letIn    (x : Var) (e₁ e₂ : Expr)
    | lam      (x : Var) (body : Expr)
    | app      (e_fn e_arg : Expr)
    | call     (fn : FunName) (args : List Expr)
    | loop     (e_init : Expr) (x_acc : Var) (e_body : Expr)
    | panic
    deriving Repr

  inductive Val where
    | lit  (l : Lit)
    | pair (v₀ v₁ : Val)
    | inl  (v : Val)
    | inr  (v : Val)
    | lam  (x : Var) (body : Expr)
    deriving Repr
end

instance : Inhabited Expr where
  default := .panic

instance : Inhabited Val where
  default := .lit .unit

/-! ## Convenient Value and Expression Helpers -/

@[match_pattern] abbrev Val.bool (b : Bool) : Val := .lit (.bool b)
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)
@[match_pattern] abbrev Val.unit : Val := .lit .unit

@[match_pattern] abbrev Expr.lit (l : Lit) : Expr := .val (.lit l)
@[match_pattern] abbrev Expr.bool (b : Bool) : Expr := .lit (.bool b)
@[match_pattern] abbrev Expr.int (n : Int) : Expr := .lit (.int n)
@[match_pattern] abbrev Expr.unit : Expr := .lit .unit

/-- Sequential composition: `e₁; e₂ := let _ = e₁ in e₂`. -/
def Expr.seq (e₁ e₂ : Expr) : Expr :=
  .letIn "_" e₁ e₂

/-- Let-pair desugaring: `let (x, y) = e₁ in e₂`. -/
def Expr.letPair (x y : Var) (e₁ e₂ : Expr) (tmp : Var := "_pair_tmp") : Expr :=
  .letIn tmp e₁ (.letIn x (.fst (.var tmp)) (.letIn y (.snd (.var tmp)) e₂))

/-- Assertion: `assert! cond := if cond then () else panic`. -/
def Expr.assert_ (cond : Expr) : Expr :=
  .ite cond .unit .panic

/-! ## Closed-Value Substitution -/

mutual
  def Expr.subst (x : Var) (v : Val) : Expr → Expr
    | .val w => .val w
    | .var y => if y == x then .val v else .var y
    | .unop op e => .unop op (e.subst x v)
    | .binop op e₀ e₁ => .binop op (e₀.subst x v) (e₁.subst x v)
    | .pair e₀ e₁ => .pair (e₀.subst x v) (e₁.subst x v)
    | .fst e => .fst (e.subst x v)
    | .snd e => .snd (e.subst x v)
    | .inl e => .inl (e.subst x v)
    | .inr e => .inr (e.subst x v)
    | .matchSum e x₀ e₀ x₁ e₁ =>
        .matchSum (e.subst x v)
          x₀ (if x₀ == x then e₀ else e₀.subst x v)
          x₁ (if x₁ == x then e₁ else e₁.subst x v)
    | .ite ec et ee => .ite (ec.subst x v) (et.subst x v) (ee.subst x v)
    | .letIn y e₁ e₂ =>
        .letIn y (e₁.subst x v) (if y == x then e₂ else e₂.subst x v)
    | .lam y body =>
        .lam y (if y == x then body else body.subst x v)
    | .app ef ea => .app (ef.subst x v) (ea.subst x v)
    | .call fn args => .call fn (Expr.substList x v args)
    | .loop e_init x_acc e_body =>
        .loop (e_init.subst x v) x_acc (if x_acc == x then e_body else e_body.subst x v)
    | .panic => .panic

  def Expr.substList (x : Var) (v : Val) : List Expr → List Expr
    | [] => []
    | e :: es => e.subst x v :: Expr.substList x v es
end

/-- Substitute multiple variable bindings sequentially from left to right. -/
def Expr.substMany (e : Expr) (bs : List (Var × Val)) : Expr :=
  bs.foldl (fun acc (x, v) => acc.subst x v) e

/-! ## Function Declarations and Programs -/

structure FunDecl where
  name   : FunName
  params : List (Var × Ty)
  retTy  : Ty
  body   : Expr
  deriving Repr, Inhabited

abbrev Prog := List FunDecl

def Prog.findFun? (prog : Prog) (f : FunName) : Option FunDecl :=
  prog.find? (fun d => d.name == f)

end LeanDev.HLLC
