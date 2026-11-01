import LeanDev.HLLC.Syntax

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## Operator Evaluation -/

def evalUnOp : UnOp → Val → Option Val
  | .neg, .lit (.int n) => some (.lit (.int (-n)))
  | .not, .lit (.bool b) => some (.lit (.bool (!b)))
  | _, _ => none

def evalBinOp : BinOp → Val → Val → Option Val
  | .add, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ + n₁)))
  | .sub, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ - n₁)))
  | .mul, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ * n₁)))
  | .le,  .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ ≤ n₁))))
  | .eq,  .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ = n₁))))
  | _, _, _ => none

/-! ## Evaluation Results -/

inductive Result where
  | val   (v : Val)
  | panic
  | div
  deriving Repr, Inhabited

namespace Result

def isAbort : Result → Prop
  | .panic | .div => True
  | .val _ => False

@[simp] theorem isAbort_panic : Result.panic.isAbort := trivial
@[simp] theorem isAbort_div : Result.div.isAbort := trivial
@[simp] theorem not_isAbort_val (v : Val) : ¬ (Result.val v).isAbort := nofun

end Result

/-! ## Step-Indexed Big-Step Semantics -/

mutual
  /-- Step-indexed evaluation of expressions `prog ⊢ e ⇝^n res`.
      Fuel `n` is decremented on function calls (`call`) and loop re-entry (`loop`).
      When `n = 0`, evaluation returns `.div`. -/
  inductive StepEval (prog : Prog) : Nat → Expr → Result → Prop where
    | zero (e : Expr) :
        StepEval prog 0 e .div

    | val (n : Nat) (v : Val) :
        StepEval prog (n + 1) (.val v) (.val v)

    | lam (n : Nat) (x : Var) (body : Expr) :
        StepEval prog (n + 1) (.lam x body) (.val (.lam x body))

    | panic (n : Nat) :
        StepEval prog (n + 1) .panic .panic

    | unopVal {n : Nat} {op : UnOp} {e : Expr} {v v' : Val}
        (he : StepEval prog (n + 1) e (.val v))
        (hop : evalUnOp op v = some v') :
        StepEval prog (n + 1) (.unop op e) (.val v')

    | unopAbort {n : Nat} {op : UnOp} {e : Expr} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.unop op e) res

    | binopVal {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {v₀ v₁ v' : Val}
        (he₀ : StepEval prog (n + 1) e₀ (.val v₀))
        (he₁ : StepEval prog (n + 1) e₁ (.val v₁))
        (hop : evalBinOp op v₀ v₁ = some v') :
        StepEval prog (n + 1) (.binop op e₀ e₁) (.val v')

    | binopAbortLeft {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {res : Result}
        (he₀ : StepEval prog (n + 1) e₀ res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.binop op e₀ e₁) res

    | binopAbortRight {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {v₀ : Val} {res : Result}
        (he₀ : StepEval prog (n + 1) e₀ (.val v₀))
        (he₁ : StepEval prog (n + 1) e₁ res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.binop op e₀ e₁) res

    | pairVal {n : Nat} {e₀ e₁ : Expr} {v₀ v₁ : Val}
        (he₀ : StepEval prog (n + 1) e₀ (.val v₀))
        (he₁ : StepEval prog (n + 1) e₁ (.val v₁)) :
        StepEval prog (n + 1) (.pair e₀ e₁) (.val (.pair v₀ v₁))

    | pairAbortLeft {n : Nat} {e₀ e₁ : Expr} {res : Result}
        (he₀ : StepEval prog (n + 1) e₀ res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.pair e₀ e₁) res

    | pairAbortRight {n : Nat} {e₀ e₁ : Expr} {v₀ : Val} {res : Result}
        (he₀ : StepEval prog (n + 1) e₀ (.val v₀))
        (he₁ : StepEval prog (n + 1) e₁ res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.pair e₀ e₁) res

    | fstVal {n : Nat} {e : Expr} {v₀ v₁ : Val}
        (he : StepEval prog (n + 1) e (.val (.pair v₀ v₁))) :
        StepEval prog (n + 1) (.fst e) (.val v₀)

    | fstAbort {n : Nat} {e : Expr} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.fst e) res

    | sndVal {n : Nat} {e : Expr} {v₀ v₁ : Val}
        (he : StepEval prog (n + 1) e (.val (.pair v₀ v₁))) :
        StepEval prog (n + 1) (.snd e) (.val v₁)

    | sndAbort {n : Nat} {e : Expr} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.snd e) res

    | inlVal {n : Nat} {e : Expr} {v : Val}
        (he : StepEval prog (n + 1) e (.val v)) :
        StepEval prog (n + 1) (.inl e) (.val (.inl v))

    | inlAbort {n : Nat} {e : Expr} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.inl e) res

    | inrVal {n : Nat} {e : Expr} {v : Val}
        (he : StepEval prog (n + 1) e (.val v)) :
        StepEval prog (n + 1) (.inr e) (.val (.inr v))

    | inrAbort {n : Nat} {e : Expr} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.inr e) res

    | matchInl {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {v : Val} {res : Result}
        (he : StepEval prog (n + 1) e (.val (.inl v)))
        (hbranch : StepEval prog (n + 1) (e₀.subst x₀ v) res) :
        StepEval prog (n + 1) (.matchSum e x₀ e₀ x₁ e₁) res

    | matchInr {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {v : Val} {res : Result}
        (he : StepEval prog (n + 1) e (.val (.inr v)))
        (hbranch : StepEval prog (n + 1) (e₁.subst x₁ v) res) :
        StepEval prog (n + 1) (.matchSum e x₀ e₀ x₁ e₁) res

    | matchAbort {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.matchSum e x₀ e₀ x₁ e₁) res

    | iteTrue {n : Nat} {ec et ee : Expr} {res : Result}
        (hc : StepEval prog (n + 1) ec (.val (.lit (.bool Bool.true))))
        (ht : StepEval prog (n + 1) et res) :
        StepEval prog (n + 1) (.ite ec et ee) res

    | iteFalse {n : Nat} {ec et ee : Expr} {res : Result}
        (hc : StepEval prog (n + 1) ec (.val (.lit (.bool Bool.false))))
        (he : StepEval prog (n + 1) ee res) :
        StepEval prog (n + 1) (.ite ec et ee) res

    | iteAbort {n : Nat} {ec et ee : Expr} {res : Result}
        (hc : StepEval prog (n + 1) ec res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.ite ec et ee) res

    | letVal {n : Nat} {x : Var} {e₁ e₂ : Expr} {v₁ : Val} {res : Result}
        (he₁ : StepEval prog (n + 1) e₁ (.val v₁))
        (he₂ : StepEval prog (n + 1) (e₂.subst x v₁) res) :
        StepEval prog (n + 1) (.letIn x e₁ e₂) res

    | letAbort {n : Nat} {x : Var} {e₁ e₂ : Expr} {res : Result}
        (he₁ : StepEval prog (n + 1) e₁ res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.letIn x e₁ e₂) res

    | appVal {n : Nat} {ef ea body : Expr} {x : Var} {va : Val} {res : Result}
        (hef : StepEval prog (n + 1) ef (.val (.lam x body)))
        (hea : StepEval prog (n + 1) ea (.val va))
        (hbody : StepEval prog n (body.subst x va) res) :
        StepEval prog (n + 1) (.app ef ea) res

    | appAbortFn {n : Nat} {ef ea : Expr} {res : Result}
        (hef : StepEval prog (n + 1) ef res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.app ef ea) res

    | appAbortArg {n : Nat} {ef ea : Expr} {vf : Val} {res : Result}
        (hef : StepEval prog (n + 1) ef (.val vf))
        (hea : StepEval prog (n + 1) ea res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.app ef ea) res

    | callVal {n : Nat} {fn : FunName} {args : List Expr} {fd : FunDecl} {vs : List Val} {res : Result}
        (hargs : StepEvalArgs prog (n + 1) args (.inr vs))
        (hfind : prog.findFun? fn = some fd)
        (hlen : fd.params.length = vs.length)
        (hbody : StepEval prog n (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) res) :
        StepEval prog (n + 1) (.call fn args) res

    | callAbortArgs {n : Nat} {fn : FunName} {args : List Expr} {res : Result}
        (hargs : StepEvalArgs prog (n + 1) args (.inl res)) :
        StepEval prog (n + 1) (.call fn args) res

    | loopBreak {n : Nat} {e_init e_body : Expr} {x_acc : Var} {v_init v_out : Val}
        (hinit : StepEval prog (n + 1) e_init (.val v_init))
        (hbody : StepEval prog (n + 1) (e_body.subst x_acc v_init) (.val (.inr v_out))) :
        StepEval prog (n + 1) (.loop e_init x_acc e_body) (.val v_out)

    | loopContinue {n : Nat} {e_init e_body : Expr} {x_acc : Var} {v_init v_next : Val} {res : Result}
        (hinit : StepEval prog (n + 1) e_init (.val v_init))
        (hbody : StepEval prog (n + 1) (e_body.subst x_acc v_init) (.val (.inl v_next)))
        (hrest : StepEval prog n (.loop (.val v_next) x_acc e_body) res) :
        StepEval prog (n + 1) (.loop e_init x_acc e_body) res

    | loopInitAbort {n : Nat} {e_init e_body : Expr} {x_acc : Var} {res : Result}
        (hinit : StepEval prog (n + 1) e_init res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.loop e_init x_acc e_body) res

    | loopBodyAbort {n : Nat} {e_init e_body : Expr} {x_acc : Var} {v_init : Val} {res : Result}
        (hinit : StepEval prog (n + 1) e_init (.val v_init))
        (hbody : StepEval prog (n + 1) (e_body.subst x_acc v_init) res)
        (habort : res.isAbort) :
        StepEval prog (n + 1) (.loop e_init x_acc e_body) res

  /-- Left-to-right argument list evaluation. -/
  inductive StepEvalArgs (prog : Prog) : Nat → List Expr → (Result ⊕ List Val) → Prop where
    | nil (n : Nat) :
        StepEvalArgs prog (n + 1) [] (.inr [])

    | consVal {n : Nat} {e : Expr} {es : List Expr} {v : Val} {vs : List Val}
        (he : StepEval prog (n + 1) e (.val v))
        (hes : StepEvalArgs prog (n + 1) es (.inr vs)) :
        StepEvalArgs prog (n + 1) (e :: es) (.inr (v :: vs))

    | consAbortHead {n : Nat} {e : Expr} {es : List Expr} {res : Result}
        (he : StepEval prog (n + 1) e res)
        (habort : res.isAbort) :
        StepEvalArgs prog (n + 1) (e :: es) (.inl res)

    | consAbortTail {n : Nat} {e : Expr} {es : List Expr} {v : Val} {res : Result}
        (he : StepEval prog (n + 1) e (.val v))
        (hes : StepEvalArgs prog (n + 1) es (.inl res)) :
        StepEvalArgs prog (n + 1) (e :: es) (.inl res)
end

/-! ## Computable Evaluator -/

mutual
  def eval (prog : Prog) (fuel : Nat) (n : Nat) (e : Expr) : Option Result :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match n with
      | 0 => some .div
      | n + 1 =>
        match e with
        | .val v => some (.val v)
        | .var _ => none
        | .lam x body => some (.val (.lam x body))
        | .panic => some .panic
        | .unop op e =>
          match eval prog fuel (n + 1) e with
          | some (.val v) => (evalUnOp op v).map .val
          | some .panic => some .panic
          | some .div => some .div
          | none => none
        | .binop op e₀ e₁ =>
          match eval prog fuel (n + 1) e₀ with
          | some (.val v₀) =>
            match eval prog fuel (n + 1) e₁ with
            | some (.val v₁) => (evalBinOp op v₀ v₁).map .val
            | some .panic => some .panic
            | some .div => some .div
            | none => none
          | some .panic => some .panic
          | some .div => some .div
          | none => none
        | .pair e₀ e₁ =>
          match eval prog fuel (n + 1) e₀ with
          | some (.val v₀) =>
            match eval prog fuel (n + 1) e₁ with
            | some (.val v₁) => some (.val (.pair v₀ v₁))
            | some .panic => some .panic
            | some .div => some .div
            | none => none
          | some .panic => some .panic
          | some .div => some .div
          | none => none
        | .fst e =>
          match eval prog fuel (n + 1) e with
          | some (.val (.pair v₀ _)) => some (.val v₀)
          | some .panic => some .panic
          | some .div => some .div
          | _ => none
        | .snd e =>
          match eval prog fuel (n + 1) e with
          | some (.val (.pair _ v₁)) => some (.val v₁)
          | some .panic => some .panic
          | some .div => some .div
          | _ => none
        | .inl e =>
          match eval prog fuel (n + 1) e with
          | some (.val v) => some (.val (.inl v))
          | some .panic => some .panic
          | some .div => some .div
          | none => none
        | .inr e =>
          match eval prog fuel (n + 1) e with
          | some (.val v) => some (.val (.inr v))
          | some .panic => some .panic
          | some .div => some .div
          | none => none
        | .matchSum e x₀ e₀ x₁ e₁ =>
          match eval prog fuel (n + 1) e with
          | some (.val (.inl v)) => eval prog fuel (n + 1) (e₀.subst x₀ v)
          | some (.val (.inr v)) => eval prog fuel (n + 1) (e₁.subst x₁ v)
          | some .panic => some .panic
          | some .div => some .div
          | _ => none
        | .ite ec et ee =>
          match eval prog fuel (n + 1) ec with
          | some (.val (.lit (.bool Bool.true))) => eval prog fuel (n + 1) et
          | some (.val (.lit (.bool Bool.false))) => eval prog fuel (n + 1) ee
          | some .panic => some .panic
          | some .div => some .div
          | _ => none
        | .letIn x e₁ e₂ =>
          match eval prog fuel (n + 1) e₁ with
          | some (.val v₁) => eval prog fuel (n + 1) (e₂.subst x v₁)
          | some .panic => some .panic
          | some .div => some .div
          | none => none
        | .app ef ea =>
          match eval prog fuel (n + 1) ef with
          | some (.val (.lam x body)) =>
            match eval prog fuel (n + 1) ea with
            | some (.val va) => eval prog fuel n (body.subst x va)
            | some .panic => some .panic
            | some .div => some .div
            | none => none
          | some .panic => some .panic
          | some .div => some .div
          | _ => none
        | .call fn args =>
          match evalArgs prog fuel (n + 1) args with
          | some (.inr vs) =>
            match prog.findFun? fn with
            | some fd =>
              if fd.params.length == vs.length then
                eval prog fuel n (fd.body.substMany ((fd.params.map Prod.fst).zip vs))
              else none
            | none => none
          | some (.inl res) => some res
          | none => none
        | .loop e_init x_acc e_body =>
          match eval prog fuel (n + 1) e_init with
          | some (.val v_init) =>
            match eval prog fuel (n + 1) (e_body.subst x_acc v_init) with
            | some (.val (.inr v_out)) => some (.val v_out)
            | some (.val (.inl v_next)) => eval prog fuel n (.loop (.val v_next) x_acc e_body)
            | some .panic => some .panic
            | some .div => some .div
            | _ => none
          | some .panic => some .panic
          | some .div => some .div
          | none => none

  def evalArgs (prog : Prog) (fuel : Nat) (n : Nat) (args : List Expr) : Option (Result ⊕ List Val) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match n with
      | 0 => some (.inl .div)
      | n + 1 =>
        match args with
        | [] => some (.inr [])
        | e :: es =>
          match eval prog fuel (n + 1) e with
          | some (.val v) =>
            match evalArgs prog fuel (n + 1) es with
            | some (.inr vs) => some (.inr (v :: vs))
            | some (.inl res) => some (.inl res)
            | none => none
          | some .panic => some (.inl .panic)
          | some .div => some (.inl .div)
          | none => none
end

/-- Run computable evaluation with default fuel. -/
def eval? (prog : Prog) (n : Nat) (e : Expr) (fuel : Nat := 500) : Option Result :=
  eval prog fuel n e

end LeanDev.HLLC
