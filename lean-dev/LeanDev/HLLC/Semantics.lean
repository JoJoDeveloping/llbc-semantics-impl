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

/-! ## Fuel Monotonicity -/

mutual
theorem StepEval.mono_fuel {prog : Prog} {n n' : Nat} {e : Expr} {res : Result}
    (hle : n ≤ n') (heval : StepEval prog n e res) (hne : res ≠ .div) :
    StepEval prog n' e res := by
  have hn0 : n ≠ 0 := by rintro rfl; cases heval; contradiction
  have hn'0 : n' ≠ 0 := by omega
  obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := Nat.exists_eq_succ_of_ne_zero hn'0
  match heval with
  | .zero _ => contradiction
  | .val _ v => exact .val m' v
  | .lam _ x body => exact .lam m' x body
  | .panic _ => exact .panic m'
  | .unopVal he hop =>
    exact .unopVal (StepEval.mono_fuel hle he nofun) hop
  | .unopAbort he habort =>
    exact .unopAbort (StepEval.mono_fuel hle he hne) habort
  | .binopVal he₀ he₁ hop =>
    exact .binopVal (StepEval.mono_fuel hle he₀ nofun) (StepEval.mono_fuel hle he₁ nofun) hop
  | .binopAbortLeft he₀ habort =>
    exact .binopAbortLeft (StepEval.mono_fuel hle he₀ hne) habort
  | .binopAbortRight he₀ he₁ habort =>
    exact .binopAbortRight (StepEval.mono_fuel hle he₀ nofun) (StepEval.mono_fuel hle he₁ hne) habort
  | .pairVal he₀ he₁ =>
    exact .pairVal (StepEval.mono_fuel hle he₀ nofun) (StepEval.mono_fuel hle he₁ nofun)
  | .pairAbortLeft he₀ habort =>
    exact .pairAbortLeft (StepEval.mono_fuel hle he₀ hne) habort
  | .pairAbortRight he₀ he₁ habort =>
    exact .pairAbortRight (StepEval.mono_fuel hle he₀ nofun) (StepEval.mono_fuel hle he₁ hne) habort
  | .fstVal he => exact .fstVal (StepEval.mono_fuel hle he nofun)
  | .fstAbort he habort => exact .fstAbort (StepEval.mono_fuel hle he hne) habort
  | .sndVal he => exact .sndVal (StepEval.mono_fuel hle he nofun)
  | .sndAbort he habort => exact .sndAbort (StepEval.mono_fuel hle he hne) habort
  | .inlVal he => exact .inlVal (StepEval.mono_fuel hle he nofun)
  | .inlAbort he habort => exact .inlAbort (StepEval.mono_fuel hle he hne) habort
  | .inrVal he => exact .inrVal (StepEval.mono_fuel hle he nofun)
  | .inrAbort he habort => exact .inrAbort (StepEval.mono_fuel hle he hne) habort
  | .matchInl he hbranch =>
    exact .matchInl (StepEval.mono_fuel hle he nofun) (StepEval.mono_fuel hle hbranch hne)
  | .matchInr he hbranch =>
    exact .matchInr (StepEval.mono_fuel hle he nofun) (StepEval.mono_fuel hle hbranch hne)
  | .matchAbort he habort => exact .matchAbort (StepEval.mono_fuel hle he hne) habort
  | .iteTrue hc ht =>
    exact .iteTrue (StepEval.mono_fuel hle hc nofun) (StepEval.mono_fuel hle ht hne)
  | .iteFalse hc he =>
    exact .iteFalse (StepEval.mono_fuel hle hc nofun) (StepEval.mono_fuel hle he hne)
  | .iteAbort hc habort => exact .iteAbort (StepEval.mono_fuel hle hc hne) habort
  | .letVal he₁ he₂ =>
    exact .letVal (StepEval.mono_fuel hle he₁ nofun) (StepEval.mono_fuel hle he₂ hne)
  | .letAbort he₁ habort => exact .letAbort (StepEval.mono_fuel hle he₁ hne) habort
  | .appVal (n := m) hef hea hbody =>
    have hm : m ≤ m' := by omega
    exact .appVal (StepEval.mono_fuel hle hef nofun) (StepEval.mono_fuel hle hea nofun)
                  (StepEval.mono_fuel hm hbody hne)
  | .appAbortFn hef habort => exact .appAbortFn (StepEval.mono_fuel hle hef hne) habort
  | .appAbortArg hef hea habort =>
    exact .appAbortArg (StepEval.mono_fuel hle hef nofun) (StepEval.mono_fuel hle hea hne) habort
  | .callVal (n := m) hargs hfind hlen hbody =>
    have hm : m ≤ m' := by omega
    exact .callVal (StepEvalArgs.mono_fuel hle hargs nofun) hfind hlen (StepEval.mono_fuel hm hbody hne)
  | .callAbortArgs hargs =>
    exact .callAbortArgs (StepEvalArgs.mono_fuel hle hargs (by intro h; cases h; exact hne rfl))
  | .loopBreak hinit hbody =>
    exact .loopBreak (StepEval.mono_fuel hle hinit nofun) (StepEval.mono_fuel hle hbody nofun)
  | .loopContinue (n := m) hinit hbody hrest =>
    have hm : m ≤ m' := by omega
    exact .loopContinue (StepEval.mono_fuel hle hinit nofun) (StepEval.mono_fuel hle hbody nofun)
                        (StepEval.mono_fuel hm hrest hne)
  | .loopInitAbort hinit habort => exact .loopInitAbort (StepEval.mono_fuel hle hinit hne) habort
  | .loopBodyAbort hinit hbody habort =>
    exact .loopBodyAbort (StepEval.mono_fuel hle hinit nofun) (StepEval.mono_fuel hle hbody hne) habort

theorem StepEvalArgs.mono_fuel {prog : Prog} {n n' : Nat} {es : List Expr} {res : Result ⊕ List Val}
    (hle : n ≤ n') (heval : StepEvalArgs prog n es res) (hne : res ≠ .inl .div) :
    StepEvalArgs prog n' es res := by
  have hn0 : n ≠ 0 := by rintro rfl; cases heval
  have hn'0 : n' ≠ 0 := by omega
  obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := Nat.exists_eq_succ_of_ne_zero hn'0
  match heval with
  | .nil _ => exact .nil m'
  | .consVal he hes =>
    exact .consVal (StepEval.mono_fuel hle he nofun) (StepEvalArgs.mono_fuel hle hes nofun)
  | .consAbortHead he habort =>
    exact .consAbortHead (StepEval.mono_fuel hle he (by intro h; subst h; exact hne rfl)) habort
  | .consAbortTail he hes =>
    exact .consAbortTail (StepEval.mono_fuel hle he nofun) (StepEvalArgs.mono_fuel hle hes hne)
end

/-! ## Program Weakening -/

mutual
theorem StepEval.prog_weaken {prog₁ prog₂ : Prog} {n : Nat} {e : Expr} {res : Result}
    (hsub : ∀ fn fd, prog₁.findFun? fn = some fd → prog₂.findFun? fn = some fd)
    (h : StepEval prog₁ n e res) :
    StepEval prog₂ n e res :=
  match h with
  | .zero e => .zero e
  | .val n v => .val n v
  | .lam n x body => .lam n x body
  | .panic n => .panic n
  | .unopVal he hop => .unopVal (he.prog_weaken hsub) hop
  | .unopAbort he habort => .unopAbort (he.prog_weaken hsub) habort
  | .binopVal he₀ he₁ hop => .binopVal (he₀.prog_weaken hsub) (he₁.prog_weaken hsub) hop
  | .binopAbortLeft he₀ habort => .binopAbortLeft (he₀.prog_weaken hsub) habort
  | .binopAbortRight he₀ he₁ habort =>
    .binopAbortRight (he₀.prog_weaken hsub) (he₁.prog_weaken hsub) habort
  | .pairVal he₀ he₁ => .pairVal (he₀.prog_weaken hsub) (he₁.prog_weaken hsub)
  | .pairAbortLeft he₀ habort => .pairAbortLeft (he₀.prog_weaken hsub) habort
  | .pairAbortRight he₀ he₁ habort =>
    .pairAbortRight (he₀.prog_weaken hsub) (he₁.prog_weaken hsub) habort
  | .fstVal he => .fstVal (he.prog_weaken hsub)
  | .fstAbort he habort => .fstAbort (he.prog_weaken hsub) habort
  | .sndVal he => .sndVal (he.prog_weaken hsub)
  | .sndAbort he habort => .sndAbort (he.prog_weaken hsub) habort
  | .inlVal he => .inlVal (he.prog_weaken hsub)
  | .inlAbort he habort => .inlAbort (he.prog_weaken hsub) habort
  | .inrVal he => .inrVal (he.prog_weaken hsub)
  | .inrAbort he habort => .inrAbort (he.prog_weaken hsub) habort
  | .matchInl he hbranch => .matchInl (he.prog_weaken hsub) (hbranch.prog_weaken hsub)
  | .matchInr he hbranch => .matchInr (he.prog_weaken hsub) (hbranch.prog_weaken hsub)
  | .matchAbort he habort => .matchAbort (he.prog_weaken hsub) habort
  | .iteTrue hc ht => .iteTrue (hc.prog_weaken hsub) (ht.prog_weaken hsub)
  | .iteFalse hc he => .iteFalse (hc.prog_weaken hsub) (he.prog_weaken hsub)
  | .iteAbort hc habort => .iteAbort (hc.prog_weaken hsub) habort
  | .letVal he₁ he₂ => .letVal (he₁.prog_weaken hsub) (he₂.prog_weaken hsub)
  | .letAbort he₁ habort => .letAbort (he₁.prog_weaken hsub) habort
  | .appVal hef hea hbody =>
    .appVal (hef.prog_weaken hsub) (hea.prog_weaken hsub) (hbody.prog_weaken hsub)
  | .appAbortFn hef habort => .appAbortFn (hef.prog_weaken hsub) habort
  | .appAbortArg hef hea habort => .appAbortArg (hef.prog_weaken hsub) (hea.prog_weaken hsub) habort
  | .callVal hargs hfind hlen hbody =>
    .callVal (hargs.prog_weaken hsub) (hsub _ _ hfind) hlen (hbody.prog_weaken hsub)
  | .callAbortArgs hargs => .callAbortArgs (hargs.prog_weaken hsub)
  | .loopBreak hinit hbody => .loopBreak (hinit.prog_weaken hsub) (hbody.prog_weaken hsub)
  | .loopContinue hinit hbody hrest =>
    .loopContinue (hinit.prog_weaken hsub) (hbody.prog_weaken hsub) (hrest.prog_weaken hsub)
  | .loopInitAbort hinit habort => .loopInitAbort (hinit.prog_weaken hsub) habort
  | .loopBodyAbort hinit hbody habort =>
    .loopBodyAbort (hinit.prog_weaken hsub) (hbody.prog_weaken hsub) habort

theorem StepEvalArgs.prog_weaken {prog₁ prog₂ : Prog} {n : Nat} {es : List Expr}
    {res : Result ⊕ List Val}
    (hsub : ∀ fn fd, prog₁.findFun? fn = some fd → prog₂.findFun? fn = some fd)
    (h : StepEvalArgs prog₁ n es res) :
    StepEvalArgs prog₂ n es res :=
  match h with
  | .nil n => .nil n
  | .consVal he hes => .consVal (he.prog_weaken hsub) (hes.prog_weaken hsub)
  | .consAbortHead he habort => .consAbortHead (he.prog_weaken hsub) habort
  | .consAbortTail he hes => .consAbortTail (he.prog_weaken hsub) (hes.prog_weaken hsub)
end

theorem StepEval.prog_weaken_empty {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (h : StepEval [] n e res) : StepEval prog n e res :=
  h.prog_weaken (by intro _ _ hfind; simp [Prog.findFun?] at hfind)

end LeanDev.HLLC
