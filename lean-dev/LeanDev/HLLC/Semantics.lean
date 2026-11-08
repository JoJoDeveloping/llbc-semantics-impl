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
          | some (.val vf) =>
            match eval prog fuel (n + 1) ea with
            | some (.val va) =>
              match vf with
              | .lam x body => eval prog fuel n (body.subst x va)
              | _ => none
            | some .panic => some .panic
            | some .div => some .div
            | none => none
          | some .panic => some .panic
          | some .div => some .div
          | none => none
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

/-! ## Soundness of Computable Evaluator -/

theorem stepEvalArgs_of_evalArgs_step (prog : Prog) (fuel : Nat)
    (ih_eval : ∀ n e res, eval prog fuel n e = some res → StepEval prog n e res)
    (ih_args : ∀ n es res, evalArgs prog fuel (n + 1) es = some res → StepEvalArgs prog (n + 1) es res)
    (n : Nat) (es : List Expr) (res : Result ⊕ List Val)
    (h : evalArgs prog (fuel + 1) (n + 1) es = some res) :
    StepEvalArgs prog (n + 1) es res := by
  cases es with
  | nil =>
    dsimp [evalArgs] at h; cases h; exact .nil n
  | cons e es =>
    dsimp [evalArgs] at h
    split at h <;> try contradiction
    · rename_i v h1
      split at h <;> try contradiction
      · rename_i vs h2; cases h; exact .consVal (ih_eval _ _ _ h1) (ih_args _ _ _ h2)
      · rename_i res' h2; cases h; exact .consAbortTail (ih_eval _ _ _ h1) (ih_args _ _ _ h2)
    · rename_i h1; cases h; exact .consAbortHead (ih_eval _ _ _ h1) trivial
    · rename_i h1; cases h; exact .consAbortHead (ih_eval _ _ _ h1) trivial

theorem stepEval_app_of_eval (prog : Prog) (fuel m : Nat) (ef ea : Expr) (res : Result)
    (ih : ∀ n e res, eval prog fuel n e = some res → StepEval prog n e res)
    (h : eval prog (fuel + 1) (m + 1) (.app ef ea) = some res) :
    StepEval prog (m + 1) (.app ef ea) res := by
  dsimp [eval] at h
  split at h <;> try contradiction
  · rename_i vf hf
    split at h <;> try contradiction
    · rename_i va ha
      split at h <;> try contradiction
      rename_i x body hvf
      exact .appVal (ih _ _ _ hf) (ih _ _ _ ha) (ih _ _ _ h)
    · rename_i ha; cases h; exact .appAbortArg (ih _ _ _ hf) (ih _ _ _ ha) trivial
    · rename_i ha; cases h; exact .appAbortArg (ih _ _ _ hf) (ih _ _ _ ha) trivial
  · rename_i hf; cases h; exact .appAbortFn (ih _ _ _ hf) trivial
  · rename_i hf; cases h; exact .appAbortFn (ih _ _ _ hf) trivial

theorem stepEval_call_of_eval (prog : Prog) (fuel m : Nat) (fn : LeanDev.LLBC.FunName) (args : List Expr) (res : Result)
    (ih_eval : ∀ n e res, eval prog fuel n e = some res → StepEval prog n e res)
    (ih_args : ∀ n es res, evalArgs prog fuel (n + 1) es = some res → StepEvalArgs prog (n + 1) es res)
    (h : eval prog (fuel + 1) (m + 1) (.call fn args) = some res) :
    StepEval prog (m + 1) (.call fn args) res := by
  dsimp [eval] at h
  split at h <;> try contradiction
  · rename_i vs hargs
    split at h <;> try contradiction
    rename_i fd hfind
    split at h <;> try contradiction
    rename_i hlen
    have hlen' : fd.params.length = vs.length := by simpa using hlen
    exact .callVal (ih_args _ _ _ hargs) hfind hlen' (ih_eval _ _ _ h)
  · rename_i res' hargs; cases h; exact .callAbortArgs (ih_args _ _ _ hargs)

theorem stepEval_loop_of_eval (prog : Prog) (fuel m : Nat) (e_init : Expr) (x_acc : LeanDev.LLBC.Var) (e_body : Expr) (res : Result)
    (ih : ∀ n e res, eval prog fuel n e = some res → StepEval prog n e res)
    (h : eval prog (fuel + 1) (m + 1) (.loop e_init x_acc e_body) = some res) :
    StepEval prog (m + 1) (.loop e_init x_acc e_body) res := by
  dsimp [eval] at h
  split at h <;> try contradiction
  · rename_i v_init hinit
    split at h <;> try contradiction
    · rename_i v_out hbody; cases h; exact .loopBreak (ih _ _ _ hinit) (ih _ _ _ hbody)
    · rename_i v_next hbody
      exact .loopContinue (ih _ _ _ hinit) (ih _ _ _ hbody) (ih _ _ _ h)
    · rename_i hbody; cases h; exact .loopBodyAbort (ih _ _ _ hinit) (ih _ _ _ hbody) trivial
    · rename_i hbody; cases h; exact .loopBodyAbort (ih _ _ _ hinit) (ih _ _ _ hbody) trivial
  · rename_i hinit; cases h; exact .loopInitAbort (ih _ _ _ hinit) trivial
  · rename_i hinit; cases h; exact .loopInitAbort (ih _ _ _ hinit) trivial

theorem stepEval_of_eval_step (prog : Prog) (fuel : Nat)
    (ih_eval : ∀ n e res, eval prog fuel n e = some res → StepEval prog n e res)
    (ih_args : ∀ n es res, evalArgs prog fuel (n + 1) es = some res → StepEvalArgs prog (n + 1) es res)
    (n : Nat) (e : Expr) (res : Result)
    (h : eval prog (fuel + 1) n e = some res) :
    StepEval prog n e res := by
  cases n with
  | zero => dsimp [eval] at h; cases h; exact .zero e
  | succ m =>
    cases e with
    | val v => dsimp [eval] at h; cases h; exact .val m v
    | var _ => dsimp [eval] at h; contradiction
    | lam x body => dsimp [eval] at h; cases h; exact .lam m x body
    | panic => dsimp [eval] at h; cases h; exact .panic m
    | unop op e =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v h1
        cases hop : evalUnOp op v with
        | none => simp [hop] at h
        | some v' => simp [hop] at h; cases h; exact .unopVal (ih_eval _ _ _ h1) hop
      · rename_i h1; cases h; exact .unopAbort (ih_eval _ _ _ h1) trivial
      · rename_i h1; cases h; exact .unopAbort (ih_eval _ _ _ h1) trivial
    | binop op e₀ e₁ =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v₀ h0; split at h <;> try contradiction
        · rename_i v₁ h1
          cases hop : evalBinOp op v₀ v₁ with
          | none => simp [hop] at h
          | some v' => simp [hop] at h; cases h; exact .binopVal (ih_eval _ _ _ h0) (ih_eval _ _ _ h1) hop
        · rename_i h1; cases h; exact .binopAbortRight (ih_eval _ _ _ h0) (ih_eval _ _ _ h1) trivial
        · rename_i h1; cases h; exact .binopAbortRight (ih_eval _ _ _ h0) (ih_eval _ _ _ h1) trivial
      · rename_i h0; cases h; exact .binopAbortLeft (ih_eval _ _ _ h0) trivial
      · rename_i h0; cases h; exact .binopAbortLeft (ih_eval _ _ _ h0) trivial
    | pair e₀ e₁ =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v₀ h0; split at h <;> try contradiction
        · rename_i v₁ h1; cases h; exact .pairVal (ih_eval _ _ _ h0) (ih_eval _ _ _ h1)
        · rename_i h1; cases h; exact .pairAbortRight (ih_eval _ _ _ h0) (ih_eval _ _ _ h1) trivial
        · rename_i h1; cases h; exact .pairAbortRight (ih_eval _ _ _ h0) (ih_eval _ _ _ h1) trivial
      · rename_i h0; cases h; exact .pairAbortLeft (ih_eval _ _ _ h0) trivial
      · rename_i h0; cases h; exact .pairAbortLeft (ih_eval _ _ _ h0) trivial
    | fst e =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v₀ v₁ he; cases h; exact .fstVal (ih_eval _ _ _ he)
      · rename_i he; cases h; exact .fstAbort (ih_eval _ _ _ he) trivial
      · rename_i he; cases h; exact .fstAbort (ih_eval _ _ _ he) trivial
    | snd e =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v₀ v₁ he; cases h; exact .sndVal (ih_eval _ _ _ he)
      · rename_i he; cases h; exact .sndAbort (ih_eval _ _ _ he) trivial
      · rename_i he; cases h; exact .sndAbort (ih_eval _ _ _ he) trivial
    | inl e =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v he; cases h; exact .inlVal (ih_eval _ _ _ he)
      · rename_i he; cases h; exact .inlAbort (ih_eval _ _ _ he) trivial
      · rename_i he; cases h; exact .inlAbort (ih_eval _ _ _ he) trivial
    | inr e =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v he; cases h; exact .inrVal (ih_eval _ _ _ he)
      · rename_i he; cases h; exact .inrAbort (ih_eval _ _ _ he) trivial
      · rename_i he; cases h; exact .inrAbort (ih_eval _ _ _ he) trivial
    | matchSum e x₀ e₀ x₁ e₁ =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v he; exact .matchInl (ih_eval _ _ _ he) (ih_eval _ _ _ h)
      · rename_i v he; exact .matchInr (ih_eval _ _ _ he) (ih_eval _ _ _ h)
      · rename_i he; cases h; exact .matchAbort (ih_eval _ _ _ he) trivial
      · rename_i he; cases h; exact .matchAbort (ih_eval _ _ _ he) trivial
    | ite ec et ee =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i hc; exact .iteTrue (ih_eval _ _ _ hc) (ih_eval _ _ _ h)
      · rename_i hc; exact .iteFalse (ih_eval _ _ _ hc) (ih_eval _ _ _ h)
      · rename_i hc; cases h; exact .iteAbort (ih_eval _ _ _ hc) trivial
      · rename_i hc; cases h; exact .iteAbort (ih_eval _ _ _ hc) trivial
    | letIn x e₁ e₂ =>
      dsimp [eval] at h; split at h <;> try contradiction
      · rename_i v₁ he₁; exact .letVal (ih_eval _ _ _ he₁) (ih_eval _ _ _ h)
      · rename_i he₁; cases h; exact .letAbort (ih_eval _ _ _ he₁) trivial
      · rename_i he₁; cases h; exact .letAbort (ih_eval _ _ _ he₁) trivial
    | app ef ea => exact stepEval_app_of_eval prog fuel m ef ea res ih_eval h
    | call fn args => exact stepEval_call_of_eval prog fuel m fn args res ih_eval ih_args h
    | loop e_init x_acc e_body => exact stepEval_loop_of_eval prog fuel m e_init x_acc e_body res ih_eval h

theorem stepEval_and_stepEvalArgs_of_eval (prog : Prog) (fuel : Nat) :
    (∀ n e res, eval prog fuel n e = some res → StepEval prog n e res) ∧
    (∀ n es res, evalArgs prog fuel (n + 1) es = some res → StepEvalArgs prog (n + 1) es res) := by
  induction fuel with
  | zero =>
    constructor
    · intro n e res h; dsimp [eval] at h; contradiction
    · intro n es res h; dsimp [evalArgs] at h; contradiction
  | succ fuel ih =>
    constructor
    · intro n e res h; exact stepEval_of_eval_step prog fuel ih.1 ih.2 n e res h
    · intro n es res h; exact stepEvalArgs_of_evalArgs_step prog fuel ih.1 ih.2 n es res h

theorem stepEval_of_eval {prog : Prog} {fuel n : Nat} {e : Expr} {res : Result}
    (h : eval prog fuel n e = some res) : StepEval prog n e res :=
  (stepEval_and_stepEvalArgs_of_eval prog fuel).1 n e res h

theorem stepEvalArgs_of_evalArgs {prog : Prog} {fuel n : Nat} {es : List Expr} {res : Result ⊕ List Val}
    (h : evalArgs prog fuel (n + 1) es = some res) : StepEvalArgs prog (n + 1) es res :=
  (stepEval_and_stepEvalArgs_of_eval prog fuel).2 n es res h

theorem stepEvalArgs_of_evalArgs' {prog : Prog} {fuel n : Nat} {es : List Expr} {res : Result ⊕ List Val}
    (hn : n ≠ 0) (h : evalArgs prog fuel n es = some res) : StepEvalArgs prog n es res := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact stepEvalArgs_of_evalArgs h

/-! ## Fuel Monotonicity of Computable Evaluator -/

theorem evalArgs_mono_step (prog : Prog) (fuel fuel'' n : Nat) (es : List Expr) (res : Result ⊕ List Val)
    (hle : fuel ≤ fuel'')
    (ih_eval : ∀ fuel' n e res, fuel ≤ fuel' → eval prog fuel n e = some res → eval prog fuel' n e = some res)
    (ih_args : ∀ fuel' n es res, fuel ≤ fuel' → evalArgs prog fuel n es = some res → evalArgs prog fuel' n es = some res)
    (h : evalArgs prog (fuel + 1) n es = some res) :
    evalArgs prog (fuel'' + 1) n es = some res := by
  dsimp [evalArgs] at h ⊢
  split at h <;> try { rw [h]; rfl }
  · rename_i h0; cases h; rfl
  · rename_i m
    split at h <;> try { rw [h]; rfl }
    · rename_i hnil; cases h; rfl
    · rename_i e es'
      split at h <;> try contradiction
      · rename_i v he
        have he' := ih_eval fuel'' _ _ _ hle he; rw [he']
        split at h <;> try contradiction
        · rename_i vs hes; have hes' := ih_args fuel'' _ _ _ hle hes; rw [hes']; exact h
        · rename_i res' hes; have hes' := ih_args fuel'' _ _ _ hle hes; rw [hes']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h

theorem eval_app_mono (prog : Prog) (fuel fuel'' m : Nat) (ef ea : Expr) (res : Result)
    (hle : fuel ≤ fuel'')
    (ih : ∀ fuel' n e res, fuel ≤ fuel' → eval prog fuel n e = some res → eval prog fuel' n e = some res)
    (h : eval prog (fuel + 1) (m + 1) (.app ef ea) = some res) :
    eval prog (fuel'' + 1) (m + 1) (.app ef ea) = some res := by
  dsimp [eval] at h ⊢
  split at h <;> try contradiction
  · rename_i vf hf
    have hf' := ih fuel'' _ _ _ hle hf; rw [hf']; dsimp
    split at h <;> try contradiction
    · rename_i va ha; have ha' := ih fuel'' _ _ _ hle ha; rw [ha']; dsimp
      split at h <;> try contradiction
      rename_i x body hvf
      have h' := ih fuel'' _ _ _ hle h; exact h'
    · rename_i ha; have ha' := ih fuel'' _ _ _ hle ha; rw [ha']; exact h
    · rename_i ha; have ha' := ih fuel'' _ _ _ hle ha; rw [ha']; exact h
  · rename_i hf; have hf' := ih fuel'' _ _ _ hle hf; rw [hf']; exact h
  · rename_i hf; have hf' := ih fuel'' _ _ _ hle hf; rw [hf']; exact h

theorem eval_call_mono (prog : Prog) (fuel fuel'' m : Nat) (fn : LeanDev.LLBC.FunName) (args : List Expr) (res : Result)
    (hle : fuel ≤ fuel'')
    (ih_eval : ∀ fuel' n e res, fuel ≤ fuel' → eval prog fuel n e = some res → eval prog fuel' n e = some res)
    (ih_args : ∀ fuel' n es res, fuel ≤ fuel' → evalArgs prog fuel n es = some res → evalArgs prog fuel' n es = some res)
    (h : eval prog (fuel + 1) (m + 1) (.call fn args) = some res) :
    eval prog (fuel'' + 1) (m + 1) (.call fn args) = some res := by
  dsimp [eval] at h ⊢
  split at h <;> try contradiction
  · rename_i vs hargs
    have hargs' := ih_args fuel'' _ _ _ hle hargs; rw [hargs']
    split at h <;> try contradiction
    rename_i fd hfind
    split at h <;> try contradiction
    rename_i hlen
    dsimp
    rw [hlen]
    have h' := ih_eval fuel'' _ _ _ hle h; exact h'
  · rename_i res' hargs; have hargs' := ih_args fuel'' _ _ _ hle hargs; rw [hargs']; exact h

theorem eval_loop_mono (prog : Prog) (fuel fuel'' m : Nat) (e_init : Expr) (x_acc : LeanDev.LLBC.Var) (e_body : Expr) (res : Result)
    (hle : fuel ≤ fuel'')
    (ih : ∀ fuel' n e res, fuel ≤ fuel' → eval prog fuel n e = some res → eval prog fuel' n e = some res)
    (h : eval prog (fuel + 1) (m + 1) (.loop e_init x_acc e_body) = some res) :
    eval prog (fuel'' + 1) (m + 1) (.loop e_init x_acc e_body) = some res := by
  dsimp [eval] at h ⊢
  split at h <;> try contradiction
  · rename_i v_init hinit
    have hinit' := ih fuel'' _ _ _ hle hinit; rw [hinit']; dsimp
    split at h <;> try contradiction
    · rename_i v_out hbody; have hbody' := ih fuel'' _ _ _ hle hbody; rw [hbody']; exact h
    · rename_i v_next hbody; have hbody' := ih fuel'' _ _ _ hle hbody; rw [hbody']; dsimp
      have h' := ih fuel'' _ _ _ hle h; exact h'
    · rename_i hbody; have hbody' := ih fuel'' _ _ _ hle hbody; rw [hbody']; exact h
    · rename_i hbody; have hbody' := ih fuel'' _ _ _ hle hbody; rw [hbody']; exact h
  · rename_i hinit; have hinit' := ih fuel'' _ _ _ hle hinit; rw [hinit']; exact h
  · rename_i hinit; have hinit' := ih fuel'' _ _ _ hle hinit; rw [hinit']; exact h

theorem eval_mono_step (prog : Prog) (fuel fuel'' : Nat) (hle : fuel ≤ fuel'')
    (ih_eval : ∀ fuel' n e res, fuel ≤ fuel' → eval prog fuel n e = some res → eval prog fuel' n e = some res)
    (ih_args : ∀ fuel' n es res, fuel ≤ fuel' → evalArgs prog fuel n es = some res → evalArgs prog fuel' n es = some res)
    (n : Nat) (e : Expr) (res : Result)
    (h : eval prog (fuel + 1) n e = some res) :
    eval prog (fuel'' + 1) n e = some res := by
  cases n with
  | zero => exact h
  | succ m =>
    cases e with
    | val _ | lam _ _ | panic => exact h
    | var _ => dsimp [eval] at h; contradiction
    | unop op e =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
    | binop op e₀ e₁ =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v₀ h0; have h0' := ih_eval fuel'' _ _ _ hle h0; rw [h0']
        split at h <;> try contradiction
        · rename_i v₁ h1; have h1' := ih_eval fuel'' _ _ _ hle h1; rw [h1']; exact h
        · rename_i h1; have h1' := ih_eval fuel'' _ _ _ hle h1; rw [h1']; exact h
        · rename_i h1; have h1' := ih_eval fuel'' _ _ _ hle h1; rw [h1']; exact h
      · rename_i h0; have h0' := ih_eval fuel'' _ _ _ hle h0; rw [h0']; exact h
      · rename_i h0; have h0' := ih_eval fuel'' _ _ _ hle h0; rw [h0']; exact h
    | pair e₀ e₁ =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v₀ h0; have h0' := ih_eval fuel'' _ _ _ hle h0; rw [h0']
        split at h <;> try contradiction
        · rename_i v₁ h1; have h1' := ih_eval fuel'' _ _ _ hle h1; rw [h1']; exact h
        · rename_i h1; have h1' := ih_eval fuel'' _ _ _ hle h1; rw [h1']; exact h
        · rename_i h1; have h1' := ih_eval fuel'' _ _ _ hle h1; rw [h1']; exact h
      · rename_i h0; have h0' := ih_eval fuel'' _ _ _ hle h0; rw [h0']; exact h
      · rename_i h0; have h0' := ih_eval fuel'' _ _ _ hle h0; rw [h0']; exact h
    | fst e =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v₀ v₁ he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
    | snd e =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v₀ v₁ he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
    | inl e =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
    | inr e =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
    | matchSum e x₀ e₀ x₁ e₁ =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; dsimp; exact ih_eval fuel'' _ _ _ hle h
      · rename_i v he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; dsimp; exact ih_eval fuel'' _ _ _ hle h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
      · rename_i he; have he' := ih_eval fuel'' _ _ _ hle he; rw [he']; exact h
    | ite ec et ee =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i hc; have hc' := ih_eval fuel'' _ _ _ hle hc; rw [hc']; dsimp; exact ih_eval fuel'' _ _ _ hle h
      · rename_i hc; have hc' := ih_eval fuel'' _ _ _ hle hc; rw [hc']; dsimp; exact ih_eval fuel'' _ _ _ hle h
      · rename_i hc; have hc' := ih_eval fuel'' _ _ _ hle hc; rw [hc']; exact h
      · rename_i hc; have hc' := ih_eval fuel'' _ _ _ hle hc; rw [hc']; exact h
    | letIn x e₁ e₂ =>
      dsimp [eval] at h ⊢; split at h <;> try contradiction
      · rename_i v₁ he₁; have he₁' := ih_eval fuel'' _ _ _ hle he₁; rw [he₁']; dsimp; exact ih_eval fuel'' _ _ _ hle h
      · rename_i he₁; have he₁' := ih_eval fuel'' _ _ _ hle he₁; rw [he₁']; exact h
      · rename_i he₁; have he₁' := ih_eval fuel'' _ _ _ hle he₁; rw [he₁']; exact h
    | app ef ea => exact eval_app_mono prog fuel fuel'' m ef ea res hle ih_eval h
    | call fn args => exact eval_call_mono prog fuel fuel'' m fn args res hle ih_eval ih_args h
    | loop e_init x_acc e_body => exact eval_loop_mono prog fuel fuel'' m e_init x_acc e_body res hle ih_eval h

theorem eval_and_evalArgs_mono_fuel (prog : Prog) (fuel : Nat) :
    (∀ fuel' n e res, fuel ≤ fuel' → eval prog fuel n e = some res → eval prog fuel' n e = some res) ∧
    (∀ fuel' n es res, fuel ≤ fuel' → evalArgs prog fuel n es = some res → evalArgs prog fuel' n es = some res) := by
  induction fuel with
  | zero =>
    constructor
    · intro fuel' n e res _ h; dsimp [eval] at h; contradiction
    · intro fuel' n es res _ h; dsimp [evalArgs] at h; contradiction
  | succ fuel ih =>
    constructor
    · intro fuel' n e res hle h
      obtain ⟨fuel'', rfl⟩ : ∃ fuel'', fuel' = fuel'' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hle' : fuel ≤ fuel'' := by omega
      exact eval_mono_step prog fuel fuel'' hle' ih.1 ih.2 n e res h
    · intro fuel' n es res hle h
      obtain ⟨fuel'', rfl⟩ : ∃ fuel'', fuel' = fuel'' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hle' : fuel ≤ fuel'' := by omega
      exact evalArgs_mono_step prog fuel fuel'' n es res hle' ih.1 ih.2 h

theorem eval_mono_fuel {prog : Prog} {fuel fuel' n : Nat} {e : Expr} {res : Result}
    (hle : fuel ≤ fuel') (h : eval prog fuel n e = some res) :
    eval prog fuel' n e = some res :=
  (eval_and_evalArgs_mono_fuel prog fuel).1 fuel' n e res hle h

theorem evalArgs_mono_fuel {prog : Prog} {fuel fuel' n : Nat} {es : List Expr} {res : Result ⊕ List Val}
    (hle : fuel ≤ fuel') (h : evalArgs prog fuel n es = some res) :
    evalArgs prog fuel' n es = some res :=
  (eval_and_evalArgs_mono_fuel prog fuel).2 fuel' n es res hle h

/-! ## Completeness of Computable Evaluator -/

theorem exists_eval_unopVal {prog : Prog} {n : Nat} {op : UnOp} {e : Expr} {v v' : Val}
    (hop : evalUnOp op v = some v') (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val v)) :
    ∃ fuel, eval prog fuel (n + 1) (.unop op e) = some (.val v') := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]; dsimp; rw [hop]; rfl

theorem exists_eval_unopAbort {prog : Prog} {n : Nat} {op : UnOp} {e : Expr} {res : Result}
    (habort : res.isAbort) (ih : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.unop op e) = some res := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_fstVal {prog : Prog} {n : Nat} {e : Expr} {v₀ v₁ : Val}
    (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val (.pair v₀ v₁))) :
    ∃ fuel, eval prog fuel (n + 1) (.fst e) = some (.val v₀) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]

theorem exists_eval_fstAbort {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (habort : res.isAbort) (ih : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.fst e) = some res := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_sndVal {prog : Prog} {n : Nat} {e : Expr} {v₀ v₁ : Val}
    (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val (.pair v₀ v₁))) :
    ∃ fuel, eval prog fuel (n + 1) (.snd e) = some (.val v₁) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]

theorem exists_eval_sndAbort {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (habort : res.isAbort) (ih : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.snd e) = some res := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_inlVal {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val v)) :
    ∃ fuel, eval prog fuel (n + 1) (.inl e) = some (.val (.inl v)) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]

theorem exists_eval_inlAbort {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (habort : res.isAbort) (ih : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.inl e) = some res := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_inrVal {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val v)) :
    ∃ fuel, eval prog fuel (n + 1) (.inr e) = some (.val (.inr v)) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]

theorem exists_eval_inrAbort {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (habort : res.isAbort) (ih : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.inr e) = some res := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_binopVal {prog : Prog} {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {v₀ v₁ v' : Val}
    (hop : evalBinOp op v₀ v₁ = some v')
    (ih₀ : ∃ fuel, eval prog fuel (n + 1) e₀ = some (.val v₀))
    (ih₁ : ∃ fuel, eval prog fuel (n + 1) e₁ = some (.val v₁)) :
    ∃ fuel, eval prog fuel (n + 1) (.binop op e₀ e₁) = some (.val v') := by
  obtain ⟨f₀, h₀⟩ := ih₀
  obtain ⟨f₁, h₁⟩ := ih₁
  let f := max f₀ f₁
  refine ⟨f + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f₀ f₁) h₀]
  rw [eval_mono_fuel (Nat.le_max_right f₀ f₁) h₁]
  dsimp; rw [hop]; rfl

theorem exists_eval_binopAbortLeft {prog : Prog} {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {res : Result}
    (habort : res.isAbort) (ih₀ : ∃ fuel, eval prog fuel (n + 1) e₀ = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.binop op e₀ e₁) = some res := by
  obtain ⟨f₀, h₀⟩ := ih₀
  refine ⟨f₀ + 1, ?_⟩
  dsimp [eval]; rw [h₀]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_binopAbortRight {prog : Prog} {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {v₀ : Val} {res : Result}
    (habort : res.isAbort)
    (ih₀ : ∃ fuel, eval prog fuel (n + 1) e₀ = some (.val v₀))
    (ih₁ : ∃ fuel, eval prog fuel (n + 1) e₁ = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.binop op e₀ e₁) = some res := by
  obtain ⟨f₀, h₀⟩ := ih₀
  obtain ⟨f₁, h₁⟩ := ih₁
  let f := max f₀ f₁
  refine ⟨f + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f₀ f₁) h₀]
  rw [eval_mono_fuel (Nat.le_max_right f₀ f₁) h₁]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_pairVal {prog : Prog} {n : Nat} {e₀ e₁ : Expr} {v₀ v₁ : Val}
    (ih₀ : ∃ fuel, eval prog fuel (n + 1) e₀ = some (.val v₀))
    (ih₁ : ∃ fuel, eval prog fuel (n + 1) e₁ = some (.val v₁)) :
    ∃ fuel, eval prog fuel (n + 1) (.pair e₀ e₁) = some (.val (.pair v₀ v₁)) := by
  obtain ⟨f₀, h₀⟩ := ih₀
  obtain ⟨f₁, h₁⟩ := ih₁
  let f := max f₀ f₁
  refine ⟨f + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f₀ f₁) h₀]
  rw [eval_mono_fuel (Nat.le_max_right f₀ f₁) h₁]

theorem exists_eval_pairAbortLeft {prog : Prog} {n : Nat} {e₀ e₁ : Expr} {res : Result}
    (habort : res.isAbort) (ih₀ : ∃ fuel, eval prog fuel (n + 1) e₀ = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.pair e₀ e₁) = some res := by
  obtain ⟨f₀, h₀⟩ := ih₀
  refine ⟨f₀ + 1, ?_⟩
  dsimp [eval]; rw [h₀]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_pairAbortRight {prog : Prog} {n : Nat} {e₀ e₁ : Expr} {v₀ : Val} {res : Result}
    (habort : res.isAbort)
    (ih₀ : ∃ fuel, eval prog fuel (n + 1) e₀ = some (.val v₀))
    (ih₁ : ∃ fuel, eval prog fuel (n + 1) e₁ = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.pair e₀ e₁) = some res := by
  obtain ⟨f₀, h₀⟩ := ih₀
  obtain ⟨f₁, h₁⟩ := ih₁
  let f := max f₀ f₁
  refine ⟨f + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f₀ f₁) h₀]
  rw [eval_mono_fuel (Nat.le_max_right f₀ f₁) h₁]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_matchInl {prog : Prog} {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {v : Val} {res : Result}
    (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val (.inl v)))
    (ih_branch : ∃ fuel, eval prog fuel (n + 1) (e₀.subst x₀ v) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.matchSum e x₀ e₀ x₁ e₁) = some res := by
  obtain ⟨f, hf⟩ := ih
  obtain ⟨fb, hfb⟩ := ih_branch
  let f' := max f fb
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f fb) hf]
  dsimp
  exact eval_mono_fuel (Nat.le_max_right f fb) hfb

theorem exists_eval_matchInr {prog : Prog} {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {v : Val} {res : Result}
    (ih : ∃ fuel, eval prog fuel (n + 1) e = some (.val (.inr v)))
    (ih_branch : ∃ fuel, eval prog fuel (n + 1) (e₁.subst x₁ v) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.matchSum e x₀ e₀ x₁ e₁) = some res := by
  obtain ⟨f, hf⟩ := ih
  obtain ⟨fb, hfb⟩ := ih_branch
  let f' := max f fb
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f fb) hf]
  dsimp
  exact eval_mono_fuel (Nat.le_max_right f fb) hfb

theorem exists_eval_matchAbort {prog : Prog} {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {res : Result}
    (habort : res.isAbort) (ih : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.matchSum e x₀ e₀ x₁ e₁) = some res := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨f + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_iteTrue {prog : Prog} {n : Nat} {ec et ee : Expr} {res : Result}
    (ihc : ∃ fuel, eval prog fuel (n + 1) ec = some (.val (.lit (.bool Bool.true))))
    (iht : ∃ fuel, eval prog fuel (n + 1) et = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.ite ec et ee) = some res := by
  obtain ⟨fc, hfc⟩ := ihc
  obtain ⟨ft, hft⟩ := iht
  let f' := max fc ft
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left fc ft) hfc]
  dsimp
  exact eval_mono_fuel (Nat.le_max_right fc ft) hft

theorem exists_eval_iteFalse {prog : Prog} {n : Nat} {ec et ee : Expr} {res : Result}
    (ihc : ∃ fuel, eval prog fuel (n + 1) ec = some (.val (.lit (.bool Bool.false))))
    (ihe : ∃ fuel, eval prog fuel (n + 1) ee = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.ite ec et ee) = some res := by
  obtain ⟨fc, hfc⟩ := ihc
  obtain ⟨fe, hfe⟩ := ihe
  let f' := max fc fe
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left fc fe) hfc]
  dsimp
  exact eval_mono_fuel (Nat.le_max_right fc fe) hfe

theorem exists_eval_iteAbort {prog : Prog} {n : Nat} {ec et ee : Expr} {res : Result}
    (habort : res.isAbort) (ihc : ∃ fuel, eval prog fuel (n + 1) ec = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.ite ec et ee) = some res := by
  obtain ⟨fc, hfc⟩ := ihc
  refine ⟨fc + 1, ?_⟩
  dsimp [eval]; rw [hfc]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_letVal {prog : Prog} {n : Nat} {x : Var} {e₁ e₂ : Expr} {v₁ : Val} {res : Result}
    (ih₁ : ∃ fuel, eval prog fuel (n + 1) e₁ = some (.val v₁))
    (ih₂ : ∃ fuel, eval prog fuel (n + 1) (e₂.subst x v₁) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.letIn x e₁ e₂) = some res := by
  obtain ⟨f₁, h₁⟩ := ih₁
  obtain ⟨f₂, h₂⟩ := ih₂
  let f' := max f₁ f₂
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left f₁ f₂) h₁]
  dsimp
  exact eval_mono_fuel (Nat.le_max_right f₁ f₂) h₂

theorem exists_eval_letAbort {prog : Prog} {n : Nat} {x : Var} {e₁ e₂ : Expr} {res : Result}
    (habort : res.isAbort) (ih₁ : ∃ fuel, eval prog fuel (n + 1) e₁ = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.letIn x e₁ e₂) = some res := by
  obtain ⟨f₁, h₁⟩ := ih₁
  refine ⟨f₁ + 1, ?_⟩
  dsimp [eval]; rw [h₁]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_appVal {prog : Prog} {n : Nat} {ef ea body : Expr} {x : Var} {va : Val} {res : Result}
    (ihf : ∃ fuel, eval prog fuel (n + 1) ef = some (.val (.lam x body)))
    (iha : ∃ fuel, eval prog fuel (n + 1) ea = some (.val va))
    (ihb : ∃ fuel, eval prog fuel n (body.subst x va) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.app ef ea) = some res := by
  obtain ⟨ff, hf⟩ := ihf
  obtain ⟨fa, ha⟩ := iha
  obtain ⟨fb, hb⟩ := ihb
  let f' := max (max ff fa) fb
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (by omega) hf]
  dsimp
  rw [eval_mono_fuel (by omega) ha]
  dsimp
  exact eval_mono_fuel (by omega) hb

theorem exists_eval_appAbortFn {prog : Prog} {n : Nat} {ef ea : Expr} {res : Result}
    (habort : res.isAbort) (ihf : ∃ fuel, eval prog fuel (n + 1) ef = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.app ef ea) = some res := by
  obtain ⟨ff, hf⟩ := ihf
  refine ⟨ff + 1, ?_⟩
  dsimp [eval]; rw [hf]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_appAbortArg {prog : Prog} {n : Nat} {ef ea : Expr} {vf : Val} {res : Result}
    (habort : res.isAbort)
    (ihf : ∃ fuel, eval prog fuel (n + 1) ef = some (.val vf))
    (iha : ∃ fuel, eval prog fuel (n + 1) ea = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.app ef ea) = some res := by
  obtain ⟨ff, hf⟩ := ihf
  obtain ⟨fa, ha⟩ := iha
  let f' := max ff fa
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left ff fa) hf]
  dsimp
  rw [eval_mono_fuel (Nat.le_max_right ff fa) ha]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_callVal {prog : Prog} {n : Nat} {fn : FunName} {args : List Expr}
    {fd : FunDecl} {vs : List Val} {res : Result}
    (hfind : prog.findFun? fn = some fd)
    (hlen : fd.params.length = vs.length)
    (ihargs : ∃ fuel, evalArgs prog fuel (n + 1) args = some (.inr vs))
    (ihbody : ∃ fuel, eval prog fuel n (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.call fn args) = some res := by
  obtain ⟨fa, ha⟩ := ihargs
  obtain ⟨fb, hb⟩ := ihbody
  let f' := max fa fb
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [evalArgs_mono_fuel (Nat.le_max_left fa fb) ha]
  dsimp; rw [hfind]; dsimp
  have hlen' : (fd.params.length == vs.length) = true := by simp [hlen]
  rw [hlen']; dsimp
  exact eval_mono_fuel (Nat.le_max_right fa fb) hb

theorem exists_eval_callAbortArgs {prog : Prog} {n : Nat} {fn : FunName} {args : List Expr} {res : Result}
    (ihargs : ∃ fuel, evalArgs prog fuel (n + 1) args = some (.inl res)) :
    ∃ fuel, eval prog fuel (n + 1) (.call fn args) = some res := by
  obtain ⟨fa, ha⟩ := ihargs
  refine ⟨fa + 1, ?_⟩
  dsimp [eval]; rw [ha]

theorem exists_eval_loopBreak {prog : Prog} {n : Nat} {e_init e_body : Expr} {x_acc : Var} {v_init v_out : Val}
    (ihinit : ∃ fuel, eval prog fuel (n + 1) e_init = some (.val v_init))
    (ihbody : ∃ fuel, eval prog fuel (n + 1) (e_body.subst x_acc v_init) = some (.val (.inr v_out))) :
    ∃ fuel, eval prog fuel (n + 1) (.loop e_init x_acc e_body) = some (.val v_out) := by
  obtain ⟨fi, hi⟩ := ihinit
  obtain ⟨fb, hb⟩ := ihbody
  let f' := max fi fb
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left fi fb) hi]
  dsimp
  rw [eval_mono_fuel (Nat.le_max_right fi fb) hb]

theorem exists_eval_loopContinue {prog : Prog} {n : Nat} {e_init e_body : Expr} {x_acc : Var}
    {v_init v_next : Val} {res : Result}
    (ihinit : ∃ fuel, eval prog fuel (n + 1) e_init = some (.val v_init))
    (ihbody : ∃ fuel, eval prog fuel (n + 1) (e_body.subst x_acc v_init) = some (.val (.inl v_next)))
    (ihrest : ∃ fuel, eval prog fuel n (.loop (.val v_next) x_acc e_body) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.loop e_init x_acc e_body) = some res := by
  obtain ⟨fi, hi⟩ := ihinit
  obtain ⟨fb, hb⟩ := ihbody
  obtain ⟨fr, hr⟩ := ihrest
  let f' := max (max fi fb) fr
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (by omega) hi]
  dsimp
  rw [eval_mono_fuel (by omega) hb]
  dsimp
  exact eval_mono_fuel (by omega) hr

theorem exists_eval_loopInitAbort {prog : Prog} {n : Nat} {e_init e_body : Expr} {x_acc : Var} {res : Result}
    (habort : res.isAbort) (ihinit : ∃ fuel, eval prog fuel (n + 1) e_init = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.loop e_init x_acc e_body) = some res := by
  obtain ⟨fi, hi⟩ := ihinit
  refine ⟨fi + 1, ?_⟩
  dsimp [eval]; rw [hi]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_eval_loopBodyAbort {prog : Prog} {n : Nat} {e_init e_body : Expr} {x_acc : Var}
    {v_init : Val} {res : Result} (habort : res.isAbort)
    (ihinit : ∃ fuel, eval prog fuel (n + 1) e_init = some (.val v_init))
    (ihbody : ∃ fuel, eval prog fuel (n + 1) (e_body.subst x_acc v_init) = some res) :
    ∃ fuel, eval prog fuel (n + 1) (.loop e_init x_acc e_body) = some res := by
  obtain ⟨fi, hi⟩ := ihinit
  obtain ⟨fb, hb⟩ := ihbody
  let f' := max fi fb
  refine ⟨f' + 1, ?_⟩
  dsimp [eval]
  rw [eval_mono_fuel (Nat.le_max_left fi fb) hi]
  dsimp
  rw [eval_mono_fuel (Nat.le_max_right fi fb) hb]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_evalArgs_consVal {prog : Prog} {n : Nat} {e : Expr} {es : List Expr} {v : Val} {vs : List Val}
    (ihe : ∃ fuel, eval prog fuel (n + 1) e = some (.val v))
    (ihes : ∃ fuel, evalArgs prog fuel (n + 1) es = some (.inr vs)) :
    ∃ fuel, evalArgs prog fuel (n + 1) (e :: es) = some (.inr (v :: vs)) := by
  obtain ⟨fe, he⟩ := ihe
  obtain ⟨fes, hes⟩ := ihes
  let f' := max fe fes
  refine ⟨f' + 1, ?_⟩
  dsimp [evalArgs]
  rw [eval_mono_fuel (Nat.le_max_left fe fes) he]
  dsimp
  rw [evalArgs_mono_fuel (Nat.le_max_right fe fes) hes]

theorem exists_evalArgs_consAbortHead {prog : Prog} {n : Nat} {e : Expr} {es : List Expr} {res : Result}
    (habort : res.isAbort) (ihe : ∃ fuel, eval prog fuel (n + 1) e = some res) :
    ∃ fuel, evalArgs prog fuel (n + 1) (e :: es) = some (.inl res) := by
  obtain ⟨fe, he⟩ := ihe
  refine ⟨fe + 1, ?_⟩
  dsimp [evalArgs]; rw [he]
  cases res with
  | val _ => cases habort
  | panic => rfl
  | div => rfl

theorem exists_evalArgs_consAbortTail {prog : Prog} {n : Nat} {e : Expr} {es : List Expr} {v : Val} {res : Result}
    (ihe : ∃ fuel, eval prog fuel (n + 1) e = some (.val v))
    (ihes : ∃ fuel, evalArgs prog fuel (n + 1) es = some (.inl res)) :
    ∃ fuel, evalArgs prog fuel (n + 1) (e :: es) = some (.inl res) := by
  obtain ⟨fe, he⟩ := ihe
  obtain ⟨fes, hes⟩ := ihes
  let f' := max fe fes
  refine ⟨f' + 1, ?_⟩
  dsimp [evalArgs]
  rw [eval_mono_fuel (Nat.le_max_left fe fes) he]
  dsimp
  rw [evalArgs_mono_fuel (Nat.le_max_right fe fes) hes]

mutual
theorem exists_eval_of_stepEval {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (heval : StepEval prog n e res) : ∃ fuel, eval prog fuel n e = some res := by
  match heval with
  | .zero e => exact ⟨1, rfl⟩
  | .val n v => exact ⟨1, rfl⟩
  | .lam n x body => exact ⟨1, rfl⟩
  | .panic n => exact ⟨1, rfl⟩
  | .unopVal he hop => exact exists_eval_unopVal hop (exists_eval_of_stepEval he)
  | .unopAbort he habort => exact exists_eval_unopAbort habort (exists_eval_of_stepEval he)
  | .binopVal he₀ he₁ hop => exact exists_eval_binopVal hop (exists_eval_of_stepEval he₀) (exists_eval_of_stepEval he₁)
  | .binopAbortLeft he₀ habort => exact exists_eval_binopAbortLeft habort (exists_eval_of_stepEval he₀)
  | .binopAbortRight he₀ he₁ habort => exact exists_eval_binopAbortRight habort (exists_eval_of_stepEval he₀) (exists_eval_of_stepEval he₁)
  | .pairVal he₀ he₁ => exact exists_eval_pairVal (exists_eval_of_stepEval he₀) (exists_eval_of_stepEval he₁)
  | .pairAbortLeft he₀ habort => exact exists_eval_pairAbortLeft habort (exists_eval_of_stepEval he₀)
  | .pairAbortRight he₀ he₁ habort => exact exists_eval_pairAbortRight habort (exists_eval_of_stepEval he₀) (exists_eval_of_stepEval he₁)
  | .fstVal he => exact exists_eval_fstVal (exists_eval_of_stepEval he)
  | .fstAbort he habort => exact exists_eval_fstAbort habort (exists_eval_of_stepEval he)
  | .sndVal he => exact exists_eval_sndVal (exists_eval_of_stepEval he)
  | .sndAbort he habort => exact exists_eval_sndAbort habort (exists_eval_of_stepEval he)
  | .inlVal he => exact exists_eval_inlVal (exists_eval_of_stepEval he)
  | .inlAbort he habort => exact exists_eval_inlAbort habort (exists_eval_of_stepEval he)
  | .inrVal he => exact exists_eval_inrVal (exists_eval_of_stepEval he)
  | .inrAbort he habort => exact exists_eval_inrAbort habort (exists_eval_of_stepEval he)
  | .matchInl he hbranch => exact exists_eval_matchInl (exists_eval_of_stepEval he) (exists_eval_of_stepEval hbranch)
  | .matchInr he hbranch => exact exists_eval_matchInr (exists_eval_of_stepEval he) (exists_eval_of_stepEval hbranch)
  | .matchAbort he habort => exact exists_eval_matchAbort habort (exists_eval_of_stepEval he)
  | .iteTrue hc ht => exact exists_eval_iteTrue (exists_eval_of_stepEval hc) (exists_eval_of_stepEval ht)
  | .iteFalse hc he => exact exists_eval_iteFalse (exists_eval_of_stepEval hc) (exists_eval_of_stepEval he)
  | .iteAbort hc habort => exact exists_eval_iteAbort habort (exists_eval_of_stepEval hc)
  | .letVal he₁ he₂ => exact exists_eval_letVal (exists_eval_of_stepEval he₁) (exists_eval_of_stepEval he₂)
  | .letAbort he₁ habort => exact exists_eval_letAbort habort (exists_eval_of_stepEval he₁)
  | .appVal hef hea hbody => exact exists_eval_appVal (exists_eval_of_stepEval hef) (exists_eval_of_stepEval hea) (exists_eval_of_stepEval hbody)
  | .appAbortFn hef habort => exact exists_eval_appAbortFn habort (exists_eval_of_stepEval hef)
  | .appAbortArg hef hea habort => exact exists_eval_appAbortArg habort (exists_eval_of_stepEval hef) (exists_eval_of_stepEval hea)
  | .callVal hargs hfind hlen hbody => exact exists_eval_callVal hfind hlen (exists_evalArgs_of_stepEvalArgs hargs) (exists_eval_of_stepEval hbody)
  | .callAbortArgs hargs => exact exists_eval_callAbortArgs (exists_evalArgs_of_stepEvalArgs hargs)
  | .loopBreak hinit hbody => exact exists_eval_loopBreak (exists_eval_of_stepEval hinit) (exists_eval_of_stepEval hbody)
  | .loopContinue hinit hbody hrest => exact exists_eval_loopContinue (exists_eval_of_stepEval hinit) (exists_eval_of_stepEval hbody) (exists_eval_of_stepEval hrest)
  | .loopInitAbort hinit habort => exact exists_eval_loopInitAbort habort (exists_eval_of_stepEval hinit)
  | .loopBodyAbort hinit hbody habort => exact exists_eval_loopBodyAbort habort (exists_eval_of_stepEval hinit) (exists_eval_of_stepEval hbody)

theorem exists_evalArgs_of_stepEvalArgs {prog : Prog} {k : Nat} {es : List Expr} {res : Result ⊕ List Val}
    (heval : StepEvalArgs prog k es res) : ∃ fuel, evalArgs prog fuel k es = some res := by
  match heval with
  | .nil n => exact ⟨1, rfl⟩
  | .consVal he hes => exact exists_evalArgs_consVal (exists_eval_of_stepEval he) (exists_evalArgs_of_stepEvalArgs hes)
  | .consAbortHead he habort => exact exists_evalArgs_consAbortHead habort (exists_eval_of_stepEval he)
  | .consAbortTail he hes => exact exists_evalArgs_consAbortTail (exists_eval_of_stepEval he) (exists_evalArgs_of_stepEvalArgs hes)
end

theorem eval_iff_stepEval {prog : Prog} {n : Nat} {e : Expr} {res : Result} :
    (∃ fuel, eval prog fuel n e = some res) ↔ StepEval prog n e res :=
  ⟨fun ⟨_, h⟩ => stepEval_of_eval h, exists_eval_of_stepEval⟩

end LeanDev.HLLC
