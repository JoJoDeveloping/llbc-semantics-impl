import LeanDev.HLLC.Simplifier
import LeanDev.HLLC.Semantics
import LeanDev.HLLC.Determinism
import LeanDev.HLLC.Simplifier.Typing

namespace LeanDev.HLLC
open LeanDev.LLBC (Var UnOp BinOp)

/-! # Semantic Evaluation Preservation for the HLLC Simplifier -/

/-- Two HLLC expressions are semantically equivalent under program `prog` at step-index `n`
if they evaluate to the same result with sufficient fuel. -/
def SemEquiv (prog : Prog) (n : Nat) (e e' : Expr) : Prop :=
  ∀ res, (∃ fuel, eval prog fuel n e = some res) ↔ (∃ fuel, eval prog fuel n e' = some res)

theorem SemEquiv.refl (prog : Prog) (n : Nat) (e : Expr) : SemEquiv prog n e e :=
  fun _ => Iff.rfl

theorem SemEquiv.symm {prog : Prog} {n : Nat} {e e' : Expr} (h : SemEquiv prog n e e') :
    SemEquiv prog n e' e :=
  fun res => (h res).symm

theorem SemEquiv.trans {prog : Prog} {n : Nat} {e₁ e₂ e₃ : Expr}
    (h₁ : SemEquiv prog n e₁ e₂) (h₂ : SemEquiv prog n e₂ e₃) :
    SemEquiv prog n e₁ e₃ :=
  fun res => (h₁ res).trans (h₂ res)

/-- Semantic equivalence expressed via big-step `StepEval`. -/
theorem SemEquiv.stepEval_iff {prog : Prog} {n : Nat} {e e' : Expr} (h : SemEquiv prog n e e')
    {res : Result} :
    StepEval prog n e res ↔ StepEval prog n e' res := by
  rw [← eval_iff_stepEval, ← eval_iff_stepEval]
  exact h res

theorem SemEquiv.of_stepEval {prog : Prog} {n : Nat} {e e' : Expr}
    (h : ∀ res, StepEval prog n e res ↔ StepEval prog n e' res) :
    SemEquiv prog n e e' := by
  intro res
  rw [eval_iff_stepEval, eval_iff_stepEval]
  exact h res

/-! ## Evaluation of Variables -/

@[simp]
theorem eval_var_none {prog : Prog} {fuel n : Nat} {y : Var} :
    eval prog fuel (n + 1) (.var y) = none := by
  cases fuel with
  | zero => rfl
  | succ f => rfl

theorem not_stepEval_var {prog : Prog} {n : Nat} {y : Var} {res : Result} :
    ¬ StepEval prog (n + 1) (.var y) res := by
  intro h
  have ⟨f, hf⟩ := exists_eval_of_stepEval h
  rw [eval_var_none] at hf
  contradiction

/-! ## Value / Variable Substitution Semantic Lemma -/

theorem stepEval_val_inv {prog : Prog} {n : Nat} {v : Val} {res : Result}
    (h : StepEval prog (n + 1) (.val v) res) : res = .val v := by
  cases h
  rfl

/-- Evaluating a `letIn` with a `.val v` RHS is equivalent to evaluating the substituted body. -/
theorem semEquiv_letIn_val (prog : Prog) (n : Nat) (x : Var) (v : Val) (e₂ : Expr) :
    SemEquiv prog (n + 1) (.letIn x (.val v) e₂) (e₂.subst x v) := by
  apply SemEquiv.of_stepEval
  intro res
  constructor
  · intro h
    cases h with
    | letVal he₁ he₂ =>
      have := stepEval_val_inv he₁
      cases this
      exact he₂
    | letAbort he₁ habort =>
      have := stepEval_val_inv he₁
      subst this
      cases habort
  · intro h
    exact .letVal (.val n v) h

/-- Simple expressions are pure and never evaluate to `.panic`. -/
theorem not_stepEval_isSimple_panic {prog : Prog} {n : Nat} {s : Expr}
    (hs : s.isSimple = true) (heval : StepEval prog n s .panic) : False := by
  cases n with
  | zero => cases heval
  | succ m =>
    match s with
    | .val _ => cases heval
    | .var _ => exact not_stepEval_var heval
    | .lam _ _ => cases heval
    | .pair e₀ e₁ =>
      simp only [Expr.isSimple, Bool.and_eq_true] at hs
      cases heval with
      | pairAbortLeft he₀ _ => exact not_stepEval_isSimple_panic hs.1 he₀
      | pairAbortRight _ he₁ _ => exact not_stepEval_isSimple_panic hs.2 he₁
    | .unop _ _ | .binop _ _ _ | .fst _ | .snd _ | .inl _ | .inr _
    | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
    | .call _ _ | .loop _ _ _ | .panic =>
      simp [Expr.isSimple] at hs

/-! ## Beta Reduction Semantic Lemma -/

theorem stepEval_lam_inv {prog : Prog} {n : Nat} {x : Var} {body : Expr} {res : Result}
    (h : StepEval prog (n + 1) (.lam x body) res) : res = .val (.lam x body) := by
  cases h
  rfl

/-- Beta reduction: evaluating an application of `.lam x body` to a value `.val va`
    at step index `n + 1` is equivalent to evaluating `body.subst x va` at step index `n`. -/
theorem stepEval_app_lam_val {prog : Prog} {n : Nat} {x : Var} {body : Expr} {va : Val} {res : Result} :
    StepEval prog (n + 1) (.app (.lam x body) (.val va)) res ↔
    StepEval prog n (body.subst x va) res := by
  constructor
  · intro h
    cases h with
    | appVal hef hea hbody =>
      have hf := stepEval_lam_inv hef
      have ha := stepEval_val_inv hea
      cases hf; cases ha
      exact hbody
    | appAbortFn hef habort =>
      have hf := stepEval_lam_inv hef
      subst hf; cases habort
    | appAbortArg _ hea habort =>
      have ha := stepEval_val_inv hea
      subst ha; cases habort
  · intro h
    exact .appVal (.lam n x body) (.val n va) h

/-- Beta reduction with an evaluating argument: when `ea` evaluates to `va`,
    `.app (.lam x body) ea` evaluates to `res` at step index `n + 1` iff
    `body.subst x va` evaluates to `res` at step index `n`. -/
theorem stepEval_app_lam {prog : Prog} {n : Nat} {x : Var} {body ea : Expr} {va : Val}
    (hea : StepEval prog (n + 1) ea (.val va)) {res : Result} :
    StepEval prog (n + 1) (.app (.lam x body) ea) res ↔
    StepEval prog n (body.subst x va) res := by
  constructor
  · intro h
    cases h with
    | appVal hef hea' hbody =>
      have hf := stepEval_lam_inv hef
      cases hf
      have hdet := StepEval.deterministic hea hea'
      cases hdet
      exact hbody
    | appAbortFn hef habort =>
      have hf := stepEval_lam_inv hef
      subst hf; cases habort
    | appAbortArg _ hea' habort =>
      have hdet := StepEval.deterministic hea hea'
      subst hdet; cases habort
  · intro h
    exact .appVal (.lam n x body) hea h

/-- Beta reduction in terms of `eval`. -/
theorem eval_app_lam_val {prog : Prog} {n : Nat} {x : Var} {body : Expr} {va : Val} {res : Result} :
    (∃ fuel, eval prog fuel (n + 1) (.app (.lam x body) (.val va)) = some res) ↔
    (∃ fuel, eval prog fuel n (body.subst x va) = some res) := by
  rw [eval_iff_stepEval, eval_iff_stepEval]
  exact stepEval_app_lam_val

/-! ## Helper Lemmas for Identity and Constant Lambdas -/

@[simp]
theorem subst_var_same (x : Var) (v : Val) : (.var x : Expr).subst x v = .val v := by
  simp [Expr.subst]

@[simp]
theorem subst_val (x : Var) (v w : Val) : (.val w : Expr).subst x v = .val w := by
  simp [Expr.subst]

/-- Application of identity lambda `(\x => x) ea` evaluates to `va` when `ea` evaluates to `va`. -/
theorem stepEval_app_lam_id {prog : Prog} {m : Nat} {x : Var} {ea : Expr} {va : Val}
    (hea : StepEval prog (m + 2) ea (.val va)) :
    StepEval prog (m + 2) (.app (.lam x (.var x)) ea) (.val va) := by
  have hbody : StepEval prog (m + 1) ((.var x : Expr).subst x va) (.val va) := by
    rw [subst_var_same]
    exact .val m va
  exact .appVal (.lam (m + 1) x (.var x)) hea hbody

/-- Application of constant lambda `(\x => v) ea` evaluates to `v` when `ea` evaluates to `va`. -/
theorem stepEval_app_lam_const {prog : Prog} {m : Nat} {x : Var} {v : Val} {ea : Expr} {va : Val}
    (hea : StepEval prog (m + 2) ea (.val va)) :
    StepEval prog (m + 2) (.app (.lam x (.val v)) ea) (.val v) := by
  have hbody : StepEval prog (m + 1) ((.val v : Expr).subst x va) (.val v) := by
    rw [subst_val]
    exact .val m v
  exact .appVal (.lam (m + 1) x (.val v)) hea hbody

/-! ## Syntactic Parallel Reduction (`CongrExpr`, `SimExpr`, `SimVal`, `SimArgs`) -/

mutual
  /-- Pure structural congruence relating expressions identical except for `SimVal`-related values. -/
  inductive CongrExpr : Expr → Expr → Prop where
    | val {v₁ v₂ : Val} : SimVal v₁ v₂ → CongrExpr (.val v₁) (.val v₂)
    | var (x : Var) : CongrExpr (.var x) (.var x)
    | panic : CongrExpr .panic .panic
    | unop (op : UnOp) {e₁ e₂ : Expr} : CongrExpr e₁ e₂ → CongrExpr (.unop op e₁) (.unop op e₂)
    | binop (op : BinOp) {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        CongrExpr e₁₀ e₂₀ → CongrExpr e₁₁ e₂₁ → CongrExpr (.binop op e₁₀ e₁₁) (.binop op e₂₀ e₂₁)
    | pair {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        CongrExpr e₁₀ e₂₀ → CongrExpr e₁₁ e₂₁ → CongrExpr (.pair e₁₀ e₁₁) (.pair e₂₀ e₂₁)
    | fst {e₁ e₂ : Expr} : CongrExpr e₁ e₂ → CongrExpr (.fst e₁) (.fst e₂)
    | snd {e₁ e₂ : Expr} : CongrExpr e₁ e₂ → CongrExpr (.snd e₁) (.snd e₂)
    | inl {e₁ e₂ : Expr} : CongrExpr e₁ e₂ → CongrExpr (.inl e₁) (.inl e₂)
    | inr {e₁ e₂ : Expr} : CongrExpr e₁ e₂ → CongrExpr (.inr e₁) (.inr e₂)
    | matchSum {e₁ e₂ e₁₀ e₂₀ e₁₁ e₂₁ : Expr} {x₀ x₁ : Var} :
        CongrExpr e₁ e₂ → CongrExpr e₁₀ e₂₀ → CongrExpr e₁₁ e₂₁ →
        CongrExpr (.matchSum e₁ x₀ e₁₀ x₁ e₁₁) (.matchSum e₂ x₀ e₂₀ x₁ e₂₁)
    | ite {ec₁ ec₂ et₁ et₂ ee₁ ee₂ : Expr} :
        CongrExpr ec₁ ec₂ → CongrExpr et₁ et₂ → CongrExpr ee₁ ee₂ →
        CongrExpr (.ite ec₁ et₁ ee₁) (.ite ec₂ et₂ ee₂)
    | letIn (x : Var) {e₁₀ e₂₀ e₁₁ e₂₁ : Expr} :
        CongrExpr e₁₀ e₂₀ → CongrExpr e₁₁ e₂₁ → CongrExpr (.letIn x e₁₀ e₁₁) (.letIn x e₂₀ e₂₁)
    | lam (x : Var) {b₁ b₂ : Expr} :
        CongrExpr b₁ b₂ → CongrExpr (.lam x b₁) (.lam x b₂)
    | app {ef₁ ef₂ ea₁ ea₂ : Expr} :
        CongrExpr ef₁ ef₂ → CongrExpr ea₁ ea₂ → CongrExpr (.app ef₁ ea₁) (.app ef₂ ea₂)
    | call (fn : LeanDev.LLBC.FunName) {args₁ args₂ : List Expr} :
        CongrArgs args₁ args₂ → CongrExpr (.call fn args₁) (.call fn args₂)
    | loop {ei₁ ei₂ eb₁ eb₂ : Expr} (x : Var) :
        CongrExpr ei₁ ei₂ → CongrExpr eb₁ eb₂ → CongrExpr (.loop ei₁ x eb₁) (.loop ei₂ x eb₂)

  inductive CongrArgs : List Expr → List Expr → Prop where
    | nil : CongrArgs [] []
    | cons {e₁ e₂ : Expr} {es₁ es₂ : List Expr} :
        CongrExpr e₁ e₂ → CongrArgs es₁ es₂ → CongrArgs (e₁ :: es₁) (e₂ :: es₂)

  /-- Parallel reduction indexed by enclosing binders `bound : List Var`. -/
  inductive SimExpr : List Var → Expr → Expr → Prop where
    | val {bound} {v₁ v₂ : Val} : SimVal v₁ v₂ → SimExpr bound (.val v₁) (.val v₂)
    | var {bound} (x : Var) : SimExpr bound (.var x) (.var x)
    | panic {bound} : SimExpr bound .panic .panic
    | unop {bound} (op : UnOp) {e₁ e₂ : Expr} :
        SimExpr bound e₁ e₂ → SimExpr bound (.unop op e₁) (.unop op e₂)
    | binop {bound} (op : BinOp) {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        SimExpr bound e₁₀ e₂₀ → SimExpr bound e₁₁ e₂₁ →
        SimExpr bound (.binop op e₁₀ e₁₁) (.binop op e₂₀ e₂₁)
    | pair {bound} {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        SimExpr bound e₁₀ e₂₀ → SimExpr bound e₁₁ e₂₁ →
        SimExpr bound (.pair e₁₀ e₁₁) (.pair e₂₀ e₂₁)
    | fst {bound} {e₁ e₂ : Expr} : SimExpr bound e₁ e₂ → SimExpr bound (.fst e₁) (.fst e₂)
    | snd {bound} {e₁ e₂ : Expr} : SimExpr bound e₁ e₂ → SimExpr bound (.snd e₁) (.snd e₂)
    | inl {bound} {e₁ e₂ : Expr} : SimExpr bound e₁ e₂ → SimExpr bound (.inl e₁) (.inl e₂)
    | inr {bound} {e₁ e₂ : Expr} : SimExpr bound e₁ e₂ → SimExpr bound (.inr e₁) (.inr e₂)
    | matchSum {bound} {e₁ e₂ e₁₀ e₂₀ e₁₁ e₂₁ : Expr} {x₀ x₁ : Var} :
        SimExpr bound e₁ e₂ → SimExpr (x₀ :: bound) e₁₀ e₂₀ → SimExpr (x₁ :: bound) e₁₁ e₂₁ →
        SimExpr bound (.matchSum e₁ x₀ e₁₀ x₁ e₁₁) (.matchSum e₂ x₀ e₂₀ x₁ e₂₁)
    | ite {bound} {ec₁ ec₂ et₁ et₂ ee₁ ee₂ : Expr} :
        SimExpr bound ec₁ ec₂ → SimExpr bound et₁ et₂ → SimExpr bound ee₁ ee₂ →
        SimExpr bound (.ite ec₁ et₁ ee₁) (.ite ec₂ et₂ ee₂)
    | letIn {bound} (x : Var) {e₁₀ e₂₀ e₁₁ e₂₁ : Expr} :
        SimExpr bound e₁₀ e₂₀ → SimExpr (x :: bound) e₁₁ e₂₁ →
        SimExpr bound (.letIn x e₁₀ e₁₁) (.letIn x e₂₀ e₂₁)
    | lam {bound} (x : Var) {b₁ b₂ : Expr} :
        SimExpr (x :: bound) b₁ b₂ → SimExpr bound (.lam x b₁) (.lam x b₂)
    | app {bound} {ef₁ ef₂ ea₁ ea₂ : Expr} :
        SimExpr bound ef₁ ef₂ → SimExpr bound ea₁ ea₂ →
        SimExpr bound (.app ef₁ ea₁) (.app ef₂ ea₂)
    | call {bound} (fn : LeanDev.LLBC.FunName) {args₁ args₂ : List Expr} :
        SimArgs bound args₁ args₂ → SimExpr bound (.call fn args₁) (.call fn args₂)
    | loop {bound} {ei₁ ei₂ eb₁ eb₂ : Expr} (x : Var) :
        SimExpr bound ei₁ ei₂ → SimExpr (x :: bound) eb₁ eb₂ →
        SimExpr bound (.loop ei₁ x eb₁) (.loop ei₂ x eb₂)
    | valLam {bound} (x : Var) {b₁ b₂ : Expr} :
        (∀ u ∈ bound, (Expr.lam x b₂).hasVar u = false) →
        SimExpr [x] b₁ b₂ →
        SimExpr bound (.val (.lam x b₁)) (.lam x b₂)
    | valPair {bound} {v₁₀ v₁₁ : Val} {e₂₀ e₂₁ : Expr} :
        SimExpr bound (.val v₁₀) e₂₀ → SimExpr bound (.val v₁₁) e₂₁ →
        SimExpr bound (.val (.pair v₁₀ v₁₁)) (.pair e₂₀ e₂₁)
    | redLetSimple {bound} (x : Var) {a₁ s₂ b₁ b₂ : Expr} :
        SimExpr bound a₁ s₂ → s₂.isSimple = true →
        b₂.canSubstSimpleExpr x s₂ = true → CongrExpr b₁ b₂ →
        SimExpr bound (.letIn x a₁ b₁) (b₂.substSimpleExpr x s₂)
    | redAppSimple {bound} (x : Var) {b₁ b₂ a₁ s₂ : Expr} :
        CongrExpr b₁ b₂ → SimExpr bound a₁ s₂ →
        s₂.isSimple = true → b₂.canSubstSimpleExpr x s₂ = true →
        SimExpr bound (.app (.lam x b₁) a₁) (b₂.substSimpleExpr x s₂)
    | redAppToLet {bound} (x : Var) {b₁ b₂ a₁ a₂ : Expr} :
        CongrExpr b₁ b₂ → SimExpr bound a₁ a₂ →
        SimExpr bound (.app (.lam x b₁) a₁) (.letIn x a₂ b₂)
    | redAppId {bound} (x : Var) {a₁ a₂ : Expr} :
        SimExpr bound a₁ a₂ → SimExpr bound (.app (.lam x (.var x)) a₁) a₂
    | redFstPair {bound} {p₁ e₂₀ e₂₁ : Expr} :
        SimExpr bound p₁ (.pair e₂₀ e₂₁) → e₂₁.isSimple = true →
        SimExpr bound (.fst p₁) e₂₀
    | redSndPair {bound} {p₁ e₂₀ e₂₁ : Expr} :
        SimExpr bound p₁ (.pair e₂₀ e₂₁) → e₂₀.isSimple = true →
        SimExpr bound (.snd p₁) e₂₁
    | redFstValPair {bound} {p₁ : Expr} {v₂₀ v₂₁ : Val} :
        SimExpr bound p₁ (.val (.pair v₂₀ v₂₁)) → SimExpr bound (.fst p₁) (.val v₂₀)
    | redSndValPair {bound} {p₁ : Expr} {v₂₀ v₂₁ : Val} :
        SimExpr bound p₁ (.val (.pair v₂₀ v₂₁)) → SimExpr bound (.snd p₁) (.val v₂₁)

  inductive SimVal : Val → Val → Prop where
    | lit (l : LeanDev.LLBC.Lit) : SimVal (.lit l) (.lit l)
    | pair {v₁₀ v₁₁ v₂₀ v₂₁ : Val} :
        SimVal v₁₀ v₂₀ → SimVal v₁₁ v₂₁ → SimVal (.pair v₁₀ v₁₁) (.pair v₂₀ v₂₁)
    | inl {v₁ v₂ : Val} : SimVal v₁ v₂ → SimVal (.inl v₁) (.inl v₂)
    | inr {v₁ v₂ : Val} : SimVal v₁ v₂ → SimVal (.inr v₁) (.inr v₂)
    | lam (x : Var) {b₁ b₂ : Expr} :
        SimExpr [x] b₁ b₂ → SimVal (.lam x b₁) (.lam x b₂)

  inductive SimArgs : List Var → List Expr → List Expr → Prop where
    | nil {bound} : SimArgs bound [] []
    | cons {bound} {e₁ e₂ : Expr} {es₁ es₂ : List Expr} :
        SimExpr bound e₁ e₂ → SimArgs bound es₁ es₂ → SimArgs bound (e₁ :: es₁) (e₂ :: es₂)
end

mutual
  theorem SimExpr.refl {bound : List Var} : (e : Expr) → SimExpr bound e e
    | .val v => .val (SimVal.refl v)
    | .var x => .var x
    | .panic => .panic
    | .unop op e => .unop op (SimExpr.refl e)
    | .binop op e₀ e₁ => .binop op (SimExpr.refl e₀) (SimExpr.refl e₁)
    | .pair e₀ e₁ => .pair (SimExpr.refl e₀) (SimExpr.refl e₁)
    | .fst e => .fst (SimExpr.refl e)
    | .snd e => .snd (SimExpr.refl e)
    | .inl e => .inl (SimExpr.refl e)
    | .inr e => .inr (SimExpr.refl e)
    | .matchSum e _x₀ e₀ _x₁ e₁ =>
      .matchSum (SimExpr.refl e) (SimExpr.refl e₀) (SimExpr.refl e₁)
    | .ite ec et ee => .ite (SimExpr.refl ec) (SimExpr.refl et) (SimExpr.refl ee)
    | .letIn x e₁ e₂ => .letIn x (SimExpr.refl e₁) (SimExpr.refl e₂)
    | .lam x b => .lam x (SimExpr.refl b)
    | .app ef ea => .app (SimExpr.refl ef) (SimExpr.refl ea)
    | .call fn args => .call fn (SimArgs.refl args)
    | .loop ei x eb => .loop x (SimExpr.refl ei) (SimExpr.refl eb)

  theorem SimVal.refl : (v : Val) → SimVal v v
    | .lit l => .lit l
    | .pair v₀ v₁ => .pair (SimVal.refl v₀) (SimVal.refl v₁)
    | .inl v => .inl (SimVal.refl v)
    | .inr v => .inr (SimVal.refl v)
    | .lam x b => .lam x (SimExpr.refl b)

  theorem SimArgs.refl {bound : List Var} : (args : List Expr) → SimArgs bound args args
    | [] => .nil
    | e :: es => .cons (SimExpr.refl e) (SimArgs.refl es)
end

mutual
  theorem CongrExpr.refl : (e : Expr) → CongrExpr e e
    | .val v => .val (SimVal.refl v)
    | .var x => .var x
    | .panic => .panic
    | .unop op e => .unop op (CongrExpr.refl e)
    | .binop op e₀ e₁ => .binop op (CongrExpr.refl e₀) (CongrExpr.refl e₁)
    | .pair e₀ e₁ => .pair (CongrExpr.refl e₀) (CongrExpr.refl e₁)
    | .fst e => .fst (CongrExpr.refl e)
    | .snd e => .snd (CongrExpr.refl e)
    | .inl e => .inl (CongrExpr.refl e)
    | .inr e => .inr (CongrExpr.refl e)
    | .matchSum e _x₀ e₀ _x₁ e₁ =>
      .matchSum (CongrExpr.refl e) (CongrExpr.refl e₀) (CongrExpr.refl e₁)
    | .ite ec et ee => .ite (CongrExpr.refl ec) (CongrExpr.refl et) (CongrExpr.refl ee)
    | .letIn x e₁ e₂ => .letIn x (CongrExpr.refl e₁) (CongrExpr.refl e₂)
    | .lam x b => .lam x (CongrExpr.refl b)
    | .app ef ea => .app (CongrExpr.refl ef) (CongrExpr.refl ea)
    | .call fn args => .call fn (CongrArgs.refl args)
    | .loop ei x eb => .loop x (CongrExpr.refl ei) (CongrExpr.refl eb)

  theorem CongrArgs.refl : (args : List Expr) → CongrArgs args args
    | [] => .nil
    | e :: es => .cons (CongrExpr.refl e) (CongrArgs.refl es)
end

mutual
  theorem CongrExpr.toSimExpr {bound : List Var} {e₁ e₂ : Expr}
      (hc : CongrExpr e₁ e₂) : SimExpr bound e₁ e₂ := by
    match hc with
    | .val hv => exact .val hv
    | .var x => exact .var x
    | .panic => exact .panic
    | .unop op hc => exact .unop op hc.toSimExpr
    | .binop op hc₀ hc₁ => exact .binop op hc₀.toSimExpr hc₁.toSimExpr
    | .pair hc₀ hc₁ => exact .pair hc₀.toSimExpr hc₁.toSimExpr
    | .fst hc => exact .fst hc.toSimExpr
    | .snd hc => exact .snd hc.toSimExpr
    | .inl hc => exact .inl hc.toSimExpr
    | .inr hc => exact .inr hc.toSimExpr
    | .matchSum hc hc₀ hc₁ => exact .matchSum hc.toSimExpr hc₀.toSimExpr hc₁.toSimExpr
    | .ite hcc hct hce => exact .ite hcc.toSimExpr hct.toSimExpr hce.toSimExpr
    | .letIn x hc₁ hc₂ => exact .letIn x hc₁.toSimExpr hc₂.toSimExpr
    | .lam x hb => exact .lam x hb.toSimExpr
    | .app hcf hca => exact .app hcf.toSimExpr hca.toSimExpr
    | .call fn hcs => exact .call fn hcs.toSimArgs
    | .loop x hci hcb => exact .loop x hci.toSimExpr hcb.toSimExpr

  theorem CongrArgs.toSimArgs {bound : List Var} {as₁ as₂ : List Expr}
      (hc : CongrArgs as₁ as₂) : SimArgs bound as₁ as₂ := by
    match hc with
    | .nil => exact .nil
    | .cons hce hces => exact .cons hce.toSimExpr hces.toSimArgs
end

theorem simExpr_of_simplifyHeadRecStep? {bound : List Var} {e e_red : Expr}
    (h : simplifyHeadRecStep? e = some e_red) :
    SimExpr bound e e_red := by
  match e with
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?, Expr.substSimple] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq] at h
      subst h
      exact .redLetSimple x (.refl _) hc.1 hc.2 (.refl _)
    · contradiction
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · rename_i hea_sim
        split at h
        · rename_i e_sub hsub
          simp only [Option.some.injEq] at h
          subst h
          simp only [Expr.substSimple] at hsub
          split at hsub
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            simp only [Option.some.injEq] at hsub
            subst hsub
            exact .redAppSimple x (.refl _) (.refl _) hc.1 hc.2
          · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          exact .redAppToLet x (.refl _) (.refl _)
      · cases body with
        | var y =>
          simp only at h
          split at h
          · rename_i hyx
            simp only [Option.some.injEq] at h
            subst h
            have heq : y = x := beq_iff_eq.mp hyx
            subst heq
            exact .redAppId y (.refl _)
          · contradiction
        | _ => simp at h
    | _ => simp [simplifyHeadRecStep?] at h
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    simp [simplifyHeadRecStep?] at h

theorem simExpr_of_simplifyHeadProj {bound : List Var} (e : Expr) :
    SimExpr bound e (simplifyHeadProj e) := by
  match e with
  | .fst inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · rename_i hs₁
        exact .redFstPair (.refl _) hs₁
      · exact .refl _
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [simplifyHeadProj]
        exact .redFstValPair (.refl _)
      | _ => exact .refl _
    | _ => exact .refl _
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · rename_i hs₀
        exact .redSndPair (.refl _) hs₀
      · exact .refl _
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [simplifyHeadProj]
        exact .redSndValPair (.refl _)
      | _ => exact .refl _
    | _ => exact .refl _
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .loop _ _ _ | .panic =>
    exact .refl _

/-! ## Iterated Parallel Reduction (`SimExprN`, `SimArgsN`) -/

inductive SimExprN (bound : List Var) : Nat → Expr → Expr → Prop where
  | zero (e : Expr) : SimExprN bound 0 e e
  | step {k : Nat} {e₁ e₂ e₃ : Expr} :
      SimExpr bound e₁ e₂ → SimExprN bound k e₂ e₃ → SimExprN bound (k + 1) e₁ e₃

inductive SimArgsN (bound : List Var) : Nat → List Expr → List Expr → Prop where
  | zero (args : List Expr) : SimArgsN bound 0 args args
  | step {k : Nat} {a₁ a₂ a₃ : List Expr} :
      SimArgs bound a₁ a₂ → SimArgsN bound k a₂ a₃ → SimArgsN bound (k + 1) a₁ a₃

theorem SimExprN.trans {bound : List Var} {k₁ k₂ : Nat} {e₁ e₂ e₃ : Expr}
    (h₁ : SimExprN bound k₁ e₁ e₂) (h₂ : SimExprN bound k₂ e₂ e₃) :
    SimExprN bound (k₁ + k₂) e₁ e₃ := by
  induction h₁ with
  | zero _ => simpa only [Nat.zero_add] using h₂
  | @step k _ _ _ hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h₂)

theorem SimExprN.mono {bound : List Var} {k k' : Nat} {e₁ e₂ : Expr}
    (h : SimExprN bound k e₁ e₂) (hle : k ≤ k') :
    SimExprN bound k' e₁ e₂ := by
  induction k' generalizing k e₁ with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · exact .step (.refl e₁) (ih h (by omega))

theorem SimArgsN.mono {bound : List Var} {k k' : Nat} {a₁ a₂ : List Expr}
    (h : SimArgsN bound k a₁ a₂) (hle : k ≤ k') :
    SimArgsN bound k' a₁ a₂ := by
  induction k' generalizing k a₁ with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · exact .step (.refl a₁) (ih h (by omega))

theorem SimExprN.lift₁ {b₁ b₂ : List Var} {f : Expr → Expr}
    (hf : ∀ {a b}, SimExpr b₁ a b → SimExpr b₂ (f a) (f b))
    {k : Nat} {e₁ e₂ : Expr} (h : SimExprN b₁ k e₁ e₂) :
    SimExprN b₂ k (f e₁) (f e₂) := by
  induction h with
  | zero e => exact .zero (f e)
  | step hs _ ih => exact .step (hf hs) ih

theorem SimExprN.lift₂_eq {b₁ b₂ b₃ : List Var} {f : Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂}, SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ (f a₁ c₁) (f a₂ c₂))
    {k : Nat} {a₁ a₂ c₁ c₂ : Expr}
    (ha : SimExprN b₁ k a₁ a₂) (hc : SimExprN b₂ k c₁ c₂) :
    SimExprN b₃ k (f a₁ c₁) (f a₂ c₂) := by
  induction k generalizing a₁ c₁ with
  | zero =>
    cases ha; cases hc; exact .zero _
  | succ k ih =>
    cases ha with
    | step hsa ha' =>
      cases hc with
      | step hsc hc' =>
        exact .step (hf hsa hsc) (ih ha' hc')

theorem SimExprN.lift₂ {b₁ b₂ b₃ : List Var} {f : Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂}, SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ (f a₁ c₁) (f a₂ c₂))
    {k₁ k₂ : Nat} {a₁ a₂ c₁ c₂ : Expr}
    (ha : SimExprN b₁ k₁ a₁ a₂) (hc : SimExprN b₂ k₂ c₁ c₂) :
    SimExprN b₃ (max k₁ k₂) (f a₁ c₁) (f a₂ c₂) :=
  SimExprN.lift₂_eq hf (ha.mono (Nat.le_max_left _ _)) (hc.mono (Nat.le_max_right _ _))

theorem SimExprN.lift₃_eq {b₁ b₂ b₃ b₄ : List Var} {f : Expr → Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ d₁ d₂ → SimExpr b₄ (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    {k : Nat} {a₁ a₂ c₁ c₂ d₁ d₂ : Expr}
    (ha : SimExprN b₁ k a₁ a₂) (hc : SimExprN b₂ k c₁ c₂) (hd : SimExprN b₃ k d₁ d₂) :
    SimExprN b₄ k (f a₁ c₁ d₁) (f a₂ c₂ d₂) := by
  induction k generalizing a₁ c₁ d₁ with
  | zero =>
    cases ha; cases hc; cases hd; exact .zero _
  | succ k ih =>
    cases ha with
    | step hsa ha' =>
      cases hc with
      | step hsc hc' =>
        cases hd with
        | step hsd hd' =>
          exact .step (hf hsa hsc hsd) (ih ha' hc' hd')

theorem SimExprN.lift₃ {b₁ b₂ b₃ b₄ : List Var} {f : Expr → Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ d₁ d₂ → SimExpr b₄ (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    {k₁ k₂ k₃ : Nat} {a₁ a₂ c₁ c₂ d₁ d₂ : Expr}
    (ha : SimExprN b₁ k₁ a₁ a₂) (hc : SimExprN b₂ k₂ c₁ c₂) (hd : SimExprN b₃ k₃ d₁ d₂) :
    SimExprN b₄ (max (max k₁ k₂) k₃) (f a₁ c₁ d₁) (f a₂ c₂ d₂) :=
  SimExprN.lift₃_eq hf
    (ha.mono (by omega))
    (hc.mono (by omega))
    (hd.mono (by omega))

theorem SimExprN.call {bound : List Var} (fn : LeanDev.LLBC.FunName) {k : Nat} {args₁ args₂ : List Expr}
    (h : SimArgsN bound k args₁ args₂) :
    SimExprN bound k (.call fn args₁) (.call fn args₂) := by
  induction h with
  | zero args => exact .zero (.call fn args)
  | step hs _ ih => exact .step (.call fn hs) ih

theorem SimArgsN.cons_eq {bound : List Var} {k : Nat} {e₁ e₂ : Expr} {es₁ es₂ : List Expr}
    (he : SimExprN bound k e₁ e₂) (hes : SimArgsN bound k es₁ es₂) :
    SimArgsN bound k (e₁ :: es₁) (e₂ :: es₂) := by
  induction k generalizing e₁ es₁ with
  | zero =>
    cases he; cases hes; exact .zero _
  | succ k ih =>
    cases he with
    | step hse he' =>
      cases hes with
      | step hses hes' =>
        exact .step (.cons hse hses) (ih he' hes')

theorem SimArgsN.cons_lift {bound : List Var} {k₁ k₂ : Nat} {e₁ e₂ : Expr} {es₁ es₂ : List Expr}
    (he : SimExprN bound k₁ e₁ e₂) (hes : SimArgsN bound k₂ es₁ es₂) :
    SimArgsN bound (max k₁ k₂) (e₁ :: es₁) (e₂ :: es₂) :=
  SimArgsN.cons_eq (he.mono (Nat.le_max_left _ _)) (hes.mono (Nat.le_max_right _ _))

mutual
  theorem simExprN_simplifyHead {bound : List Var} (e : Expr) :
      ∃ k, SimExprN bound k e (simplifyHead e) := by
    rw [simplifyHead_eq_step]
    cases h : simplifyHeadRecStep? e with
    | none =>
      exact ⟨1, .step (simExpr_of_simplifyHeadProj e) (.zero _)⟩
    | some e_red =>
      have hlt : e_red.redexWeight < e.redexWeight := simplifyHeadRecStep?_redexWeight_lt h
      obtain ⟨k, hk⟩ := simExprN_simplify e_red
      exact ⟨k + 1, .step (simExpr_of_simplifyHeadRecStep? h) hk⟩
  termination_by (e.redexWeight, 0, 0)
  decreasing_by
    exact lex3_of_lt₁ hlt

  theorem simExprN_simplify {bound : List Var} (e : Expr) :
      ∃ k, SimExprN bound k e (simplify e) := by
    match e with
    | .val v => simp only [simplify_val]; exact ⟨0, .zero (.val v)⟩
    | .var x => simp only [simplify_var]; exact ⟨0, .zero (.var x)⟩
    | .panic => simp only [simplify_panic]; exact ⟨0, .zero .panic⟩
    | .unop op e₁ =>
      have hle : (Expr.unop op (simplify e₁)).redexWeight ≤ (Expr.unop op e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.unop op (simplify e₁))
      simp only [simplify_unop]
      exact ⟨_, (hk₁.lift₁ (.unop op)).trans hkh⟩
    | .binop op e₀ e₁ =>
      have hle : (Expr.binop op (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.binop op e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      obtain ⟨k₀, hk₀⟩ := simExprN_simplify (bound := bound) e₀
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.binop op (simplify e₀) (simplify e₁))
      simp only [simplify_binop]
      exact ⟨_, (SimExprN.lift₂ (.binop op) hk₀ hk₁).trans hkh⟩
    | .pair e₀ e₁ =>
      have hle : (Expr.pair (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.pair e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      obtain ⟨k₀, hk₀⟩ := simExprN_simplify (bound := bound) e₀
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.pair (simplify e₀) (simplify e₁))
      simp only [simplify_pair]
      exact ⟨_, (SimExprN.lift₂ .pair hk₀ hk₁).trans hkh⟩
    | .fst e₁ =>
      have hle : (Expr.fst (simplify e₁)).redexWeight ≤ (Expr.fst e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.fst (simplify e₁))
      simp only [simplify_fst]
      exact ⟨_, (hk₁.lift₁ .fst).trans hkh⟩
    | .snd e₁ =>
      have hle : (Expr.snd (simplify e₁)).redexWeight ≤ (Expr.snd e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.snd (simplify e₁))
      simp only [simplify_snd]
      exact ⟨_, (hk₁.lift₁ .snd).trans hkh⟩
    | .inl e₁ =>
      have hle : (Expr.inl (simplify e₁)).redexWeight ≤ (Expr.inl e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.inl (simplify e₁))
      simp only [simplify_inl]
      exact ⟨_, (hk₁.lift₁ .inl).trans hkh⟩
    | .inr e₁ =>
      have hle : (Expr.inr (simplify e₁)).redexWeight ≤ (Expr.inr e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.inr (simplify e₁))
      simp only [simplify_inr]
      exact ⟨_, (hk₁.lift₁ .inr).trans hkh⟩
    | .matchSum es x₀ e₀ x₁ e₁ =>
      have hle : (Expr.matchSum (simplify es) x₀ (simplify e₀) x₁ (simplify e₁)).redexWeight ≤
          (Expr.matchSum es x₀ e₀ x₁ e₁).redexWeight := by
        have := simplify_redexWeight_le es
        have := simplify_redexWeight_le e₀
        have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      obtain ⟨ks, hks⟩ := simExprN_simplify (bound := bound) es
      obtain ⟨k₀, hk₀⟩ := simExprN_simplify (bound := x₀ :: bound) e₀
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := x₁ :: bound) e₁
      obtain ⟨kh, hkh⟩ :=
        simExprN_simplifyHead (bound := bound)
          (.matchSum (simplify es) x₀ (simplify e₀) x₁ (simplify e₁))
      simp only [simplify_matchSum]
      exact ⟨_, (SimExprN.lift₃ (f := fun a b c => .matchSum a x₀ b x₁ c) .matchSum hks hk₀ hk₁).trans hkh⟩
    | .ite ec et ee =>
      have hle : (Expr.ite (simplify ec) (simplify et) (simplify ee)).redexWeight ≤
          (Expr.ite ec et ee).redexWeight := by
        have := simplify_redexWeight_le ec
        have := simplify_redexWeight_le et
        have := simplify_redexWeight_le ee
        simp only [Expr.redexWeight]; omega
      obtain ⟨kc, hkc⟩ := simExprN_simplify (bound := bound) ec
      obtain ⟨kt, hkt⟩ := simExprN_simplify (bound := bound) et
      obtain ⟨ke, hke⟩ := simExprN_simplify (bound := bound) ee
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.ite (simplify ec) (simplify et) (simplify ee))
      simp only [simplify_ite]
      exact ⟨_, (SimExprN.lift₃ .ite hkc hkt hke).trans hkh⟩
    | .letIn x e₁ e₂ =>
      have hle : (Expr.letIn x (simplify e₁) (simplify e₂)).redexWeight ≤
          (Expr.letIn x e₁ e₂).redexWeight := by
        have := simplify_redexWeight_le e₁; have := simplify_redexWeight_le e₂
        simp only [Expr.redexWeight]; omega
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨k₂, hk₂⟩ := simExprN_simplify (bound := x :: bound) e₂
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.letIn x (simplify e₁) (simplify e₂))
      simp only [simplify_letIn]
      exact ⟨_, (SimExprN.lift₂ (.letIn x) hk₁ hk₂).trans hkh⟩
    | .lam x b =>
      have hle : (Expr.lam x (simplify b)).redexWeight ≤ (Expr.lam x b).redexWeight :=
        simplify_redexWeight_le b
      obtain ⟨kb, hkb⟩ := simExprN_simplify (bound := x :: bound) b
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.lam x (simplify b))
      simp only [simplify_lam]
      exact ⟨_, (hkb.lift₁ (.lam x)).trans hkh⟩
    | .app ef ea =>
      have hle : (Expr.app (simplify ef) (simplify ea)).redexWeight ≤
          (Expr.app ef ea).redexWeight := by
        have := simplify_redexWeight_le ef; have := simplify_redexWeight_le ea
        simp only [Expr.redexWeight]; omega
      obtain ⟨kf, hkf⟩ := simExprN_simplify (bound := bound) ef
      obtain ⟨ka, hka⟩ := simExprN_simplify (bound := bound) ea
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.app (simplify ef) (simplify ea))
      simp only [simplify_app]
      exact ⟨_, (SimExprN.lift₂ .app hkf hka).trans hkh⟩
    | .call fn args =>
      have hle : (Expr.call fn (args.map simplify)).redexWeight ≤ (Expr.call fn args).redexWeight :=
        simplify_redexWeightList_le args
      obtain ⟨ka, hka⟩ := simArgsN_map_simplify (bound := bound) args
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.call fn (args.map simplify))
      simp only [simplify_call]
      exact ⟨_, (SimExprN.call fn hka).trans hkh⟩
    | .loop ei x eb =>
      have hle : (Expr.loop (simplify ei) x (simplify eb)).redexWeight ≤
          (Expr.loop ei x eb).redexWeight := by
        have := simplify_redexWeight_le ei; have := simplify_redexWeight_le eb
        simp only [Expr.redexWeight]; omega
      obtain ⟨ki, hki⟩ := simExprN_simplify (bound := bound) ei
      obtain ⟨kb, hkb⟩ := simExprN_simplify (bound := x :: bound) eb
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.loop (simplify ei) x (simplify eb))
      simp only [simplify_loop]
      exact ⟨_, (SimExprN.lift₂ (f := fun a b => .loop a x b) (.loop x) hki hkb).trans hkh⟩
  termination_by (e.redexWeight, 1, 2 * e.numNodes)
  decreasing_by
    all_goals
      first
      | exact lex3_of_le₁_lt₂ hle (by omega)
      | exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeight]; omega)
          (by simp only [Expr.numNodes]; omega)

  theorem simArgsN_map_simplify {bound : List Var} (args : List Expr) :
      ∃ k, SimArgsN bound k args (args.map simplify) := by
    match args with
    | [] => exact ⟨0, .zero []⟩
    | e :: es =>
      have hpos : 0 < e.numNodes := e.numNodes_pos
      obtain ⟨ke, hke⟩ := simExprN_simplify (bound := bound) e
      obtain ⟨kes, hkes⟩ := simArgsN_map_simplify (bound := bound) es
      exact ⟨_, SimArgsN.cons_lift hke hkes⟩
  termination_by (Expr.redexWeightList args, 1, 2 * Expr.numNodesList args + 1)
  decreasing_by
    · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
        (by simp only [Expr.numNodesList]; omega)
    · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
        (by simp only [Expr.numNodesList]; omega)
end

/-! ## Syntactic Substitution Properties -/

mutual
  theorem Expr.hasVar_subst_self (x : Var) (v : Val) (e : Expr) : (e.subst x v).hasVar x = false := by
    cases e with
    | val _ | panic => rfl
    | var y =>
      dsimp only [subst]
      cases hyx : (y == x) with
      | true => rfl
      | false => exact hyx
    | unop _ e =>
      dsimp [subst, hasVar]
      exact e.hasVar_subst_self x v
    | binop _ e₀ e₁ | pair e₀ e₁ =>
      dsimp [subst, hasVar]
      rw [e₀.hasVar_subst_self x v, e₁.hasVar_subst_self x v]
      rfl
    | fst e | snd e | inl e | inr e =>
      dsimp [subst, hasVar]
      exact e.hasVar_subst_self x v
    | matchSum e x₀ e₀ x₁ e₁ =>
      dsimp [subst, hasVar]
      rw [e.hasVar_subst_self x v]
      simp only [Bool.false_or, Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · split <;> simp_all [e₀.hasVar_subst_self x v]
      · split <;> simp_all [e₁.hasVar_subst_self x v]
    | ite ec et ee =>
      dsimp [subst, hasVar]
      rw [ec.hasVar_subst_self x v, et.hasVar_subst_self x v, ee.hasVar_subst_self x v]
      rfl
    | letIn z e₁ e₂ =>
      dsimp [subst, hasVar]
      rw [e₁.hasVar_subst_self x v]
      simp only [Bool.false_or]
      split <;> simp_all [e₂.hasVar_subst_self x v]
    | lam z body =>
      dsimp [subst, hasVar]
      split <;> simp_all [body.hasVar_subst_self x v]
    | app ef ea =>
      dsimp [subst, hasVar]
      rw [ef.hasVar_subst_self x v, ea.hasVar_subst_self x v]
      rfl
    | call _ args =>
      dsimp [subst, hasVar]
      exact Expr.hasVarList_substList_self x v args
    | loop ei x_acc eb =>
      dsimp [subst, hasVar]
      rw [ei.hasVar_subst_self x v]
      simp only [Bool.false_or]
      split <;> simp_all [eb.hasVar_subst_self x v]

  theorem Expr.hasVarList_substList_self (x : Var) (v : Val) (args : List Expr) :
      Expr.hasVarList x (Expr.substList x v args) = false := by
    cases args with
    | nil => rfl
    | cons e es =>
      dsimp [substList, hasVarList]
      rw [e.hasVar_subst_self x v, Expr.hasVarList_substList_self x v es]
      rfl
end

mutual
  theorem Expr.subst_of_hasVar_false (x : Var) (v : Val) (e : Expr) (h : e.hasVar x = false) :
      e.subst x v = e := by
    cases e with
    | val _ | panic => rfl
    | var y =>
      dsimp [hasVar] at h
      dsimp [subst]
      simp [h]
    | unop op e =>
      dsimp [hasVar] at h
      dsimp [subst]
      rw [e.subst_of_hasVar_false x v h]
    | binop op e₀ e₁ =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [e₀.subst_of_hasVar_false x v h.1, e₁.subst_of_hasVar_false x v h.2]
    | pair e₀ e₁ =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [e₀.subst_of_hasVar_false x v h.1, e₁.subst_of_hasVar_false x v h.2]
    | fst e | snd e | inl e | inr e =>
      dsimp [hasVar] at h
      dsimp [subst]
      rw [e.subst_of_hasVar_false x v h]
    | matchSum e x₀ e₀ x₁ e₁ =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [e.subst_of_hasVar_false x v h.1.1]
      congr 1
      · split
        · rfl
        · rename_i hx₀
          have hne : (x₀ != x) = true := by simpa [bne] using hx₀
          simp only [hne, Bool.true_and] at h
          exact e₀.subst_of_hasVar_false x v h.1.2
      · split
        · rfl
        · rename_i hx₁
          have hne : (x₁ != x) = true := by simpa [bne] using hx₁
          simp only [hne, Bool.true_and] at h
          exact e₁.subst_of_hasVar_false x v h.2
    | ite ec et ee =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [ec.subst_of_hasVar_false x v h.1.1, et.subst_of_hasVar_false x v h.1.2, ee.subst_of_hasVar_false x v h.2]
    | letIn z e₁ e₂ =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [e₁.subst_of_hasVar_false x v h.1]
      congr 1
      split
      · rfl
      · rename_i hz
        have hne : (z != x) = true := by simpa [bne] using hz
        simp only [hne, Bool.true_and] at h
        exact e₂.subst_of_hasVar_false x v h.2
    | lam z body =>
      dsimp [hasVar] at h
      dsimp [subst]
      congr 1
      split
      · rfl
      · rename_i hz
        have hne : (z != x) = true := by simpa [bne] using hz
        simp only [hne, Bool.true_and] at h
        exact body.subst_of_hasVar_false x v h
    | app ef ea =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [ef.subst_of_hasVar_false x v h.1, ea.subst_of_hasVar_false x v h.2]
    | call fn args =>
      dsimp [hasVar] at h
      dsimp [subst]
      rw [Expr.substList_of_hasVarList_false x v args h]
    | loop ei x_acc eb =>
      dsimp [hasVar] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [subst]
      rw [ei.subst_of_hasVar_false x v h.1]
      congr 1
      split
      · rfl
      · rename_i hz
        have hne : (x_acc != x) = true := by simpa [bne] using hz
        simp only [hne, Bool.true_and] at h
        exact eb.subst_of_hasVar_false x v h.2

  theorem Expr.substList_of_hasVarList_false (x : Var) (v : Val) (args : List Expr)
      (h : Expr.hasVarList x args = false) :
      Expr.substList x v args = args := by
    cases args with
    | nil => rfl
    | cons e es =>
      dsimp [hasVarList] at h
      simp only [Bool.or_eq_false_iff] at h
      dsimp [substList]
      rw [e.subst_of_hasVar_false x v h.1, Expr.substList_of_hasVarList_false x v es h.2]
end

mutual
  theorem Expr.hasVar_subst_false_of_false {x z : Var} {v : Val} (e : Expr)
      (h : e.hasVar x = false) :
      (e.subst z v).hasVar x = false := by
    by_cases hxz : x = z
    · subst hxz; rw [e.hasVar_subst_self]
    · cases e with
      | val _ | panic => rfl
      | var y =>
        dsimp [subst, hasVar]
        split
        · rfl
        · exact h
      | unop op e =>
        dsimp [subst, hasVar] at h ⊢
        exact e.hasVar_subst_false_of_false h
      | binop op e₀ e₁ | pair e₀ e₁ =>
        dsimp [subst, hasVar] at h ⊢
        simp only [Bool.or_eq_false_iff] at h ⊢
        exact ⟨e₀.hasVar_subst_false_of_false h.1, e₁.hasVar_subst_false_of_false h.2⟩
      | fst e | snd e | inl e | inr e =>
        dsimp [subst, hasVar] at h ⊢
        exact e.hasVar_subst_false_of_false h
      | matchSum e x₀ e₀ x₁ e₁ =>
        dsimp [subst, hasVar] at h ⊢
        simp only [Bool.or_eq_false_iff] at h ⊢
        refine ⟨⟨e.hasVar_subst_false_of_false h.1.1, ?_⟩, ?_⟩
        · split
          · exact h.1.2
          · cases hx₀x : (x₀ != x) with
            | false => rfl
            | true =>
              simp only [hx₀x, Bool.true_and] at h ⊢
              exact e₀.hasVar_subst_false_of_false h.1.2
        · split
          · exact h.2
          · cases hx₁x : (x₁ != x) with
            | false => rfl
            | true =>
              simp only [hx₁x, Bool.true_and] at h ⊢
              exact e₁.hasVar_subst_false_of_false h.2
      | ite ec et ee =>
        dsimp [subst, hasVar] at h ⊢
        simp only [Bool.or_eq_false_iff] at h ⊢
        exact ⟨⟨ec.hasVar_subst_false_of_false h.1.1, et.hasVar_subst_false_of_false h.1.2⟩, ee.hasVar_subst_false_of_false h.2⟩
      | letIn w e₁ e₂ =>
        dsimp [subst, hasVar] at h ⊢
        simp only [Bool.or_eq_false_iff] at h ⊢
        refine ⟨e₁.hasVar_subst_false_of_false h.1, ?_⟩
        split
        · exact h.2
        · cases hwx : (w != x) with
          | false => rfl
          | true =>
            simp only [hwx, Bool.true_and] at h ⊢
            exact e₂.hasVar_subst_false_of_false h.2
      | lam w body =>
        dsimp [subst, hasVar] at h ⊢
        split
        · exact h
        · cases hwx : (w != x) with
          | false => rfl
          | true =>
            simp only [hwx, Bool.true_and] at h ⊢
            exact body.hasVar_subst_false_of_false h
      | app ef ea =>
        dsimp [subst, hasVar] at h ⊢
        simp only [Bool.or_eq_false_iff] at h ⊢
        exact ⟨ef.hasVar_subst_false_of_false h.1, ea.hasVar_subst_false_of_false h.2⟩
      | call fn args =>
        dsimp [subst, hasVar] at h ⊢
        exact Expr.hasVarList_substList_false_of_false args h
      | loop ei x_acc eb =>
        dsimp [subst, hasVar] at h ⊢
        simp only [Bool.or_eq_false_iff] at h ⊢
        refine ⟨ei.hasVar_subst_false_of_false h.1, ?_⟩
        split
        · exact h.2
        · cases hwx : (x_acc != x) with
          | false => rfl
          | true =>
            simp only [hwx, Bool.true_and] at h ⊢
            exact eb.hasVar_subst_false_of_false h.2

  theorem Expr.hasVarList_substList_false_of_false {x z : Var} {v : Val} (args : List Expr)
      (h : Expr.hasVarList x args = false) :
      Expr.hasVarList x (Expr.substList z v args) = false := by
    cases args with
    | nil => rfl
    | cons e es =>
      dsimp [substList, hasVarList] at h ⊢
      simp only [Bool.or_eq_false_iff] at h ⊢
      exact ⟨e.hasVar_subst_false_of_false h.1, Expr.hasVarList_substList_false_of_false es h.2⟩
end

theorem Expr.subst_comm_var {x z y : Var} {v₁ v₂ : Val} (hxz : x ≠ z) :
    ((Expr.var y).subst x v₁).subst z v₂ = ((Expr.var y).subst z v₂).subst x v₁ := by
  dsimp [subst]
  by_cases hyx : y = x
  · have hx : (y == x) = true := beq_iff_eq.mpr hyx
    have hz : (y == z) = false := beq_false_of_ne (hyx ▸ hxz)
    simp [hx, hz, subst]
  · by_cases hyz : y = z
    · have hz : (y == z) = true := beq_iff_eq.mpr hyz
      have hx : (y == x) = false := beq_false_of_ne (hyz ▸ hxz.symm)
      simp [hx, hz, subst]
    · have hx : (y == x) = false := beq_false_of_ne hyx
      have hz : (y == z) = false := beq_false_of_ne hyz
      simp [hx, hz, subst]

theorem Expr.subst_comm_binder {x z w : Var} {v₁ v₂ : Val} (hxz : x ≠ z) (e : Expr)
    (ih : (e.subst x v₁).subst z v₂ = (e.subst z v₂).subst x v₁) :
    (if w == z then (if w == x then e else e.subst x v₁) else (if w == x then e else e.subst x v₁).subst z v₂) =
    (if w == x then (if w == z then e else e.subst z v₂) else (if w == z then e else e.subst z v₂).subst x v₁) := by
  by_cases hwx : w = x
  · have hx : (w == x) = true := beq_iff_eq.mpr hwx
    have hz : (w == z) = false := beq_false_of_ne (hwx ▸ hxz)
    simp [hx, hz]
  · by_cases hwz : w = z
    · have hz : (w == z) = true := beq_iff_eq.mpr hwz
      have hx : (w == x) = false := beq_false_of_ne (hwz ▸ hxz.symm)
      simp [hx, hz]
    · have hx : (w == x) = false := beq_false_of_ne hwx
      have hz : (w == z) = false := beq_false_of_ne hwz
      simp [hx, hz, ih]

mutual
  theorem Expr.subst_comm {x z : Var} {v₁ v₂ : Val} (hxz : x ≠ z) (e : Expr) :
      (e.subst x v₁).subst z v₂ = (e.subst z v₂).subst x v₁ := by
    cases e with
    | val _ | panic => rfl
    | var y => exact Expr.subst_comm_var hxz
    | unop op e =>
      dsimp [subst]; rw [e.subst_comm hxz]
    | binop op e₀ e₁ =>
      dsimp [subst]; rw [e₀.subst_comm hxz, e₁.subst_comm hxz]
    | pair e₀ e₁ =>
      dsimp [subst]; rw [e₀.subst_comm hxz, e₁.subst_comm hxz]
    | fst e | snd e | inl e | inr e =>
      dsimp [subst]; rw [e.subst_comm hxz]
    | matchSum e x₀ e₀ x₁ e₁ =>
      dsimp [subst]
      rw [e.subst_comm hxz]
      congr 1
      · exact Expr.subst_comm_binder hxz e₀ (e₀.subst_comm hxz)
      · exact Expr.subst_comm_binder hxz e₁ (e₁.subst_comm hxz)
    | ite ec et ee =>
      dsimp [subst]; rw [ec.subst_comm hxz, et.subst_comm hxz, ee.subst_comm hxz]
    | letIn w e₁ e₂ =>
      dsimp [subst]
      rw [e₁.subst_comm hxz]
      congr 1
      exact Expr.subst_comm_binder hxz e₂ (e₂.subst_comm hxz)
    | lam w body =>
      dsimp [subst]
      congr 1
      exact Expr.subst_comm_binder hxz body (body.subst_comm hxz)
    | app ef ea =>
      dsimp [subst]; rw [ef.subst_comm hxz, ea.subst_comm hxz]
    | call fn args =>
      dsimp [subst]; rw [Expr.substList_comm hxz args]
    | loop ei x_acc eb =>
      dsimp [subst]
      rw [ei.subst_comm hxz]
      congr 1
      exact Expr.subst_comm_binder hxz eb (eb.subst_comm hxz)

  theorem Expr.substList_comm {x z : Var} {v₁ v₂ : Val} (hxz : x ≠ z) (args : List Expr) :
      Expr.substList z v₂ (Expr.substList x v₁ args) = Expr.substList x v₁ (Expr.substList z v₂ args) := by
    cases args with
    | nil => rfl
    | cons e es =>
      dsimp [substList]
      rw [e.subst_comm hxz, Expr.substList_comm hxz es]
end

theorem Expr.isSimple_subst {x : Var} {v : Val} {s : Expr}
    (hs : s.isSimple = true) :
    (s.subst x v).isSimple = true := by
  match s with
  | .val _ => rfl
  | .var y =>
    simp only [Expr.subst]
    split <;> rfl
  | .lam z body =>
    simp only [Expr.isSimple] at hs
    simp only [Expr.subst, Expr.isSimple]
    split
    · exact hs
    · exact body.isSimple_subst hs
  | .pair e₀ e₁ =>
    simp only [Expr.isSimple, Bool.and_eq_true] at hs
    simp only [Expr.subst, Expr.isSimple, e₀.isSimple_subst hs.1, e₁.isSimple_subst hs.2, Bool.and_self]
  | .unop _ _ | .binop _ _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    simp [Expr.isSimple] at hs

private theorem canSubstSimpleExpr_binder_of_hasVar_false {x z : Var} {s b : Expr}
    (hb : (z != x && b.hasVar x) = false)
    (ih : b.hasVar x = false → b.canSubstSimpleExpr x s = true) :
    (if z == x then true else if s.hasVar z then !b.hasVar x else b.canSubstSimpleExpr x s) = true := by
  cases hzx : (z == x)
  · have hzx' : (z != x) = true := by simpa [bne] using hzx
    simp only [hzx', Bool.true_and] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, hb, Bool.not_false, ih hb, ite_self]
  · simp

mutual
  theorem Expr.canSubstSimpleExpr_of_hasVar_false {x : Var} {e : Expr}
      (h : e.hasVar x = false) (s : Expr) :
      e.canSubstSimpleExpr x s = true := by
    match e with
    | .val _ | .var _ | .panic => rfl
    | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
      simp only [hasVar] at h
      exact e.canSubstSimpleExpr_of_hasVar_false h s
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp only [canSubstSimpleExpr,
        e₀.canSubstSimpleExpr_of_hasVar_false h.1 s,
        e₁.canSubstSimpleExpr_of_hasVar_false h.2 s, Bool.and_self]
    | .ite ec et ee =>
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp only [canSubstSimpleExpr,
        ec.canSubstSimpleExpr_of_hasVar_false h.1.1 s,
        et.canSubstSimpleExpr_of_hasVar_false h.1.2 s,
        ee.canSubstSimpleExpr_of_hasVar_false h.2 s, Bool.and_self]
    | .letIn z e₁ e₂ =>
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp only [canSubstSimpleExpr, e₁.canSubstSimpleExpr_of_hasVar_false h.1 s, Bool.true_and]
      exact canSubstSimpleExpr_binder_of_hasVar_false h.2 (fun hb => e₂.canSubstSimpleExpr_of_hasVar_false hb s)
    | .lam z body =>
      simp only [hasVar] at h
      simp only [canSubstSimpleExpr]
      exact canSubstSimpleExpr_binder_of_hasVar_false h (fun hb => body.canSubstSimpleExpr_of_hasVar_false hb s)
    | .matchSum e x₀ e₀ x₁ e₁ =>
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp only [canSubstSimpleExpr, e.canSubstSimpleExpr_of_hasVar_false h.1.1 s, Bool.true_and,
        canSubstSimpleExpr_binder_of_hasVar_false h.1.2 (fun hb => e₀.canSubstSimpleExpr_of_hasVar_false hb s),
        canSubstSimpleExpr_binder_of_hasVar_false h.2 (fun hb => e₁.canSubstSimpleExpr_of_hasVar_false hb s)]
    | .call _ args =>
      simp only [hasVar] at h
      exact Expr.canSubstSimpleExprList_of_hasVarList_false h s
    | .loop ei x_acc eb =>
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp only [canSubstSimpleExpr, ei.canSubstSimpleExpr_of_hasVar_false h.1 s, Bool.true_and]
      exact canSubstSimpleExpr_binder_of_hasVar_false h.2 (fun hb => eb.canSubstSimpleExpr_of_hasVar_false hb s)

  theorem Expr.canSubstSimpleExprList_of_hasVarList_false {x : Var} {es : List Expr}
      (h : Expr.hasVarList x es = false) (s : Expr) :
      Expr.canSubstSimpleExprList es x s = true := by
    match es with
    | [] => rfl
    | e :: es =>
      simp only [hasVarList, Bool.or_eq_false_iff] at h
      simp only [canSubstSimpleExprList,
        e.canSubstSimpleExpr_of_hasVar_false h.1 s,
        Expr.canSubstSimpleExprList_of_hasVarList_false h.2 s, Bool.and_self]
end

private theorem canSubstSimpleExpr_subst_self_binder {x z : Var} {v : Val} {s b : Expr}
    (hcan : (if z == x then true else if s.hasVar z then !b.hasVar x else b.canSubstSimpleExpr x s) = true)
    (ih : b.canSubstSimpleExpr x s = true → b.canSubstSimpleExpr x (s.subst x v) = true) :
    (if z == x then true else if (s.subst x v).hasVar z then !b.hasVar x
     else b.canSubstSimpleExpr x (s.subst x v)) = true := by
  cases hzx : (z == x)
  · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
    cases hsz : s.hasVar z
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
      rw [s.hasVar_subst_false_of_false hsz]
      exact ih hcan
    · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
      simp only [hcan, Bool.not_false, b.canSubstSimpleExpr_of_hasVar_false hcan _, ite_self]
  · simp

mutual
  theorem Expr.canSubstSimpleExpr_subst_self {e s : Expr} {x : Var} {v : Val}
      (hcan : e.canSubstSimpleExpr x s = true) :
      e.canSubstSimpleExpr x (s.subst x v) = true := by
    match e with
    | .val _ | .var _ | .panic => rfl
    | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
      simp only [canSubstSimpleExpr] at hcan ⊢
      exact e.canSubstSimpleExpr_subst_self hcan
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₀.canSubstSimpleExpr_subst_self hcan.1, e₁.canSubstSimpleExpr_subst_self hcan.2⟩
    | .ite ec et ee =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨⟨ec.canSubstSimpleExpr_subst_self hcan.1.1, et.canSubstSimpleExpr_subst_self hcan.1.2⟩,
        ee.canSubstSimpleExpr_subst_self hcan.2⟩
    | .letIn z e₁ e₂ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₁.canSubstSimpleExpr_subst_self hcan.1,
        canSubstSimpleExpr_subst_self_binder hcan.2 e₂.canSubstSimpleExpr_subst_self⟩
    | .lam z body =>
      simp only [canSubstSimpleExpr] at hcan ⊢
      exact canSubstSimpleExpr_subst_self_binder hcan body.canSubstSimpleExpr_subst_self
    | .matchSum e x₀ e₀ x₁ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨⟨e.canSubstSimpleExpr_subst_self hcan.1.1,
        canSubstSimpleExpr_subst_self_binder hcan.1.2 e₀.canSubstSimpleExpr_subst_self⟩,
        canSubstSimpleExpr_subst_self_binder hcan.2 e₁.canSubstSimpleExpr_subst_self⟩
    | .call _ args =>
      simp only [canSubstSimpleExpr] at hcan ⊢
      exact Expr.canSubstSimpleExprList_subst_self hcan
    | .loop ei x_acc eb =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨ei.canSubstSimpleExpr_subst_self hcan.1,
        canSubstSimpleExpr_subst_self_binder hcan.2 eb.canSubstSimpleExpr_subst_self⟩

  theorem Expr.canSubstSimpleExprList_subst_self {x : Var} {v : Val} {s : Expr} {es : List Expr}
      (hcan : Expr.canSubstSimpleExprList es x s = true) :
      Expr.canSubstSimpleExprList es x (s.subst x v) = true := by
    match es with
    | [] => rfl
    | e :: es =>
      simp only [canSubstSimpleExprList, Bool.and_eq_true] at hcan ⊢
      exact ⟨e.canSubstSimpleExpr_subst_self hcan.1, Expr.canSubstSimpleExprList_subst_self hcan.2⟩
end

private theorem subst_substSimpleExpr_self_binder {x z : Var} {v : Val} {s b : Expr}
    (hcan : (if z == x then true else if s.hasVar z then !b.hasVar x else b.canSubstSimpleExpr x s) = true)
    (ih : b.canSubstSimpleExpr x s = true →
      (b.substSimpleExpr x s).subst x v = b.substSimpleExpr x (s.subst x v)) :
    (if z == x then (if z == x then b else b.substSimpleExpr x s)
     else (if z == x then b else b.substSimpleExpr x s).subst x v) =
    (if z == x then b else b.substSimpleExpr x (s.subst x v)) := by
  cases hzx : (z == x)
  · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
    cases hsz : s.hasVar z
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
      exact ih hcan
    · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
      rw [Expr.substSimpleExpr_of_hasVar_false hcan,
          Expr.substSimpleExpr_of_hasVar_false hcan,
          b.subst_of_hasVar_false x v hcan]
  · simp

mutual
  theorem Expr.subst_substSimpleExpr_self {e s : Expr} {x : Var} {v : Val}
      (hcan : e.canSubstSimpleExpr x s = true) :
      (e.substSimpleExpr x s).subst x v = e.substSimpleExpr x (s.subst x v) := by
    match e with
    | .val _ | .panic => rfl
    | .var z =>
      simp only [substSimpleExpr]
      cases hzx : (z == x)
      · simp [subst, hzx]
      · simp
    | .unop op e =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst, e.subst_substSimpleExpr_self hcan]
    | .binop op e₀ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        e₀.subst_substSimpleExpr_self hcan.1, e₁.subst_substSimpleExpr_self hcan.2]
    | .pair e₀ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        e₀.subst_substSimpleExpr_self hcan.1, e₁.subst_substSimpleExpr_self hcan.2]
    | .fst e | .snd e | .inl e | .inr e =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst, e.subst_substSimpleExpr_self hcan]
    | .matchSum e x₀ e₀ x₁ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst, e.subst_substSimpleExpr_self hcan.1.1]
      congr 1
      · exact subst_substSimpleExpr_self_binder hcan.1.2 e₀.subst_substSimpleExpr_self
      · exact subst_substSimpleExpr_self_binder hcan.2 e₁.subst_substSimpleExpr_self
    | .ite ec et ee =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        ec.subst_substSimpleExpr_self hcan.1.1, et.subst_substSimpleExpr_self hcan.1.2,
        ee.subst_substSimpleExpr_self hcan.2]
    | .letIn z e₁ e₂ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst, e₁.subst_substSimpleExpr_self hcan.1]
      congr 1
      exact subst_substSimpleExpr_self_binder hcan.2 e₂.subst_substSimpleExpr_self
    | .lam z body =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst]
      congr 1
      exact subst_substSimpleExpr_self_binder hcan body.subst_substSimpleExpr_self
    | .app ef ea =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        ef.subst_substSimpleExpr_self hcan.1, ea.subst_substSimpleExpr_self hcan.2]
    | .call fn args =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst, Expr.substList_substSimpleExprList_self hcan]
    | .loop ei x_acc eb =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst, ei.subst_substSimpleExpr_self hcan.1]
      congr 1
      exact subst_substSimpleExpr_self_binder hcan.2 eb.subst_substSimpleExpr_self

  theorem Expr.substList_substSimpleExprList_self {x : Var} {v : Val} {s : Expr} {es : List Expr}
      (hcan : Expr.canSubstSimpleExprList es x s = true) :
      Expr.substList x v (Expr.substSimpleExprList es x s) =
        Expr.substSimpleExprList es x (s.subst x v) := by
    match es with
    | [] => rfl
    | e :: es =>
      simp only [canSubstSimpleExprList, Bool.and_eq_true] at hcan
      simp only [substSimpleExprList, substList,
        e.subst_substSimpleExpr_self hcan.1, Expr.substList_substSimpleExprList_self hcan.2]
end

private theorem canSubstSimpleExpr_subst_of_ne_binder {x y z : Var} {v : Val} {s b : Expr}
    (_hyx : y ≠ x)
    (hcan : (if z == y then true else if s.hasVar z then !b.hasVar y else b.canSubstSimpleExpr y s) = true)
    (ih : b.canSubstSimpleExpr y s = true → (b.subst x v).canSubstSimpleExpr y (s.subst x v) = true) :
    (if z == y then true
     else if (s.subst x v).hasVar z then !(if z == x then b else b.subst x v).hasVar y
     else (if z == x then b else b.subst x v).canSubstSimpleExpr y (s.subst x v)) = true := by
  cases hzy : (z == y)
  · simp only [hzy, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
    cases hzx : (z == x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsz : s.hasVar z
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
        rw [s.hasVar_subst_false_of_false hsz]
        exact ih hcan
      · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
        have hb' : (b.subst x v).hasVar y = false := b.hasVar_subst_false_of_false hcan
        simp only [hb', Bool.not_false, (b.subst x v).canSubstSimpleExpr_of_hasVar_false hb' _, ite_self]
    · have hzx_eq : z = x := beq_iff_eq.mp hzx
      subst hzx_eq
      simp only [↓reduceIte, s.hasVar_subst_self z v, Bool.false_eq_true]
      cases hsz : s.hasVar z
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
        rw [s.subst_of_hasVar_false z v hsz]
        exact hcan
      · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
        exact b.canSubstSimpleExpr_of_hasVar_false hcan _
  · simp

mutual
  theorem Expr.canSubstSimpleExpr_subst_of_ne {e s : Expr} {x y : Var} {v : Val}
      (hyx : y ≠ x) (hcan : e.canSubstSimpleExpr y s = true) :
      (e.subst x v).canSubstSimpleExpr y (s.subst x v) = true := by
    match e with
    | .val _ | .panic => rfl
    | .var w =>
      simp only [subst]
      split <;> rfl
    | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
      simp only [subst, canSubstSimpleExpr] at hcan ⊢
      exact e.canSubstSimpleExpr_subst_of_ne hyx hcan
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      simp only [subst, canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₀.canSubstSimpleExpr_subst_of_ne hyx hcan.1,
        e₁.canSubstSimpleExpr_subst_of_ne hyx hcan.2⟩
    | .ite ec et ee =>
      simp only [subst, canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨⟨ec.canSubstSimpleExpr_subst_of_ne hyx hcan.1.1,
        et.canSubstSimpleExpr_subst_of_ne hyx hcan.1.2⟩,
        ee.canSubstSimpleExpr_subst_of_ne hyx hcan.2⟩
    | .letIn z e₁ e₂ =>
      simp only [subst, canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₁.canSubstSimpleExpr_subst_of_ne hyx hcan.1,
        canSubstSimpleExpr_subst_of_ne_binder hyx hcan.2 (e₂.canSubstSimpleExpr_subst_of_ne hyx)⟩
    | .lam z body =>
      simp only [subst, canSubstSimpleExpr] at hcan ⊢
      exact canSubstSimpleExpr_subst_of_ne_binder hyx hcan (body.canSubstSimpleExpr_subst_of_ne hyx)
    | .matchSum e x₀ e₀ x₁ e₁ =>
      simp only [subst, canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨⟨e.canSubstSimpleExpr_subst_of_ne hyx hcan.1.1,
        canSubstSimpleExpr_subst_of_ne_binder hyx hcan.1.2 (e₀.canSubstSimpleExpr_subst_of_ne hyx)⟩,
        canSubstSimpleExpr_subst_of_ne_binder hyx hcan.2 (e₁.canSubstSimpleExpr_subst_of_ne hyx)⟩
    | .call _ args =>
      simp only [subst, canSubstSimpleExpr] at hcan ⊢
      exact Expr.canSubstSimpleExprList_substList_of_ne hyx hcan
    | .loop ei x_acc eb =>
      simp only [subst, canSubstSimpleExpr, Bool.and_eq_true] at hcan ⊢
      exact ⟨ei.canSubstSimpleExpr_subst_of_ne hyx hcan.1,
        canSubstSimpleExpr_subst_of_ne_binder hyx hcan.2 (eb.canSubstSimpleExpr_subst_of_ne hyx)⟩

  theorem Expr.canSubstSimpleExprList_substList_of_ne {x y : Var} {v : Val} {s : Expr} {es : List Expr}
      (hyx : y ≠ x) (hcan : Expr.canSubstSimpleExprList es y s = true) :
      Expr.canSubstSimpleExprList (Expr.substList x v es) y (s.subst x v) = true := by
    match es with
    | [] => rfl
    | e :: es =>
      simp only [substList, canSubstSimpleExprList, Bool.and_eq_true] at hcan ⊢
      exact ⟨e.canSubstSimpleExpr_subst_of_ne hyx hcan.1,
        Expr.canSubstSimpleExprList_substList_of_ne hyx hcan.2⟩
end

private theorem subst_substSimpleExpr_of_ne_binder {x y z : Var} {v : Val} {s b : Expr}
    (hyx : y ≠ x)
    (hcan : (if z == y then true else if s.hasVar z then !b.hasVar y else b.canSubstSimpleExpr y s) = true)
    (ih : b.canSubstSimpleExpr y s = true →
      (b.substSimpleExpr y s).subst x v = (b.subst x v).substSimpleExpr y (s.subst x v)) :
    (if z == x then (if z == y then b else b.substSimpleExpr y s)
     else (if z == y then b else b.substSimpleExpr y s).subst x v) =
    (if z == y then (if z == x then b else b.subst x v)
     else (if z == x then b else b.subst x v).substSimpleExpr y (s.subst x v)) := by
  cases hzy : (z == y)
  · simp only [hzy, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
    cases hzx : (z == x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsz : s.hasVar z
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
        exact ih hcan
      · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
        have hb' : (b.subst x v).hasVar y = false := b.hasVar_subst_false_of_false hcan
        rw [Expr.substSimpleExpr_of_hasVar_false hcan, Expr.substSimpleExpr_of_hasVar_false hb']
    · have hzx_eq : z = x := beq_iff_eq.mp hzx
      subst hzx_eq
      simp only [↓reduceIte]
      cases hsz : s.hasVar z
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
        rw [s.subst_of_hasVar_false z v hsz]
      · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
        rw [Expr.substSimpleExpr_of_hasVar_false hcan, Expr.substSimpleExpr_of_hasVar_false hcan]
  · have hzy_eq : z = y := beq_iff_eq.mp hzy
    subst hzy_eq
    have hzx : (z == x) = false := beq_false_of_ne hyx
    simp [hzx]

mutual
  theorem Expr.subst_substSimpleExpr_of_ne {e s : Expr} {x y : Var} {v : Val}
      (hyx : y ≠ x) (hcan : e.canSubstSimpleExpr y s = true) :
      (e.substSimpleExpr y s).subst x v = (e.subst x v).substSimpleExpr y (s.subst x v) := by
    match e with
    | .val _ | .panic => rfl
    | .var w =>
      simp only [substSimpleExpr, subst]
      by_cases hwy : w = y
      · subst hwy
        have hwx : (w == x) = false := beq_false_of_ne hyx
        simp [hwx, substSimpleExpr]
      · have hwy' : (w == y) = false := beq_false_of_ne hwy
        simp only [hwy', Bool.false_eq_true, ↓reduceIte]
        by_cases hwx : w = x
        · subst hwx
          simp [substSimpleExpr]
        · have hwx' : (w == x) = false := beq_false_of_ne hwx
          simp [subst, hwx', substSimpleExpr, hwy']
    | .unop op e =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst, e.subst_substSimpleExpr_of_ne hyx hcan]
    | .binop op e₀ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        e₀.subst_substSimpleExpr_of_ne hyx hcan.1, e₁.subst_substSimpleExpr_of_ne hyx hcan.2]
    | .pair e₀ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        e₀.subst_substSimpleExpr_of_ne hyx hcan.1, e₁.subst_substSimpleExpr_of_ne hyx hcan.2]
    | .fst e | .snd e | .inl e | .inr e =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst, e.subst_substSimpleExpr_of_ne hyx hcan]
    | .matchSum e x₀ e₀ x₁ e₁ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst, e.subst_substSimpleExpr_of_ne hyx hcan.1.1]
      congr 1
      · exact subst_substSimpleExpr_of_ne_binder hyx hcan.1.2 (e₀.subst_substSimpleExpr_of_ne hyx)
      · exact subst_substSimpleExpr_of_ne_binder hyx hcan.2 (e₁.subst_substSimpleExpr_of_ne hyx)
    | .ite ec et ee =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        ec.subst_substSimpleExpr_of_ne hyx hcan.1.1, et.subst_substSimpleExpr_of_ne hyx hcan.1.2,
        ee.subst_substSimpleExpr_of_ne hyx hcan.2]
    | .letIn z e₁ e₂ =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst, e₁.subst_substSimpleExpr_of_ne hyx hcan.1]
      congr 1
      exact subst_substSimpleExpr_of_ne_binder hyx hcan.2 (e₂.subst_substSimpleExpr_of_ne hyx)
    | .lam z body =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst]
      congr 1
      exact subst_substSimpleExpr_of_ne_binder hyx hcan (body.subst_substSimpleExpr_of_ne hyx)
    | .app ef ea =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst,
        ef.subst_substSimpleExpr_of_ne hyx hcan.1, ea.subst_substSimpleExpr_of_ne hyx hcan.2]
    | .call fn args =>
      simp only [canSubstSimpleExpr] at hcan
      simp only [substSimpleExpr, subst, Expr.substList_substSimpleExprList_of_ne hyx hcan]
    | .loop ei x_acc eb =>
      simp only [canSubstSimpleExpr, Bool.and_eq_true] at hcan
      simp only [substSimpleExpr, subst, ei.subst_substSimpleExpr_of_ne hyx hcan.1]
      congr 1
      exact subst_substSimpleExpr_of_ne_binder hyx hcan.2 (eb.subst_substSimpleExpr_of_ne hyx)

  theorem Expr.substList_substSimpleExprList_of_ne {x y : Var} {v : Val} {s : Expr} {es : List Expr}
      (hyx : y ≠ x) (hcan : Expr.canSubstSimpleExprList es y s = true) :
      Expr.substList x v (Expr.substSimpleExprList es y s) =
        Expr.substSimpleExprList (Expr.substList x v es) y (s.subst x v) := by
    match es with
    | [] => rfl
    | e :: es =>
      simp only [canSubstSimpleExprList, Bool.and_eq_true] at hcan
      simp only [substSimpleExprList, substList,
        e.subst_substSimpleExpr_of_ne hyx hcan.1, Expr.substList_substSimpleExprList_of_ne hyx hcan.2]
end

mutual
  theorem CongrExpr.hasVar_eq {e₁ e₂ : Expr} (x : Var) (hc : CongrExpr e₁ e₂) :
      e₁.hasVar x = e₂.hasVar x := by
    match hc with
    | .val _ | .var _ | .panic => rfl
    | .unop _ hc | .fst hc | .snd hc | .inl hc | .inr hc =>
      dsimp [Expr.hasVar]; exact hc.hasVar_eq x
    | .binop _ hc₀ hc₁ | .pair hc₀ hc₁ | .app hc₀ hc₁ =>
      dsimp [Expr.hasVar]; rw [hc₀.hasVar_eq x, hc₁.hasVar_eq x]
    | .ite hcc hct hce =>
      dsimp [Expr.hasVar]; rw [hcc.hasVar_eq x, hct.hasVar_eq x, hce.hasVar_eq x]
    | .matchSum hc hc₀ hc₁ =>
      dsimp [Expr.hasVar]; rw [hc.hasVar_eq x, hc₀.hasVar_eq x, hc₁.hasVar_eq x]
    | .letIn _ hc₁ hc₂ =>
      dsimp [Expr.hasVar]; rw [hc₁.hasVar_eq x, hc₂.hasVar_eq x]
    | .lam _ hb =>
      dsimp [Expr.hasVar]; rw [hb.hasVar_eq x]
    | .call _ hcs =>
      dsimp [Expr.hasVar]; exact hcs.hasVarList_eq x
    | .loop _ hci hcb =>
      dsimp [Expr.hasVar]; rw [hci.hasVar_eq x, hcb.hasVar_eq x]

  theorem CongrArgs.hasVarList_eq {as₁ as₂ : List Expr} (x : Var) (hcs : CongrArgs as₁ as₂) :
      Expr.hasVarList x as₁ = Expr.hasVarList x as₂ := by
    match hcs with
    | .nil => rfl
    | .cons hc hcs =>
      dsimp [Expr.hasVarList]; rw [hc.hasVar_eq x, hcs.hasVarList_eq x]
end

mutual
  theorem CongrExpr.subst {e₁ e₂ : Expr} {v₁ v₂ : Val} (x : Var)
      (hc : CongrExpr e₁ e₂) (hv : SimVal v₁ v₂) :
      CongrExpr (e₁.subst x v₁) (e₂.subst x v₂) := by
    match hc with
    | .val hw => exact .val hw
    | .var y =>
      dsimp [Expr.subst]
      cases y == x
      · exact .var y
      · exact .val hv
    | .panic => exact .panic
    | .unop op hc => exact .unop op (hc.subst x hv)
    | .binop op hc₀ hc₁ => exact .binop op (hc₀.subst x hv) (hc₁.subst x hv)
    | .pair hc₀ hc₁ => exact .pair (hc₀.subst x hv) (hc₁.subst x hv)
    | .fst hc => exact .fst (hc.subst x hv)
    | .snd hc => exact .snd (hc.subst x hv)
    | .inl hc => exact .inl (hc.subst x hv)
    | .inr hc => exact .inr (hc.subst x hv)
    | .ite hcc hct hce => exact .ite (hcc.subst x hv) (hct.subst x hv) (hce.subst x hv)
    | .matchSum (x₀ := x₀) (x₁ := x₁) hc hc₀ hc₁ =>
      dsimp [Expr.subst]
      refine .matchSum (hc.subst x hv) ?_ ?_
      · cases x₀ == x
        · exact hc₀.subst x hv
        · exact hc₀
      · cases x₁ == x
        · exact hc₁.subst x hv
        · exact hc₁
    | .letIn z hc₁ hc₂ =>
      dsimp [Expr.subst]
      refine .letIn z (hc₁.subst x hv) ?_
      cases z == x
      · exact hc₂.subst x hv
      · exact hc₂
    | .lam z hb =>
      dsimp [Expr.subst]
      refine .lam z ?_
      cases z == x
      · exact hb.subst x hv
      · exact hb
    | .app hcf hca => exact .app (hcf.subst x hv) (hca.subst x hv)
    | .call fn hcs => exact .call fn (hcs.subst x hv)
    | .loop z hci hcb =>
      dsimp [Expr.subst]
      refine .loop z (hci.subst x hv) ?_
      cases z == x
      · exact hcb.subst x hv
      · exact hcb

  theorem CongrArgs.subst {as₁ as₂ : List Expr} {v₁ v₂ : Val} (x : Var)
      (hcs : CongrArgs as₁ as₂) (hv : SimVal v₁ v₂) :
      CongrArgs (Expr.substList x v₁ as₁) (Expr.substList x v₂ as₂) := by
    match hcs with
    | .nil => exact .nil
    | .cons hc hcs => exact .cons (hc.subst x hv) (hcs.subst x hv)
end

private theorem mono_bound_cons {bound bound' : List Var} (z : Var)
    (hsub : ∀ u ∈ bound', u ∈ bound) :
    ∀ u ∈ z :: bound', u ∈ z :: bound := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem z (hsub u hu')

mutual
  theorem SimExpr.mono_bound {bound bound' : List Var} {e₁ e₂ : Expr}
      (hsub : ∀ u ∈ bound', u ∈ bound) (he : SimExpr bound e₁ e₂) :
      SimExpr bound' e₁ e₂ := by
    match he with
    | .val hw => exact .val hw
    | .var x => exact .var x
    | .panic => exact .panic
    | .unop op he => exact .unop op (he.mono_bound hsub)
    | .binop op he₀ he₁ => exact .binop op (he₀.mono_bound hsub) (he₁.mono_bound hsub)
    | .pair he₀ he₁ => exact .pair (he₀.mono_bound hsub) (he₁.mono_bound hsub)
    | .fst he => exact .fst (he.mono_bound hsub)
    | .snd he => exact .snd (he.mono_bound hsub)
    | .inl he => exact .inl (he.mono_bound hsub)
    | .inr he => exact .inr (he.mono_bound hsub)
    | .matchSum (x₀ := x₀) (x₁ := x₁) he he₀ he₁ =>
      exact .matchSum (he.mono_bound hsub)
        (he₀.mono_bound (mono_bound_cons x₀ hsub))
        (he₁.mono_bound (mono_bound_cons x₁ hsub))
    | .ite hec het hee =>
      exact .ite (hec.mono_bound hsub) (het.mono_bound hsub) (hee.mono_bound hsub)
    | .letIn x he₁ he₂ =>
      exact .letIn x (he₁.mono_bound hsub) (he₂.mono_bound (mono_bound_cons x hsub))
    | .lam x hb => exact .lam x (hb.mono_bound (mono_bound_cons x hsub))
    | .app hf ha => exact .app (hf.mono_bound hsub) (ha.mono_bound hsub)
    | .call fn has => exact .call fn (has.mono_bound hsub)
    | .loop x hei heb =>
      exact .loop x (hei.mono_bound hsub) (heb.mono_bound (mono_bound_cons x hsub))
    | .valLam x hfree hb =>
      exact .valLam x (fun u hu => hfree u (hsub u hu)) hb
    | .valPair hs₀ hs₁ => exact .valPair (hs₀.mono_bound hsub) (hs₁.mono_bound hsub)
    | .redLetSimple x ha hs₂ hcan hb =>
      exact .redLetSimple x (ha.mono_bound hsub) hs₂ hcan hb
    | .redAppSimple x hb ha hs₂ hcan =>
      exact .redAppSimple x hb (ha.mono_bound hsub) hs₂ hcan
    | .redAppToLet x hb ha => exact .redAppToLet x hb (ha.mono_bound hsub)
    | .redAppId x ha => exact .redAppId x (ha.mono_bound hsub)
    | .redFstPair hp hs₁ => exact .redFstPair (hp.mono_bound hsub) hs₁
    | .redSndPair hp hs₀ => exact .redSndPair (hp.mono_bound hsub) hs₀
    | .redFstValPair hp => exact .redFstValPair (hp.mono_bound hsub)
    | .redSndValPair hp => exact .redSndValPair (hp.mono_bound hsub)

  theorem SimArgs.mono_bound {bound bound' : List Var} {as₁ as₂ : List Expr}
      (hsub : ∀ u ∈ bound', u ∈ bound) (has : SimArgs bound as₁ as₂) :
      SimArgs bound' as₁ as₂ := by
    match has with
    | .nil => exact .nil
    | .cons he hes => exact .cons (he.mono_bound hsub) (hes.mono_bound hsub)
end

mutual
  theorem SimExpr.subst {bound : List Var} {e₁ e₂ : Expr} {v₁ v₂ : Val} (x : Var)
      (hx : x ∈ bound) (he : SimExpr bound e₁ e₂) (hv : SimVal v₁ v₂) :
      SimExpr bound (e₁.subst x v₁) (e₂.subst x v₂) := by
    match he with
    | .val hw => exact .val hw
    | .var y =>
      dsimp [Expr.subst]
      cases y == x
      · exact .var y
      · exact .val hv
    | .panic => exact .panic
    | .unop op he => exact .unop op (he.subst x hx hv)
    | .binop op he₀ he₁ => exact .binop op (he₀.subst x hx hv) (he₁.subst x hx hv)
    | .pair he₀ he₁ => exact .pair (he₀.subst x hx hv) (he₁.subst x hx hv)
    | .fst he => exact .fst (he.subst x hx hv)
    | .snd he => exact .snd (he.subst x hx hv)
    | .inl he => exact .inl (he.subst x hx hv)
    | .inr he => exact .inr (he.subst x hx hv)
    | .matchSum (x₀ := x₀) (x₁ := x₁) he he₀ he₁ =>
      dsimp [Expr.subst]
      refine .matchSum (he.subst x hx hv) ?_ ?_
      · cases x₀ == x
        · exact he₀.subst x (List.mem_cons_of_mem x₀ hx) hv
        · exact he₀
      · cases x₁ == x
        · exact he₁.subst x (List.mem_cons_of_mem x₁ hx) hv
        · exact he₁
    | .ite hec het hee =>
      exact .ite (hec.subst x hx hv) (het.subst x hx hv) (hee.subst x hx hv)
    | .letIn y he₁ he₂ =>
      dsimp [Expr.subst]
      refine .letIn y (he₁.subst x hx hv) ?_
      cases y == x
      · exact he₂.subst x (List.mem_cons_of_mem y hx) hv
      · exact he₂
    | .lam y hb =>
      dsimp [Expr.subst]
      refine .lam y ?_
      cases y == x
      · exact hb.subst x (List.mem_cons_of_mem y hx) hv
      · exact hb
    | .app hf ha => exact .app (hf.subst x hx hv) (ha.subst x hx hv)
    | .call fn has => exact .call fn (has.subst x hx hv)
    | .loop y hei heb =>
      dsimp [Expr.subst]
      refine .loop y (hei.subst x hx hv) ?_
      cases y == x
      · exact heb.subst x (List.mem_cons_of_mem y hx) hv
      · exact heb
    | .valLam z hfree hb =>
      have hno : (Expr.lam z _).hasVar x = false := hfree x hx
      rw [Expr.subst_of_hasVar_false x v₂ _ hno]
      exact .valLam z hfree hb
    | .valPair hs₀ hs₁ =>
      exact .valPair (hs₀.subst x hx hv) (hs₁.subst x hx hv)
    | .redLetSimple (s₂ := s₂) (b₂ := b₂) y ha hs₂ hcan hb =>
      dsimp [Expr.subst]
      have ha' := ha.subst x hx hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ↓reduceIte]
        subst hyx
        rw [b₂.subst_substSimpleExpr_self hcan]
        exact .redLetSimple y ha' (s₂.isSimple_subst hs₂)
          (b₂.canSubstSimpleExpr_subst_self hcan) hb
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx', Bool.false_eq_true, ↓reduceIte]
        rw [b₂.subst_substSimpleExpr_of_ne hyx hcan]
        exact .redLetSimple y ha' (s₂.isSimple_subst hs₂)
          (b₂.canSubstSimpleExpr_subst_of_ne hyx hcan) (hb.subst x hv)
    | .redAppSimple (s₂ := s₂) (b₂ := b₂) y hb ha hs₂ hcan =>
      dsimp [Expr.subst]
      have ha' := ha.subst x hx hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ↓reduceIte]
        subst hyx
        rw [b₂.subst_substSimpleExpr_self hcan]
        exact .redAppSimple y hb ha' (s₂.isSimple_subst hs₂)
          (b₂.canSubstSimpleExpr_subst_self hcan)
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx', Bool.false_eq_true, ↓reduceIte]
        rw [b₂.subst_substSimpleExpr_of_ne hyx hcan]
        exact .redAppSimple y (hb.subst x hv) ha' (s₂.isSimple_subst hs₂)
          (b₂.canSubstSimpleExpr_subst_of_ne hyx hcan)
    | .redAppToLet y hb ha =>
      dsimp [Expr.subst]
      have ha' := ha.subst x hx hv
      cases y == x
      · exact .redAppToLet y (hb.subst x hv) ha'
      · exact .redAppToLet y hb ha'
    | .redAppId y ha =>
      have ha' := ha.subst x hx hv
      cases h : (y == x)
      · simp only [Expr.subst, h, Bool.false_eq_true, ↓reduceIte]
        exact .redAppId y ha'
      · simp only [Expr.subst, h, ↓reduceIte]
        exact .redAppId y ha'
    | .redFstPair hp hs₁ =>
      exact .redFstPair (hp.subst x hx hv) (Expr.isSimple_subst hs₁)
    | .redSndPair hp hs₀ =>
      exact .redSndPair (hp.subst x hx hv) (Expr.isSimple_subst hs₀)
    | .redFstValPair hp =>
      exact .redFstValPair (hp.subst x hx hv)
    | .redSndValPair hp =>
      exact .redSndValPair (hp.subst x hx hv)

  theorem SimArgs.subst {bound : List Var} {args₁ args₂ : List Expr} {v₁ v₂ : Val} (x : Var)
      (hx : x ∈ bound) (ha : SimArgs bound args₁ args₂) (hv : SimVal v₁ v₂) :
      SimArgs bound (Expr.substList x v₁ args₁) (Expr.substList x v₂ args₂) := by
    match ha with
    | .nil => exact .nil
    | .cons he hes =>
      exact .cons (he.subst x hx hv) (hes.subst x hx hv)
end

theorem SimExpr.subst_cons {bound : List Var} {e₁ e₂ : Expr} {v₁ v₂ : Val} (x : Var)
    (he : SimExpr (x :: bound) e₁ e₂) (hv : SimVal v₁ v₂) :
    SimExpr bound (e₁.subst x v₁) (e₂.subst x v₂) :=
  (he.subst x List.mem_cons_self hv).mono_bound (fun _u hu => List.mem_cons_of_mem x hu)

theorem SimExpr.subst_top {e₁ e₂ : Expr} {v₁ v₂ : Val} (x : Var)
    (he : SimExpr [x] e₁ e₂) (hv : SimVal v₁ v₂) :
    SimExpr [] (e₁.subst x v₁) (e₂.subst x v₂) :=
  SimExpr.subst_cons x he hv

theorem SimExpr.substMany {params : List Var} {vs₁ vs₂ : List Val}
    (hargs : List.Forall₂ SimVal vs₁ vs₂) (hlen : params.length = vs₁.length)
    {e₁ e₂ : Expr} (he : SimExpr params e₁ e₂) :
    SimExpr [] (e₁.substMany (params.zip vs₁)) (e₂.substMany (params.zip vs₂)) := by
  induction hargs generalizing params e₁ e₂ with
  | nil =>
    cases params with
    | nil => exact he
    | cons _ _ => simp at hlen
  | cons hv _ ih =>
    cases params with
    | nil => simp at hlen
    | cons x xs =>
      dsimp [Expr.substMany]
      exact ih (Nat.succ.inj hlen) (SimExpr.subst_cons x he hv)

/-! ## Semantic Simulation of Results, FunDecls, and Programs -/

inductive SimResult : Result → Result → Prop where
  | val {v₁ v₂ : Val} : SimVal v₁ v₂ → SimResult (.val v₁) (.val v₂)
  | panic : SimResult .panic .panic
  | div : SimResult .div .div

theorem SimResult.isAbort {r₁ r₂ : Result} (hr : SimResult r₁ r₂) (ha : r₁.isAbort) : r₂.isAbort := by
  cases hr <;> simp_all [Result.isAbort]

inductive SimArgsResult : (Result ⊕ List Val) → (Result ⊕ List Val) → Prop where
  | val {vs₁ vs₂ : List Val} : List.Forall₂ SimVal vs₁ vs₂ → SimArgsResult (.inr vs₁) (.inr vs₂)
  | abort {r₁ r₂ : Result} : SimResult r₁ r₂ → SimArgsResult (.inl r₁) (.inl r₂)

theorem not_stepEval_val_abort {prog : Prog} {n : Nat} {v : Val} {res : Result}
    (he : StepEval prog (n + 1) (.val v) res) (ha : res.isAbort) : False := by
  cases he; cases ha

theorem not_stepEval_lam_abort {prog : Prog} {n : Nat} {x : Var} {body : Expr} {res : Result}
    (he : StepEval prog (n + 1) (.lam x body) res) (ha : res.isAbort) : False := by
  cases he; cases ha

structure SimFunDecl (fd₁ fd₂ : FunDecl) : Prop where
  name_eq   : fd₁.name = fd₂.name
  params_eq : fd₁.params = fd₂.params
  retTy_eq  : fd₁.retTy = fd₂.retTy
  body_sim  : SimExpr (fd₁.params.map Prod.fst) fd₁.body fd₂.body

def SimProg (prog₁ prog₂ : Prog) : Prop :=
  ∀ fn, match prog₁.findFun? fn, prog₂.findFun? fn with
  | none, none => True
  | some fd₁, some fd₂ => SimFunDecl fd₁ fd₂
  | _, _ => False

theorem findFun?_simplifyProg (prog : Prog) (fn : LeanDev.LLBC.FunName) :
    (simplifyProg prog).findFun? fn = (prog.findFun? fn).map simplifyFunDecl := by
  dsimp [Prog.findFun?, simplifyProg]
  induction prog with
  | nil => rfl
  | cons fd p ih =>
    dsimp [List.find?, List.map, simplifyFunDecl]
    cases h : (fd.name == fn) with
    | true => rfl
    | false => exact ih

theorem SimFunDecl.refl (fd : FunDecl) : SimFunDecl fd fd :=
  ⟨rfl, rfl, rfl, .refl fd.body⟩

theorem forall₂_simFunDecl_refl (fds : List FunDecl) : List.Forall₂ SimFunDecl fds fds := by
  induction fds with
  | nil => exact .nil
  | cons fd fds ih => exact .cons (.refl fd) ih

theorem SimProg.refl (prog : Prog) : SimProg prog prog := by
  intro fn
  cases prog.findFun? fn with
  | none => trivial
  | some fd => exact .refl fd

theorem simProg_of_forall₂ {p₁ p₂ : Prog} (h : List.Forall₂ SimFunDecl p₁ p₂) :
    SimProg p₁ p₂ := by
  intro fn
  dsimp [Prog.findFun?]
  induction h with
  | nil => trivial
  | @cons fd₁ fd₂ _ _ hfd _ ih =>
    dsimp [List.find?]
    rw [hfd.name_eq]
    cases fd₂.name == fn with
    | true => exact hfd
    | false => exact ih

inductive SimProgN : Nat → Prog → Prog → Prop where
  | zero (prog : Prog) : SimProgN 0 prog prog
  | step {k : Nat} {p₁ p₂ p₃ : Prog} :
      SimProg p₁ p₂ → SimProgN k p₂ p₃ → SimProgN (k + 1) p₁ p₃

theorem SimProgN.mono {k k' : Nat} {p₁ p₂ : Prog}
    (h : SimProgN k p₁ p₂) (hle : k ≤ k') :
    SimProgN k' p₁ p₂ := by
  induction k' generalizing k p₁ with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · exact .step (.refl p₁) (ih h (by omega))

inductive SimFunDeclListN : Nat → List FunDecl → List FunDecl → Prop where
  | zero (fds : List FunDecl) : SimFunDeclListN 0 fds fds
  | step {k : Nat} {fds₁ fds₂ fds₃ : List FunDecl} :
      List.Forall₂ SimFunDecl fds₁ fds₂ → SimFunDeclListN k fds₂ fds₃ →
      SimFunDeclListN (k + 1) fds₁ fds₃

theorem SimFunDeclListN.mono {k k' : Nat} {fds₁ fds₂ : List FunDecl}
    (h : SimFunDeclListN k fds₁ fds₂) (hle : k ≤ k') :
    SimFunDeclListN k' fds₁ fds₂ := by
  induction k' generalizing k fds₁ with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · exact .step (forall₂_simFunDecl_refl fds₁) (ih h (by omega))

theorem SimFunDeclListN.cons_eq (fd : FunDecl) {k : Nat} {b₁ b₂ : Expr} {fds₁ fds₂ : List FunDecl}
    (hb : SimExprN (fd.params.map Prod.fst) k b₁ b₂) (hfds : SimFunDeclListN k fds₁ fds₂) :
    SimFunDeclListN k ({ fd with body := b₁ } :: fds₁) ({ fd with body := b₂ } :: fds₂) := by
  induction k generalizing b₁ fds₁ with
  | zero =>
    cases hb; cases hfds; exact .zero _
  | succ k ih =>
    cases hb with
    | @step _ _ b_mid _ hsb hb' =>
      cases hfds with
      | @step _ _ fds_mid _ hsfds hfds' =>
        have hstep_fd : SimFunDecl { fd with body := b₁ } { fd with body := b_mid } :=
          ⟨rfl, rfl, rfl, hsb⟩
        exact .step (.cons hstep_fd hsfds) (ih hb' hfds')

theorem SimFunDeclListN.cons_lift (fd : FunDecl) {k₁ k₂ : Nat} {b₂ : Expr} {fds₁ fds₂ : List FunDecl}
    (hb : SimExprN (fd.params.map Prod.fst) k₁ fd.body b₂) (hfds : SimFunDeclListN k₂ fds₁ fds₂) :
    SimFunDeclListN (max k₁ k₂) (fd :: fds₁) ({ fd with body := b₂ } :: fds₂) := by
  have h := SimFunDeclListN.cons_eq fd
    (hb.mono (Nat.le_max_left _ _)) (hfds.mono (Nat.le_max_right _ _))
  cases fd
  exact h

theorem SimFunDeclListN.toSimProgN {k : Nat} {p₁ p₂ : Prog}
    (h : SimFunDeclListN k p₁ p₂) : SimProgN k p₁ p₂ := by
  induction h with
  | zero p => exact .zero p
  | step hs _ ih => exact .step (simProg_of_forall₂ hs) ih

theorem simFunDeclListN_simplifyProg (prog : Prog) :
    ∃ k, SimFunDeclListN k prog (simplifyProg prog) := by
  induction prog with
  | nil => exact ⟨0, .zero []⟩
  | cons fd rest ih =>
    obtain ⟨kb, hkb⟩ := simExprN_simplify (bound := fd.params.map Prod.fst) fd.body
    obtain ⟨kr, hkr⟩ := ih
    exact ⟨max kb kr, SimFunDeclListN.cons_lift fd hkb hkr⟩

theorem simProgN_simplifyProg (prog : Prog) : ∃ k, SimProgN k prog (simplifyProg prog) := by
  obtain ⟨k, hk⟩ := simFunDeclListN_simplifyProg prog
  exact ⟨k, hk.toSimProgN⟩

theorem evalUnOp_sim {op : UnOp} {v₁ v₂ v₁' : Val}
    (hv : SimVal v₁ v₂) (hop : evalUnOp op v₁ = some v₁') :
    ∃ v₂', evalUnOp op v₂ = some v₂' ∧ SimVal v₁' v₂' := by
  cases op <;> cases v₁ <;> dsimp [evalUnOp] at hop <;> try contradiction
  case neg.lit l =>
    cases l <;> dsimp [evalUnOp] at hop <;> try contradiction
    injection hop with hop; subst hop
    cases hv
    exact ⟨_, rfl, .refl _⟩
  case not.lit l =>
    cases l <;> dsimp [evalUnOp] at hop <;> try contradiction
    injection hop with hop; subst hop
    cases hv
    exact ⟨_, rfl, .refl _⟩

theorem evalBinOp_sim {op : BinOp} {v₁₀ v₁₁ v₂₀ v₂₁ v₁' : Val}
    (hv₀ : SimVal v₁₀ v₂₀) (hv₁ : SimVal v₁₁ v₂₁) (hop : evalBinOp op v₁₀ v₁₁ = some v₁') :
    ∃ v₂', evalBinOp op v₂₀ v₂₁ = some v₂' ∧ SimVal v₁' v₂' := by
  cases op
  all_goals
    cases v₁₀ <;> try contradiction
    case lit l₀ =>
      cases l₀ <;> try contradiction
      case int n₀ =>
        cases v₁₁ <;> try contradiction
        case lit l₁ =>
          cases l₁ <;> try contradiction
          case int n₁ =>
            cases hv₀; cases hv₁
            dsimp [evalBinOp] at hop ⊢
            exact ⟨_, hop, .refl _⟩

theorem stepEval_of_simExpr_val {prog₂ : Prog} (m : Nat) {v₁ : Val} {e₂ : Expr}
    (hsim : SimExpr [] (.val v₁) e₂) :
    ∃ v₂, StepEval prog₂ (m + 1) e₂ (.val v₂) ∧ SimVal v₁ v₂ := by
  cases hsim with
  | val hv => exact ⟨_, .val m _, hv⟩
  | valLam x _ hb => exact ⟨_, .lam m x _, .lam x hb⟩
  | valPair hs₀ hs₁ =>
    obtain ⟨v₂₀, he₀, hv₀⟩ := stepEval_of_simExpr_val m hs₀
    obtain ⟨v₂₁, he₁, hv₁⟩ := stepEval_of_simExpr_val m hs₁
    exact ⟨.pair v₂₀ v₂₁, .pairVal he₀ he₁, .pair hv₀ hv₁⟩
termination_by e₂.numNodes
decreasing_by
  all_goals (subst_vars; dsimp [Expr.numNodes]; omega)

theorem simExpr_val_of_stepEval_simple {prog₂ : Prog} {m : Nat} {s₂ : Expr} {v₁ v₂ : Val}
    (hs : s₂.isSimple = true) (heval : StepEval prog₂ (m + 1) s₂ (.val v₂))
    (hv : SimVal v₁ v₂) {bound : List Var}
    (hfree : ∀ u ∈ bound, s₂.hasVar u = false) :
    SimExpr bound (.val v₁) s₂ := by
  match s₂ with
  | .val w =>
    have hw := stepEval_val_inv heval
    injection hw with hw; subst hw
    exact .val hv
  | .var _ => exact (not_stepEval_var heval).elim
  | .lam z b₂ =>
    have hl := stepEval_lam_inv heval
    injection hl with hl; subst hl
    cases hv with
    | lam _ hb => exact .valLam z hfree hb
  | .pair e₂₀ e₂₁ =>
    simp only [Expr.isSimple, Bool.and_eq_true] at hs
    cases heval with
    | pairVal he₀ he₁ =>
      cases hv with
      | pair hv₀ hv₁ =>
        have hf₀ : ∀ u ∈ bound, e₂₀.hasVar u = false := fun u hu =>
          (Bool.or_eq_false_iff.mp (hfree u hu)).1
        have hf₁ : ∀ u ∈ bound, e₂₁.hasVar u = false := fun u hu =>
          (Bool.or_eq_false_iff.mp (hfree u hu)).2
        exact .valPair
          (simExpr_val_of_stepEval_simple hs.1 he₀ hv₀ hf₀)
          (simExpr_val_of_stepEval_simple hs.2 he₁ hv₁ hf₁)
    | pairAbortLeft _ ha => cases ha
    | pairAbortRight _ _ ha => cases ha
  | .unop _ _ | .binop _ _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    simp [Expr.isSimple] at hs
termination_by s₂.numNodes
decreasing_by
  all_goals (simp [Expr.numNodes]; omega)

mutual
  theorem CongrExpr.of_congrExpr_subst_substSimpleExpr {bound : List Var} {b₁ b₂ s₂ : Expr}
      {x : Var} {v₁ : Val}
      (hc : CongrExpr b₁ b₂) (hcan : b₂.canSubstSimpleExpr x s₂ = true)
      (hfree : ∀ u ∈ bound, s₂.hasVar u = false)
      (hval : ∀ {bound' : List Var}, (∀ u ∈ bound', s₂.hasVar u = false) → SimExpr bound' (.val v₁) s₂) :
      SimExpr bound (b₁.subst x v₁) (b₂.substSimpleExpr x s₂) := by
    match hc with
    | .val hw => exact .val hw
    | .panic => exact .panic
    | .var y =>
      simp only [Expr.subst, Expr.substSimpleExpr]
      cases y == x
      · exact .var y
      · exact hval hfree
    | .unop op hc =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .unop op (hc.of_congrExpr_subst_substSimpleExpr hcan hfree hval)
    | .binop op hc₀ hc₁ =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      exact .binop op (hc₀.of_congrExpr_subst_substSimpleExpr hcan.1 hfree hval)
        (hc₁.of_congrExpr_subst_substSimpleExpr hcan.2 hfree hval)
    | .pair hc₀ hc₁ =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      exact .pair (hc₀.of_congrExpr_subst_substSimpleExpr hcan.1 hfree hval)
        (hc₁.of_congrExpr_subst_substSimpleExpr hcan.2 hfree hval)
    | .fst hc =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .fst (hc.of_congrExpr_subst_substSimpleExpr hcan hfree hval)
    | .snd hc =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .snd (hc.of_congrExpr_subst_substSimpleExpr hcan hfree hval)
    | .inl hc =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .inl (hc.of_congrExpr_subst_substSimpleExpr hcan hfree hval)
    | .inr hc =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .inr (hc.of_congrExpr_subst_substSimpleExpr hcan hfree hval)
    | .ite hcc hct hce =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      exact .ite (hcc.of_congrExpr_subst_substSimpleExpr hcan.1.1 hfree hval)
        (hct.of_congrExpr_subst_substSimpleExpr hcan.1.2 hfree hval)
        (hce.of_congrExpr_subst_substSimpleExpr hcan.2 hfree hval)
    | .app hcf hca =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      exact .app (hcf.of_congrExpr_subst_substSimpleExpr hcan.1 hfree hval)
        (hca.of_congrExpr_subst_substSimpleExpr hcan.2 hfree hval)
    | .call fn hcs =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .call fn (hcs.of_congrArgs_substList_substSimpleExprList hcan hfree hval)
    | .letIn z hc₁ hc₂ =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      dsimp [Expr.subst, Expr.substSimpleExpr]
      refine .letIn z (hc₁.of_congrExpr_subst_substSimpleExpr hcan.1 hfree hval) ?_
      have hb := hcan.2
      cases hzx : (z == x)
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        cases hsz : s₂.hasVar z
        · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hb
          refine hc₂.of_congrExpr_subst_substSimpleExpr hb ?_ hval
          intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
          · exact hsz
          · exact hfree u hu'
        · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hb
          have hb₁ : _ = false := (hc₂.hasVar_eq x).trans hb
          rw [Expr.subst_of_hasVar_false x v₁ _ hb₁, Expr.substSimpleExpr_of_hasVar_false hb]
          exact hc₂.toSimExpr
      · simp only [↓reduceIte]; exact hc₂.toSimExpr
    | .lam z hc_b =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      dsimp [Expr.subst, Expr.substSimpleExpr]
      refine .lam z ?_
      cases hzx : (z == x)
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
        cases hsz : s₂.hasVar z
        · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hcan
          refine hc_b.of_congrExpr_subst_substSimpleExpr hcan ?_ hval
          intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
          · exact hsz
          · exact hfree u hu'
        · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hcan
          have hb₁ : _ = false := (hc_b.hasVar_eq x).trans hcan
          rw [Expr.subst_of_hasVar_false x v₁ _ hb₁, Expr.substSimpleExpr_of_hasVar_false hcan]
          exact hc_b.toSimExpr
      · simp only [↓reduceIte]; exact hc_b.toSimExpr
    | .loop z hci hcb =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      dsimp [Expr.subst, Expr.substSimpleExpr]
      refine .loop z (hci.of_congrExpr_subst_substSimpleExpr hcan.1 hfree hval) ?_
      have hb := hcan.2
      cases hzx : (z == x)
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        cases hsz : s₂.hasVar z
        · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hb
          refine hcb.of_congrExpr_subst_substSimpleExpr hb ?_ hval
          intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
          · exact hsz
          · exact hfree u hu'
        · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hb
          have hb₁ : _ = false := (hcb.hasVar_eq x).trans hb
          rw [Expr.subst_of_hasVar_false x v₁ _ hb₁, Expr.substSimpleExpr_of_hasVar_false hb]
          exact hcb.toSimExpr
      · simp only [↓reduceIte]; exact hcb.toSimExpr
    | .matchSum (x₀ := x₀) (x₁ := x₁) hc hc₀ hc₁ =>
      simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hcan
      dsimp [Expr.subst, Expr.substSimpleExpr]
      refine .matchSum (hc.of_congrExpr_subst_substSimpleExpr hcan.1.1 hfree hval) ?_ ?_
      · have hb := hcan.1.2
        cases hzx : (x₀ == x)
        · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hb ⊢
          cases hsz : s₂.hasVar x₀
          · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hb
            refine hc₀.of_congrExpr_subst_substSimpleExpr hb ?_ hval
            intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
            · exact hsz
            · exact hfree u hu'
          · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hb
            have hb₁ : _ = false := (hc₀.hasVar_eq x).trans hb
            rw [Expr.subst_of_hasVar_false x v₁ _ hb₁, Expr.substSimpleExpr_of_hasVar_false hb]
            exact hc₀.toSimExpr
        · simp only [↓reduceIte]; exact hc₀.toSimExpr
      · have hb := hcan.2
        cases hzx : (x₁ == x)
        · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hb ⊢
          cases hsz : s₂.hasVar x₁
          · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hb
            refine hc₁.of_congrExpr_subst_substSimpleExpr hb ?_ hval
            intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
            · exact hsz
            · exact hfree u hu'
          · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hb
            have hb₁ : _ = false := (hc₁.hasVar_eq x).trans hb
            rw [Expr.subst_of_hasVar_false x v₁ _ hb₁, Expr.substSimpleExpr_of_hasVar_false hb]
            exact hc₁.toSimExpr
        · simp only [↓reduceIte]; exact hc₁.toSimExpr

  theorem CongrArgs.of_congrArgs_substList_substSimpleExprList {bound : List Var} {as₁ as₂ : List Expr}
      {s₂ : Expr} {x : Var} {v₁ : Val}
      (hcs : CongrArgs as₁ as₂) (hcan : Expr.canSubstSimpleExprList as₂ x s₂ = true)
      (hfree : ∀ u ∈ bound, s₂.hasVar u = false)
      (hval : ∀ {bound' : List Var}, (∀ u ∈ bound', s₂.hasVar u = false) → SimExpr bound' (.val v₁) s₂) :
      SimArgs bound (Expr.substList x v₁ as₁) (Expr.substSimpleExprList as₂ x s₂) := by
    match hcs with
    | .nil => exact .nil
    | .cons hc hcs =>
      simp only [Expr.canSubstSimpleExprList, Bool.and_eq_true] at hcan
      exact .cons (hc.of_congrExpr_subst_substSimpleExpr hcan.1 hfree hval)
        (hcs.of_congrArgs_substList_substSimpleExprList hcan.2 hfree hval)
end

mutual
  theorem StepEval.of_simExpr {prog₁ prog₂ : Prog} {n : Nat} {e₁ e₂ : Expr} {res₁ : Result}
      (hprog : SimProg prog₁ prog₂) (hsim : SimExpr [] e₁ e₂) (heval : StepEval prog₁ n e₁ res₁) (hne : res₁ ≠ .div) :
      ∃ res₂, StepEval prog₂ n e₂ res₂ ∧ SimResult res₁ res₂ := match heval with
    | .zero _ => by
      exact (hne rfl).elim
    | .val m v => by
      obtain ⟨v₂, he₂, hv⟩ := stepEval_of_simExpr_val m hsim
      exact ⟨.val v₂, he₂, .val hv⟩
    | .lam m x body => by
      cases hsim with
      | lam _ hb => exact ⟨.val (.lam x _), .lam m x _, .val (.lam x hb)⟩
    | .panic m => by
      cases hsim with
      | panic => exact ⟨.panic, .panic m, .panic⟩
    | .unopVal he hop => by
      cases hsim with
      | unop _ he_sim =>
        obtain ⟨res_e, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          obtain ⟨v₂', hop₂, hv'⟩ := evalUnOp_sim hv hop
          exact ⟨.val v₂', .unopVal he₂ hop₂, .val hv'⟩
    | .unopAbort he habort => by
      cases hsim with
      | unop _ he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .unopAbort he₂ (hre.isAbort habort), hre⟩
    | .binopVal he₀ he₁ hop => by
      cases hsim with
      | binop _ he₀_sim he₁_sim =>
        obtain ⟨res₀, he₀₂, hre₀⟩ := StepEval.of_simExpr hprog he₀_sim he₀ nofun
        cases hre₀ with
        | val hv₀ =>
          obtain ⟨res₁, he₁₂, hre₁⟩ := StepEval.of_simExpr hprog he₁_sim he₁ nofun
          cases hre₁ with
          | val hv₁ =>
            obtain ⟨v₂', hop₂, hv'⟩ := evalBinOp_sim hv₀ hv₁ hop
            exact ⟨.val v₂', .binopVal he₀₂ he₁₂ hop₂, .val hv'⟩
    | .binopAbortLeft he₀ habort => by
      cases hsim with
      | binop _ he₀_sim he₁_sim =>
        obtain ⟨res₂, he₀₂, hre⟩ := StepEval.of_simExpr hprog he₀_sim he₀ hne
        exact ⟨res₂, .binopAbortLeft he₀₂ (hre.isAbort habort), hre⟩
    | .binopAbortRight he₀ he₁ habort => by
      cases hsim with
      | binop _ he₀_sim he₁_sim =>
        obtain ⟨res₀, he₀₂, hre₀⟩ := StepEval.of_simExpr hprog he₀_sim he₀ nofun
        cases hre₀ with
        | val hv₀ =>
          obtain ⟨res₂, he₁₂, hre⟩ := StepEval.of_simExpr hprog he₁_sim he₁ hne
          exact ⟨res₂, .binopAbortRight he₀₂ he₁₂ (hre.isAbort habort), hre⟩
    | .pairVal he₀ he₁ => by
      cases hsim with
      | pair he₀_sim he₁_sim =>
        obtain ⟨res₀, he₀₂, hre₀⟩ := StepEval.of_simExpr hprog he₀_sim he₀ nofun
        cases hre₀ with
        | val hv₀ =>
          obtain ⟨res₁, he₁₂, hre₁⟩ := StepEval.of_simExpr hprog he₁_sim he₁ nofun
          cases hre₁ with
          | val hv₁ =>
            exact ⟨.val (.pair _ _), .pairVal he₀₂ he₁₂, .val (.pair hv₀ hv₁)⟩
    | .pairAbortLeft he₀ habort => by
      cases hsim with
      | pair he₀_sim he₁_sim =>
        obtain ⟨res₂, he₀₂, hre⟩ := StepEval.of_simExpr hprog he₀_sim he₀ hne
        exact ⟨res₂, .pairAbortLeft he₀₂ (hre.isAbort habort), hre⟩
    | .pairAbortRight he₀ he₁ habort => by
      cases hsim with
      | pair he₀_sim he₁_sim =>
        obtain ⟨res₀, he₀₂, hre₀⟩ := StepEval.of_simExpr hprog he₀_sim he₀ nofun
        cases hre₀ with
        | val hv₀ =>
          obtain ⟨res₂, he₁₂, hre⟩ := StepEval.of_simExpr hprog he₁_sim he₁ hne
          exact ⟨res₂, .pairAbortRight he₀₂ he₁₂ (hre.isAbort habort), hre⟩
    | .fstVal (n := m) he => by
      cases hsim with
      | fst he_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | pair hv₀ hv₁ =>
            exact ⟨.val _, .fstVal he₂, .val hv₀⟩
      | redFstPair hp_sim _ =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | pair hv₀ _ =>
            cases he₂ with
            | pairVal he₂₀ _ => exact ⟨.val _, he₂₀, .val hv₀⟩
            | pairAbortLeft _ ha => cases ha
            | pairAbortRight _ _ ha => cases ha
      | redFstValPair hp_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he nofun
        have hinv := stepEval_val_inv he₂
        subst hinv
        cases hre with
        | val hv =>
          cases hv with
          | pair hv₀ _ => exact ⟨.val _, .val m _, .val hv₀⟩
    | .fstAbort he habort => by
      cases hsim with
      | fst he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .fstAbort he₂ (hre.isAbort habort), hre⟩
      | redFstPair hp_sim hs₁ =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he hne
        cases res₁ with
        | val _ => cases habort
        | div => exact (hne rfl).elim
        | panic =>
          cases hre
          cases he₂ with
          | pairAbortLeft he₂₀ _ => exact ⟨.panic, he₂₀, .panic⟩
          | pairAbortRight _ he₂₁ _ => exact (not_stepEval_isSimple_panic hs₁ he₂₁).elim
      | redFstValPair hp_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he hne
        exact (not_stepEval_val_abort he₂ (hre.isAbort habort)).elim
    | .sndVal (n := m) he => by
      cases hsim with
      | snd he_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | pair hv₀ hv₁ =>
            exact ⟨.val _, .sndVal he₂, .val hv₁⟩
      | redSndPair hp_sim _ =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | pair _ hv₁ =>
            cases he₂ with
            | pairVal _ he₂₁ => exact ⟨.val _, he₂₁, .val hv₁⟩
            | pairAbortLeft _ ha => cases ha
            | pairAbortRight _ _ ha => cases ha
      | redSndValPair hp_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he nofun
        have hinv := stepEval_val_inv he₂
        subst hinv
        cases hre with
        | val hv =>
          cases hv with
          | pair _ hv₁ => exact ⟨.val _, .val m _, .val hv₁⟩
    | .sndAbort he habort => by
      cases hsim with
      | snd he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .sndAbort he₂ (hre.isAbort habort), hre⟩
      | redSndPair hp_sim hs₀ =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he hne
        cases res₁ with
        | val _ => cases habort
        | div => exact (hne rfl).elim
        | panic =>
          cases hre
          cases he₂ with
          | pairAbortLeft he₂₀ _ => exact (not_stepEval_isSimple_panic hs₀ he₂₀).elim
          | pairAbortRight _ he₂₁ _ => exact ⟨.panic, he₂₁, .panic⟩
      | redSndValPair hp_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog hp_sim he hne
        exact (not_stepEval_val_abort he₂ (hre.isAbort habort)).elim
    | .inlVal he => by
      cases hsim with
      | inl he_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          exact ⟨.val (.inl _), .inlVal he₂, .val (.inl hv)⟩
    | .inlAbort he habort => by
      cases hsim with
      | inl he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .inlAbort he₂ (hre.isAbort habort), hre⟩
    | .inrVal he => by
      cases hsim with
      | inr he_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          exact ⟨.val (.inr _), .inrVal he₂, .val (.inr hv)⟩
    | .inrAbort he habort => by
      cases hsim with
      | inr he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .inrAbort he₂ (hre.isAbort habort), hre⟩
    | .matchInl (x₀ := x₀) (x₁ := x₁) (e₀ := e₀) (e₁ := e₁) he hbranch => by
      cases hsim with
      | matchSum he_sim he₀_sim he₁_sim =>
        obtain ⟨res_e, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | inl hv =>
            obtain ⟨res₂, hbranch₂, hr⟩ :=
              StepEval.of_simExpr hprog (SimExpr.subst_top x₀ he₀_sim hv) hbranch hne
            exact ⟨res₂, .matchInl he₂ hbranch₂, hr⟩
    | .matchInr (x₀ := x₀) (x₁ := x₁) (e₀ := e₀) (e₁ := e₁) he hbranch => by
      cases hsim with
      | matchSum he_sim he₀_sim he₁_sim =>
        obtain ⟨res_e, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | inr hv =>
            obtain ⟨res₂, hbranch₂, hr⟩ :=
              StepEval.of_simExpr hprog (SimExpr.subst_top x₁ he₁_sim hv) hbranch hne
            exact ⟨res₂, .matchInr he₂ hbranch₂, hr⟩
    | .matchAbort he habort => by
      cases hsim with
      | matchSum he_sim he₀_sim he₁_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .matchAbort he₂ (hre.isAbort habort), hre⟩
    | .iteTrue hc ht => by
      cases hsim with
      | ite hc_sim ht_sim hee_sim =>
        obtain ⟨res_c, hc₂, hrc⟩ := StepEval.of_simExpr hprog hc_sim hc nofun
        cases hrc with
        | val hvc =>
          cases hvc with
          | lit =>
            obtain ⟨res₂, ht₂, hrt⟩ := StepEval.of_simExpr hprog ht_sim ht hne
            exact ⟨res₂, .iteTrue hc₂ ht₂, hrt⟩
    | .iteFalse hc he => by
      cases hsim with
      | ite hc_sim ht_sim hee_sim =>
        obtain ⟨res_c, hc₂, hrc⟩ := StepEval.of_simExpr hprog hc_sim hc nofun
        cases hrc with
        | val hvc =>
          cases hvc with
          | lit =>
            obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog hee_sim he hne
            exact ⟨res₂, .iteFalse hc₂ he₂, hre⟩
    | .iteAbort hc habort => by
      cases hsim with
      | ite hc_sim ht_sim hee_sim =>
        obtain ⟨res₂, hc₂, hrc⟩ := StepEval.of_simExpr hprog hc_sim hc hne
        exact ⟨res₂, .iteAbort hc₂ (hrc.isAbort habort), hrc⟩
    | .loopBreak (x_acc := x) hinit hbody => by
      cases hsim with
      | loop _ hei_sim heb_sim =>
        obtain ⟨res_i, hinit₂, hri⟩ := StepEval.of_simExpr hprog hei_sim hinit nofun
        cases hri with
        | val hvi =>
          obtain ⟨res_b, hbody₂, hrb⟩ :=
            StepEval.of_simExpr hprog (SimExpr.subst_top x heb_sim hvi) hbody nofun
          cases hrb with
          | val hvb =>
            cases hvb with
            | inr hv_out =>
              exact ⟨.val _, .loopBreak hinit₂ hbody₂, .val hv_out⟩
    | .loopContinue (x_acc := x) hinit hbody hrest => by
      cases hsim with
      | loop _ hei_sim heb_sim =>
        obtain ⟨res_i, hinit₂, hri⟩ := StepEval.of_simExpr hprog hei_sim hinit nofun
        cases hri with
        | val hvi =>
          obtain ⟨res_b, hbody₂, hrb⟩ :=
            StepEval.of_simExpr hprog (SimExpr.subst_top x heb_sim hvi) hbody nofun
          cases hrb with
          | val hvb =>
            cases hvb with
            | inl hv_next =>
              obtain ⟨res₂, hrest₂, hr⟩ :=
                StepEval.of_simExpr hprog (.loop x (.val hv_next) heb_sim) hrest hne
              exact ⟨res₂, .loopContinue hinit₂ hbody₂ hrest₂, hr⟩
    | .loopInitAbort (x_acc := x) hinit habort => by
      cases hsim with
      | loop _ hei_sim heb_sim =>
        obtain ⟨res₂, hinit₂, hr⟩ := StepEval.of_simExpr hprog hei_sim hinit hne
        exact ⟨res₂, .loopInitAbort hinit₂ (hr.isAbort habort), hr⟩
    | .loopBodyAbort (x_acc := x) hinit hbody habort => by
      cases hsim with
      | loop _ hei_sim heb_sim =>
        obtain ⟨res_i, hinit₂, hri⟩ := StepEval.of_simExpr hprog hei_sim hinit nofun
        cases hri with
        | val hvi =>
          obtain ⟨res₂, hbody₂, hr⟩ :=
            StepEval.of_simExpr hprog (SimExpr.subst_top x heb_sim hvi) hbody hne
          exact ⟨res₂, .loopBodyAbort hinit₂ hbody₂ (hr.isAbort habort), hr⟩
    | .callVal (fn := fn) (fd := fd) (vs := vs) hargs hfind hlen hbody => by
      cases hsim with
      | call _ has_sim =>
        obtain ⟨res_args, hargs₂, hras⟩ := StepEvalArgs.of_simArgs hprog has_sim hargs trivial
        cases hras with
        | @val _ vs₂ hvs =>
          have hfd_find : ∃ fd₂, prog₂.findFun? fn = some fd₂ ∧ SimFunDecl fd fd₂ := by
            have hp := hprog fn; rw [hfind] at hp
            cases h : prog₂.findFun? fn with
            | none => rw [h] at hp; contradiction
            | some fd₂ => rw [h] at hp; exact ⟨fd₂, rfl, hp⟩
          obtain ⟨fd₂, hfind₂, hsim_fd⟩ := hfd_find
          have hlen₂ : fd₂.params.length = vs₂.length := by
            rw [← hsim_fd.params_eq, hlen, hvs.length_eq]
          have hpar : fd.params.map Prod.fst = fd₂.params.map Prod.fst := by
            rw [hsim_fd.params_eq]
          have hlen_par : (fd.params.map Prod.fst).length = vs.length := by
            rw [List.length_map, hlen]
          have hbody_sim : SimExpr [] (fd.body.substMany ((fd.params.map Prod.fst).zip vs))
                                      (fd₂.body.substMany ((fd₂.params.map Prod.fst).zip vs₂)) := by
            have hsub := SimExpr.substMany hvs hlen_par hsim_fd.body_sim
            exact hpar ▸ hsub
          obtain ⟨res₂, hbody₂, hr⟩ := StepEval.of_simExpr hprog hbody_sim hbody hne
          exact ⟨res₂, .callVal hargs₂ hfind₂ hlen₂ hbody₂, hr⟩
    | .callAbortArgs (fn := fn) hargs => by
      cases hsim with
      | call _ has_sim =>
        obtain ⟨res_args, hargs₂, hras⟩ :=
          StepEvalArgs.of_simArgs hprog has_sim hargs (by intro h; cases h; exact hne rfl)
        cases hras with
        | abort hr =>
          exact ⟨_, .callAbortArgs hargs₂, hr⟩
    | .letVal (x := x) he₁ he₂ => by
      cases hsim with
      | letIn _ ha_sim hb_sim =>
        obtain ⟨res_a, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ nofun
        cases hra with
        | val hva =>
          obtain ⟨res₂, hb₂, hrb⟩ :=
            StepEval.of_simExpr hprog (SimExpr.subst_top x hb_sim hva) he₂ hne
          exact ⟨res₂, .letVal ha₂ hb₂, hrb⟩
      | redLetSimple _ ha_sim hs₂ hcan hcongr_b =>
        obtain ⟨res_a, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ nofun
        cases hra with
        | val hva =>
          have hsub_sim : SimExpr [] _ _ :=
            hcongr_b.of_congrExpr_subst_substSimpleExpr hcan (by intro _ hu; cases hu)
              (fun hf => simExpr_val_of_stepEval_simple hs₂ ha₂ hva hf)
          obtain ⟨res₂, hb₂, hrb⟩ := StepEval.of_simExpr hprog hsub_sim he₂ hne
          exact ⟨res₂, hb₂, hrb⟩
    | .letAbort he₁ habort => by
      cases hsim with
      | letIn _ ha_sim _ =>
        obtain ⟨res₂, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ hne
        exact ⟨res₂, .letAbort ha₂ (hra.isAbort habort), hra⟩
      | redLetSimple _ ha_sim hs₂ _ _ =>
        obtain ⟨res₂, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ hne
        cases res₁ with
        | val _ => cases habort
        | div => exact (hne rfl).elim
        | panic =>
          cases hra
          exact (not_stepEval_isSimple_panic hs₂ ha₂).elim
    | .appVal (x := x) hef hea hbody => by
      cases hsim with
      | app hf_sim ha_sim =>
        obtain ⟨res_f, hef₂, hrf⟩ := StepEval.of_simExpr hprog hf_sim hef nofun
        cases hrf with
        | val hvf =>
          cases hvf with
          | lam _ hb_sim =>
            obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
            cases hra with
            | val hva =>
              obtain ⟨res₂, hbody₂, hr⟩ :=
                StepEval.of_simExpr hprog (SimExpr.subst_top x hb_sim hva) hbody hne
              exact ⟨res₂, .appVal hef₂ hea₂ hbody₂, hr⟩
      | redAppSimple y hcongr_b ha_sim hs₂ hcan =>
        obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
        have hf_inv := stepEval_lam_inv hef
        injection hf_inv with hf_val
        injection hf_val with hyx hb_eq
        rw [← hyx] at hcan
        rw [← hb_eq] at hcongr_b
        cases hra with
        | val hva =>
          have hsub_sim : SimExpr [] _ _ :=
            hcongr_b.of_congrExpr_subst_substSimpleExpr hcan (by intro _ hu; cases hu)
              (fun hf => simExpr_val_of_stepEval_simple hs₂ hea₂ hva hf)
          rw [← hyx]
          obtain ⟨res₂, hbody₂, hr⟩ := StepEval.of_simExpr hprog hsub_sim hbody hne
          have hne₂ : res₂ ≠ .div := by rintro rfl; cases hr; exact hne rfl
          exact ⟨res₂, StepEval.mono_fuel (Nat.le_succ _) hbody₂ hne₂, hr⟩
      | redAppToLet y hcongr_b ha_sim =>
        obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
        have hf_inv := stepEval_lam_inv hef
        injection hf_inv with hf_val
        injection hf_val with hyx hb_eq
        rw [← hb_eq] at hcongr_b
        cases hra with
        | val hva =>
          obtain ⟨res₂, hbody₂, hr⟩ :=
            StepEval.of_simExpr hprog (hcongr_b.subst x hva).toSimExpr hbody hne
          have hne₂ : res₂ ≠ .div := by rintro rfl; cases hr; exact hne rfl
          rw [← hyx]
          exact ⟨res₂, .letVal hea₂ (StepEval.mono_fuel (Nat.le_succ _) hbody₂ hne₂), hr⟩
      | redAppId y ha_sim =>
        obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
        have hf_inv := stepEval_lam_inv hef
        injection hf_inv with hf_val
        injection hf_val with hyx hb_eq
        simp only [hb_eq, ← hyx, Expr.subst, beq_self_eq_true, ↓reduceIte] at hbody
        cases hbody with
        | zero => exact (hne rfl).elim
        | val _ _ => exact ⟨res₂, hea₂, hra⟩
    | .appAbortFn hef habort => by
      cases hsim with
      | app hf_sim _ =>
        obtain ⟨res₂, hef₂, hr⟩ := StepEval.of_simExpr hprog hf_sim hef hne
        exact ⟨res₂, .appAbortFn hef₂ (hr.isAbort habort), hr⟩
      | redAppSimple _ _ _ _ _ | redAppToLet _ _ _ | redAppId _ _ =>
        exact (not_stepEval_lam_abort hef habort).elim
    | .appAbortArg hef hea habort => by
      cases hsim with
      | app hf_sim ha_sim =>
        obtain ⟨res_f, hef₂, hrf⟩ := StepEval.of_simExpr hprog hf_sim hef nofun
        cases hrf with
        | val hvf =>
          obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
          exact ⟨res₂, .appAbortArg hef₂ hea₂ (hra.isAbort habort), hra⟩
      | redAppSimple _ _ ha_sim hs₂ _ =>
        obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        cases res₁ with
        | val _ => cases habort
        | div => exact (hne rfl).elim
        | panic =>
          cases hra
          exact (not_stepEval_isSimple_panic hs₂ hea₂).elim
      | redAppToLet _ _ ha_sim =>
        obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        exact ⟨res₂, .letAbort hea₂ (hra.isAbort habort), hra⟩
      | redAppId _ ha_sim =>
        obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        exact ⟨res₂, hea₂, hra⟩

  theorem StepEvalArgs.of_simArgs {prog₁ prog₂ : Prog} {n : Nat} {args₁ args₂ : List Expr} {res₁ : Result ⊕ List Val}
      (hprog : SimProg prog₁ prog₂) (hsim : SimArgs [] args₁ args₂) (heval : StepEvalArgs prog₁ n args₁ res₁)
      (hne : match res₁ with | .inl r => r ≠ .div | .inr _ => True) :
      ∃ res₂, StepEvalArgs prog₂ n args₂ res₂ ∧ SimArgsResult res₁ res₂ := match heval with
    | .nil m => by
      cases hsim with
      | nil => exact ⟨.inr [], .nil m, .val .nil⟩
    | .consVal he hes => by
      cases hsim with
      | cons he_sim hes_sim =>
        obtain ⟨res_e, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          obtain ⟨res_es, hes₂, hres⟩ := StepEvalArgs.of_simArgs hprog hes_sim hes trivial
          cases hres with
          | val hvs =>
            exact ⟨.inr (_ :: _), .consVal he₂ hes₂, .val (.cons hv hvs)⟩
    | .consAbortHead he habort => by
      cases hsim with
      | cons he_sim hes_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨.inl res₂, .consAbortHead he₂ (hre.isAbort habort), .abort hre⟩
    | .consAbortTail he hes => by
      cases hsim with
      | cons he_sim hes_sim =>
        obtain ⟨res_e, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          obtain ⟨res_es, hes₂, hres⟩ := StepEvalArgs.of_simArgs hprog hes_sim hes hne
          cases hres with
          | abort hres' =>
            exact ⟨.inl _, .consAbortTail he₂ hes₂, .abort hres'⟩
end

/-! ## Multi-Step Simulation Closures and Top-Level Semantic Preservation Theorems -/

inductive SimValStar : Val → Val → Prop where
  | refl (v : Val) : SimValStar v v
  | step {v₁ v₂ v₃ : Val} : SimVal v₁ v₂ → SimValStar v₂ v₃ → SimValStar v₁ v₃

inductive SimResultStar : Result → Result → Prop where
  | val {v₁ v₂ : Val} : SimValStar v₁ v₂ → SimResultStar (.val v₁) (.val v₂)
  | panic : SimResultStar .panic .panic
  | div : SimResultStar .div .div

theorem SimResultStar.of_step {r₁ r₂ r₃ : Result}
    (h₁₂ : SimResult r₁ r₂) (h₂₃ : SimResultStar r₂ r₃) :
    SimResultStar r₁ r₃ := by
  cases h₁₂ with
  | val hv =>
    cases h₂₃ with
    | val hvs => exact .val (.step hv hvs)
  | panic =>
    cases h₂₃; exact .panic
  | div =>
    cases h₂₃; exact .div

theorem StepEval.of_simExprN {k : Nat} {prog₁ prog₂ : Prog} {n : Nat} {e₁ e₂ : Expr} {res₁ : Result}
    (hprog : SimProgN k prog₁ prog₂) (hsim : SimExprN [] k e₁ e₂)
    (heval : StepEval prog₁ n e₁ res₁) (hne : res₁ ≠ .div) :
    ∃ res₂, StepEval prog₂ n e₂ res₂ ∧ SimResultStar res₁ res₂ := by
  induction k generalizing prog₁ e₁ res₁ with
  | zero =>
    cases hprog
    cases hsim
    refine ⟨res₁, heval, ?_⟩
    cases res₁ with
    | val v => exact .val (.refl v)
    | panic => exact .panic
    | div => exact .div
  | succ k ih =>
    cases hprog with
    | step hp_step hp_rest =>
      cases hsim with
      | step he_step he_rest =>
        obtain ⟨res_mid, heval_mid, hr_step⟩ := StepEval.of_simExpr hp_step he_step heval hne
        have hne_mid : res_mid ≠ .div := by
          cases hr_step with
          | val _ => nofun
          | panic => nofun
          | div => exact (hne rfl).elim
        obtain ⟨res₂, heval₂, hr_rest⟩ := ih hp_rest he_rest heval_mid hne_mid
        exact ⟨res₂, heval₂, SimResultStar.of_step hr_step hr_rest⟩

/-- Full recursive semantic evaluation preservation for `simplifyHead`:
if `e` evaluates to non-diverging result `res₁` in `prog`,
then `simplifyHead e` evaluates to a simulated result in `prog`. -/
theorem stepEval_simplifyHead {prog : Prog} {n : Nat} {e : Expr} {res₁ : Result}
    (heval : StepEval prog n e res₁) (hne : res₁ ≠ .div) :
    ∃ res₂, StepEval prog n (simplifyHead e) res₂ ∧ SimResultStar res₁ res₂ := by
  obtain ⟨ke, hke⟩ := simExprN_simplifyHead (bound := []) e
  exact StepEval.of_simExprN ((SimProgN.zero prog).mono (Nat.zero_le ke)) hke heval hne

theorem stepEval_simplifyHead_val_sim {prog : Prog} {n : Nat} {e : Expr} {v₁ : Val}
    (heval : StepEval prog n e (.val v₁)) :
    ∃ v₂, StepEval prog n (simplifyHead e) (.val v₂) ∧ SimValStar v₁ v₂ := by
  obtain ⟨res₂, heval₂, hr⟩ := stepEval_simplifyHead heval nofun
  cases hr with
  | val hv => exact ⟨_, heval₂, hv⟩

/-- Full recursive semantic evaluation preservation:
if `e` evaluates to non-diverging result `res₁` in `prog`,
then `simplify e` evaluates to a simulated result in `simplifyProg prog`. -/
theorem stepEval_simplify {prog : Prog} {n : Nat} {e : Expr} {res₁ : Result}
    (heval : StepEval prog n e res₁) (hne : res₁ ≠ .div) :
    ∃ res₂, StepEval (simplifyProg prog) n (simplify e) res₂ ∧ SimResultStar res₁ res₂ := by
  obtain ⟨kp, hkp⟩ := simProgN_simplifyProg prog
  obtain ⟨ke, hke⟩ := simExprN_simplify (bound := []) e
  exact StepEval.of_simExprN
    (hkp.mono (Nat.le_max_left kp ke))
    (hke.mono (Nat.le_max_right kp ke))
    heval hne

/-- When `e` evaluates to value `v₁`, `simplify e` evaluates to a simulated value `v₂`. -/
theorem stepEval_simplify_val_sim {prog : Prog} {n : Nat} {e : Expr} {v₁ : Val}
    (heval : StepEval prog n e (.val v₁)) :
    ∃ v₂, StepEval (simplifyProg prog) n (simplify e) (.val v₂) ∧ SimValStar v₁ v₂ := by
  obtain ⟨res₂, heval₂, hr⟩ := stepEval_simplify heval nofun
  cases hr with
  | val hv => exact ⟨_, heval₂, hv⟩

/-- Predicate characterizing values that contain no lambda abstractions (e.g. primitives, pairs of primitives). -/
def Val.hasNoLam : Val → Prop
  | .lit _ => True
  | .pair v₀ v₁ => v₀.hasNoLam ∧ v₁.hasNoLam
  | .inl v => v.hasNoLam
  | .inr v => v.hasNoLam
  | .lam _ _ => False

theorem SimVal.eq_of_hasNoLam : ∀ {v₁ v₂ : Val}, SimVal v₁ v₂ → v₁.hasNoLam → v₁ = v₂
  | .lit _, _, .lit _, _ => rfl
  | .pair _ _, _, .pair h₀ h₁, hnolam => by
    dsimp [Val.hasNoLam] at hnolam
    rw [SimVal.eq_of_hasNoLam h₀ hnolam.1, SimVal.eq_of_hasNoLam h₁ hnolam.2]
  | .inl _, _, .inl h, hnolam => by
    dsimp [Val.hasNoLam] at hnolam
    rw [SimVal.eq_of_hasNoLam h hnolam]
  | .inr _, _, .inr h, hnolam => by
    dsimp [Val.hasNoLam] at hnolam
    rw [SimVal.eq_of_hasNoLam h hnolam]
  | .lam _ _, _, .lam _ _, hnolam => by
    contradiction

theorem SimValStar.eq_of_hasNoLam {v₁ v₂ : Val} (h : SimValStar v₁ v₂) (hnolam : v₁.hasNoLam) :
    v₁ = v₂ := by
  induction h with
  | refl _ => rfl
  | step h₁₂ _ ih =>
    have heq := SimVal.eq_of_hasNoLam h₁₂ hnolam
    subst heq
    exact ih hnolam

theorem stepEval_simplifyHead_val_of_hasNoLam {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (heval : StepEval prog n e (.val v)) (hnolam : v.hasNoLam) :
    StepEval prog n (simplifyHead e) (.val v) := by
  obtain ⟨v₂, heval₂, hv⟩ := stepEval_simplifyHead_val_sim heval
  have heq := SimValStar.eq_of_hasNoLam hv hnolam
  subst heq
  exact heval₂

/-- When `e` evaluates to a non-lambda value `v` (e.g. int, bool, unit, pair),
`simplify e` evaluates to the EXACT SAME value `v`. -/
theorem stepEval_simplify_val_of_hasNoLam {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (heval : StepEval prog n e (.val v)) (hnolam : v.hasNoLam) :
    StepEval (simplifyProg prog) n (simplify e) (.val v) := by
  obtain ⟨v₂, heval₂, hv⟩ := stepEval_simplify_val_sim heval
  have heq := SimValStar.eq_of_hasNoLam hv hnolam
  subst heq
  exact heval₂

/-- When `e` evaluates to panic, `simplify e` also evaluates to panic. -/
theorem stepEval_simplify_panic {prog : Prog} {n : Nat} {e : Expr}
    (heval : StepEval prog n e .panic) :
    StepEval (simplifyProg prog) n (simplify e) .panic := by
  obtain ⟨res₂, heval₂, hr⟩ := stepEval_simplify heval nofun
  cases hr with
  | panic => exact heval₂

/-- A program evaluating to a value cannot evaluate to panic after simplification. -/
theorem not_stepEval_panic_of_simplify_val {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (heval : StepEval prog n e (.val v)) :
    ¬ StepEval (simplifyProg prog) n (simplify e) .panic := by
  intro hpanic
  obtain ⟨res₂, heval₂, hr⟩ := stepEval_simplify heval nofun
  cases hr with
  | val hv =>
    have hdet := StepEval.deterministic heval₂ hpanic
    contradiction

end LeanDev.HLLC
