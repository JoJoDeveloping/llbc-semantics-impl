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

/-- When `Expr.substSimple x e₁ e₂ = some e'` and `e₁` evaluates to `res₁`,
    `.letIn x e₁ e₂` evaluates identically to `e'`. -/
theorem semEquiv_letIn_substSimple {prog : Prog} {n : Nat} {x : Var} {e₁ e₂ e' : Expr} {res₁ : Result}
    (he₁ : StepEval prog (n + 1) e₁ res₁)
    (hsub : Expr.substSimple x e₁ e₂ = some e') :
    SemEquiv prog (n + 1) (.letIn x e₁ e₂) e' := by
  cases e₁ with
  | val v =>
    simp [Expr.substSimple] at hsub
    subst hsub
    exact semEquiv_letIn_val prog n x v e₂
  | var y =>
    exfalso
    exact not_stepEval_var he₁
  | unop _ _ | binop _ _ _ | pair _ _ | fst _ | snd _ | inl _ | inr _
  | matchSum _ _ _ _ _ | ite _ _ _ | letIn _ _ _ | lam _ _ | app _ _
  | call _ _ | loop _ _ _ | panic =>
    simp [Expr.substSimple] at hsub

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

/-! ## Stage 1: `simplifyHead` Preserves Evaluation -/

/-- Non-aborting evaluation is preserved by `simplifyHead`. -/
theorem stepEval_simplifyHead {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (he : StepEval prog (n + 1) e (.val v)) :
    StepEval prog (n + 1) (simplifyHead e) (.val v) := by
  dsimp only [simplifyHead]
  split
  · rename_i x e₁ e₂
    split
    · rename_i hsim
      cases e₁ with
      | val v₁ =>
        dsimp [Expr.substSimple]
        exact (semEquiv_letIn_val prog n x v₁ e₂).stepEval_iff.mp he
      | var y =>
        exfalso
        cases he with
        | letVal he₁ _ => exact not_stepEval_var he₁
        | letAbort he₁ hab => exact not_stepEval_var he₁
      | _ => contradiction
    · exact he
  · rename_i x body ea
    split
    · rename_i hsim
      cases ea with
      | val va =>
        dsimp [Expr.substSimple]
        have hred := stepEval_app_lam_val.mp he
        exact StepEval.mono_fuel (Nat.le_succ n) hred (by intro h; cases h)
      | var y =>
        exfalso
        cases he with
        | appVal _ hea _ => exact not_stepEval_var hea
        | appAbortFn hef hab =>
          have hf := stepEval_lam_inv hef; cases hf; cases hab
        | appAbortArg _ hea hab => exact not_stepEval_var hea
      | _ => contradiction
    · cases body with
      | var y =>
        dsimp only
        split
        · rename_i heq
          have heq' : y = x := beq_iff_eq.mp heq
          subst heq'
          cases he with
          | appVal hef hea hbody =>
            have hf := stepEval_lam_inv hef; cases hf
            rw [subst_var_same] at hbody
            cases hbody with
            | val _ _ => exact hea
          | appAbortFn hef hab =>
            have hf := stepEval_lam_inv hef; cases hf; cases hab
          | appAbortArg _ _ hab => cases hab
        · exact he
      | _ => exact he
  · exact he

/-! ## Stage 2: Recursive Lifting - `simplify` Preserves Evaluation -/

theorem stepEval_simplify_unop {prog : Prog} {n : Nat} {op : UnOp} {e : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.unop op (simplify e)) (.val v)) :
    StepEval prog (n + 1) (simplify (.unop op e)) (.val v) := by
  unfold simplify
  exact stepEval_simplifyHead h

theorem stepEval_simplify_binop {prog : Prog} {n : Nat} {op : BinOp} {e₀ e₁ : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.binop op (simplify e₀) (simplify e₁)) (.val v)) :
    StepEval prog (n + 1) (simplify (.binop op e₀ e₁)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_pair {prog : Prog} {n : Nat} {e₀ e₁ : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.pair (simplify e₀) (simplify e₁)) (.val v)) :
    StepEval prog (n + 1) (simplify (.pair e₀ e₁)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_fst {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.fst (simplify e)) (.val v)) :
    StepEval prog (n + 1) (simplify (.fst e)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_snd {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.snd (simplify e)) (.val v)) :
    StepEval prog (n + 1) (simplify (.snd e)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_inl {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.inl (simplify e)) (.val v)) :
    StepEval prog (n + 1) (simplify (.inl e)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_inr {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.inr (simplify e)) (.val v)) :
    StepEval prog (n + 1) (simplify (.inr e)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_ite {prog : Prog} {n : Nat} {ec et ee : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.ite (simplify ec) (simplify et) (simplify ee)) (.val v)) :
    StepEval prog (n + 1) (simplify (.ite ec et ee)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_letIn {prog : Prog} {n : Nat} {x : Var} {e₁ e₂ : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.letIn x (simplify e₁) (simplify e₂)) (.val v)) :
    StepEval prog (n + 1) (simplify (.letIn x e₁ e₂)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_app {prog : Prog} {n : Nat} {ef ea : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.app (simplify ef) (simplify ea)) (.val v)) :
    StepEval prog (n + 1) (simplify (.app ef ea)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_matchSum {prog : Prog} {n : Nat} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {v : Val}
    (h : StepEval prog (n + 1) (.matchSum (simplify e) x₀ (simplify e₀) x₁ (simplify e₁)) (.val v)) :
    StepEval prog (n + 1) (simplify (.matchSum e x₀ e₀ x₁ e₁)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_loop {prog : Prog} {n : Nat} {e_init e_body : Expr} {x_acc : Var} {v : Val}
    (h : StepEval prog (n + 1) (.loop (simplify e_init) x_acc (simplify e_body)) (.val v)) :
    StepEval prog (n + 1) (simplify (.loop e_init x_acc e_body)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_lam {prog : Prog} {n : Nat} {x : Var} {body : Expr} {v : Val}
    (h : StepEval prog (n + 1) (.lam x (simplify body)) (.val v)) :
    StepEval prog (n + 1) (simplify (.lam x body)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_call {prog : Prog} {n : Nat} {fn : LeanDev.LLBC.FunName} {args : List Expr} {v : Val}
    (h : StepEval prog (n + 1) (.call fn (args.map simplify)) (.val v)) :
    StepEval prog (n + 1) (simplify (.call fn args)) (.val v) := by
  unfold simplify; exact stepEval_simplifyHead h

theorem stepEval_simplify_val {prog : Prog} {n : Nat} {v : Val} :
    StepEval prog (n + 1) (simplify (.val v)) (.val v) := by
  unfold simplify; exact .val n v

/-! ## Syntactic Parallel Reduction (`SimExpr`, `SimVal`, `SimArgs`) -/

mutual
  inductive SimExpr : Expr → Expr → Prop where
    | val {v₁ v₂ : Val} : SimVal v₁ v₂ → SimExpr (.val v₁) (.val v₂)
    | var (x : Var) : SimExpr (.var x) (.var x)
    | panic : SimExpr .panic .panic
    | unop (op : UnOp) {e₁ e₂ : Expr} : SimExpr e₁ e₂ → SimExpr (.unop op e₁) (.unop op e₂)
    | binop (op : BinOp) {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        SimExpr e₁₀ e₂₀ → SimExpr e₁₁ e₂₁ → SimExpr (.binop op e₁₀ e₁₁) (.binop op e₂₀ e₂₁)
    | pair {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        SimExpr e₁₀ e₂₀ → SimExpr e₁₁ e₂₁ → SimExpr (.pair e₁₀ e₁₁) (.pair e₂₀ e₂₁)
    | fst {e₁ e₂ : Expr} : SimExpr e₁ e₂ → SimExpr (.fst e₁) (.fst e₂)
    | snd {e₁ e₂ : Expr} : SimExpr e₁ e₂ → SimExpr (.snd e₁) (.snd e₂)
    | inl {e₁ e₂ : Expr} : SimExpr e₁ e₂ → SimExpr (.inl e₁) (.inl e₂)
    | inr {e₁ e₂ : Expr} : SimExpr e₁ e₂ → SimExpr (.inr e₁) (.inr e₂)
    | matchSum {e₁ e₂ e₁₀ e₂₀ e₁₁ e₂₁ : Expr} {x₀ x₁ : Var} :
        SimExpr e₁ e₂ → SimExpr e₁₀ e₂₀ → SimExpr e₁₁ e₂₁ →
        SimExpr (.matchSum e₁ x₀ e₁₀ x₁ e₁₁) (.matchSum e₂ x₀ e₂₀ x₁ e₂₁)
    | ite {ec₁ ec₂ et₁ et₂ ee₁ ee₂ : Expr} :
        SimExpr ec₁ ec₂ → SimExpr et₁ et₂ → SimExpr ee₁ ee₂ →
        SimExpr (.ite ec₁ et₁ ee₁) (.ite ec₂ et₂ ee₂)
    | letIn (x : Var) {e₁₀ e₂₀ e₁₁ e₂₁ : Expr} :
        SimExpr e₁₀ e₂₀ → SimExpr e₁₁ e₂₁ → SimExpr (.letIn x e₁₀ e₁₁) (.letIn x e₂₀ e₂₁)
    | lam (x : Var) {b₁ b₂ : Expr} :
        SimExpr b₁ b₂ → SimExpr (.lam x b₁) (.lam x b₂)
    | app {ef₁ ef₂ ea₁ ea₂ : Expr} :
        SimExpr ef₁ ef₂ → SimExpr ea₁ ea₂ → SimExpr (.app ef₁ ea₁) (.app ef₂ ea₂)
    | call (fn : LeanDev.LLBC.FunName) {args₁ args₂ : List Expr} :
        SimArgs args₁ args₂ → SimExpr (.call fn args₁) (.call fn args₂)
    | loop {ei₁ ei₂ eb₁ eb₂ : Expr} (x : Var) :
        SimExpr ei₁ ei₂ → SimExpr eb₁ eb₂ → SimExpr (.loop ei₁ x eb₁) (.loop ei₂ x eb₂)
    | redLetVal (x : Var) {a₁ : Expr} {v₂ : Val} {b₁ b₂ : Expr} :
        SimExpr a₁ (.val v₂) → SimExpr b₁ b₂ →
        SimExpr (.letIn x a₁ b₁) (b₂.subst x v₂)
    | redLetVar (x y : Var) {a₁ b₁ b₂ : Expr} :
        SimExpr a₁ (.var y) → b₂.canSubstVar x y = true → SimExpr b₁ b₂ →
        SimExpr (.letIn x a₁ b₁) (b₂.substVar x y)
    | redAppVal (x : Var) {f₁ a₁ b₂ : Expr} {v₂ : Val} :
        SimExpr f₁ (.lam x b₂) → SimExpr a₁ (.val v₂) →
        SimExpr (.app f₁ a₁) (b₂.subst x v₂)
    | redAppVar (x y : Var) {f₁ a₁ b₂ : Expr} :
        SimExpr f₁ (.lam x b₂) → SimExpr a₁ (.var y) → b₂.canSubstVar x y = true →
        SimExpr (.app f₁ a₁) (b₂.substVar x y)
    | redAppToLet (x : Var) {f₁ a₁ a₂ b₂ : Expr} :
        SimExpr f₁ (.lam x b₂) → SimExpr a₁ a₂ →
        SimExpr (.app f₁ a₁) (.letIn x a₂ b₂)
    | redAppId (x : Var) {f₁ a₁ a₂ : Expr} :
        SimExpr f₁ (.lam x (.var x)) → SimExpr a₁ a₂ →
        SimExpr (.app f₁ a₁) a₂

  inductive SimVal : Val → Val → Prop where
    | lit (l : LeanDev.LLBC.Lit) : SimVal (.lit l) (.lit l)
    | pair {v₁₀ v₁₁ v₂₀ v₂₁ : Val} :
        SimVal v₁₀ v₂₀ → SimVal v₁₁ v₂₁ → SimVal (.pair v₁₀ v₁₁) (.pair v₂₀ v₂₁)
    | inl {v₁ v₂ : Val} : SimVal v₁ v₂ → SimVal (.inl v₁) (.inl v₂)
    | inr {v₁ v₂ : Val} : SimVal v₁ v₂ → SimVal (.inr v₁) (.inr v₂)
    | lam (x : Var) {b₁ b₂ : Expr} :
        SimExpr b₁ b₂ → SimVal (.lam x b₁) (.lam x b₂)

  inductive SimArgs : List Expr → List Expr → Prop where
    | nil : SimArgs [] []
    | cons {e₁ e₂ : Expr} {es₁ es₂ : List Expr} :
        SimExpr e₁ e₂ → SimArgs es₁ es₂ → SimArgs (e₁ :: es₁) (e₂ :: es₂)
end

mutual
  theorem SimExpr.refl : (e : Expr) → SimExpr e e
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

  theorem SimArgs.refl : (args : List Expr) → SimArgs args args
    | [] => .nil
    | e :: es => .cons (SimExpr.refl e) (SimArgs.refl es)
end

theorem simExpr_simplifyHead_letIn {x : Var} {a₁ a₂ b₁ b₂ : Expr}
    (ha : SimExpr a₁ a₂) (hb : SimExpr b₁ b₂) :
    SimExpr (.letIn x a₁ b₁) (simplifyHead (.letIn x a₂ b₂)) := by
  dsimp only [simplifyHead]
  split
  · cases a₂ with
    | val v =>
      dsimp [Expr.substSimple]
      exact .redLetVal x ha hb
    | var y =>
      dsimp [Expr.substSimple]
      cases hcan : b₂.canSubstVar x y with
      | true =>
        dsimp
        exact .redLetVar x y ha hcan hb
      | false =>
        dsimp
        exact .letIn x ha hb
    | _ => exact .letIn x ha hb
  · exact .letIn x ha hb

theorem simExpr_simplifyHead_app {f₁ f₂ a₁ a₂ : Expr}
    (hf : SimExpr f₁ f₂) (ha : SimExpr a₁ a₂) :
    SimExpr (.app f₁ a₁) (simplifyHead (.app f₂ a₂)) := by
  dsimp only [simplifyHead]
  split
  · rename_i heq; contradiction
  · case h_2 _ x body ea heq =>
    injection heq with hf₂ hea₂
    subst hf₂; subst hea₂
    cases a₂ with
    | val v =>
      dsimp [Expr.isSimple, Expr.substSimple]
      exact .redAppVal x hf ha
    | var y =>
      dsimp [Expr.isSimple, Expr.substSimple]
      cases hcan : body.canSubstVar x y with
      | true =>
        dsimp
        exact .redAppVar x y hf ha hcan
      | false =>
        dsimp
        exact .redAppToLet x hf ha
    | unop _ _ | binop _ _ _ | pair _ _ | fst _ | snd _ | inl _ | inr _
    | matchSum _ _ _ _ _ | ite _ _ _ | letIn _ _ _ | lam _ _ | app _ _
    | call _ _ | loop _ _ _ | panic =>
      dsimp [Expr.isSimple]
      cases body with
      | var y =>
        dsimp only
        cases heq' : (y == x) with
        | true =>
          have heq'' : y = x := beq_iff_eq.mp heq'
          subst heq''
          dsimp
          exact .redAppId y hf ha
        | false =>
          dsimp
          exact .app hf ha
      | _ => exact .app hf ha
  · exact .app hf ha

mutual
  theorem simExpr_simplify (e : Expr) : SimExpr e (simplify e) := by
    cases e with
    | val v => unfold simplify; exact .val (SimVal.refl v)
    | var x => unfold simplify; exact .var x
    | panic => unfold simplify; exact .panic
    | unop op e =>
      unfold simplify
      change SimExpr (.unop op e) (simplifyHead (.unop op (simplify e)))
      exact .unop op (simExpr_simplify e)
    | binop op e₀ e₁ =>
      unfold simplify
      change SimExpr (.binop op e₀ e₁) (simplifyHead (.binop op (simplify e₀) (simplify e₁)))
      exact .binop op (simExpr_simplify e₀) (simExpr_simplify e₁)
    | pair e₀ e₁ =>
      unfold simplify
      change SimExpr (.pair e₀ e₁) (simplifyHead (.pair (simplify e₀) (simplify e₁)))
      exact .pair (simExpr_simplify e₀) (simExpr_simplify e₁)
    | fst e =>
      unfold simplify
      change SimExpr (.fst e) (simplifyHead (.fst (simplify e)))
      exact .fst (simExpr_simplify e)
    | snd e =>
      unfold simplify
      change SimExpr (.snd e) (simplifyHead (.snd (simplify e)))
      exact .snd (simExpr_simplify e)
    | inl e =>
      unfold simplify
      change SimExpr (.inl e) (simplifyHead (.inl (simplify e)))
      exact .inl (simExpr_simplify e)
    | inr e =>
      unfold simplify
      change SimExpr (.inr e) (simplifyHead (.inr (simplify e)))
      exact .inr (simExpr_simplify e)
    | matchSum e x₀ e₀ x₁ e₁ =>
      unfold simplify
      change SimExpr (.matchSum e x₀ e₀ x₁ e₁) (simplifyHead (.matchSum (simplify e) x₀ (simplify e₀) x₁ (simplify e₁)))
      exact .matchSum (simExpr_simplify e) (simExpr_simplify e₀) (simExpr_simplify e₁)
    | ite ec et ee =>
      unfold simplify
      change SimExpr (.ite ec et ee) (simplifyHead (.ite (simplify ec) (simplify et) (simplify ee)))
      exact .ite (simExpr_simplify ec) (simExpr_simplify et) (simExpr_simplify ee)
    | letIn x e₁ e₂ =>
      unfold simplify
      change SimExpr (.letIn x e₁ e₂) (simplifyHead (.letIn x (simplify e₁) (simplify e₂)))
      exact simExpr_simplifyHead_letIn (simExpr_simplify e₁) (simExpr_simplify e₂)
    | lam x b =>
      unfold simplify
      change SimExpr (.lam x b) (simplifyHead (.lam x (simplify b)))
      exact .lam x (simExpr_simplify b)
    | app ef ea =>
      unfold simplify
      change SimExpr (.app ef ea) (simplifyHead (.app (simplify ef) (simplify ea)))
      exact simExpr_simplifyHead_app (simExpr_simplify ef) (simExpr_simplify ea)
    | call fn args =>
      unfold simplify
      change SimExpr (.call fn args) (simplifyHead (.call fn (args.map simplify)))
      exact .call fn (simArgs_map_simplify args)
    | loop ei x eb =>
      unfold simplify
      change SimExpr (.loop ei x eb) (simplifyHead (.loop (simplify ei) x (simplify eb)))
      exact .loop x (simExpr_simplify ei) (simExpr_simplify eb)

  theorem simArgs_map_simplify (args : List Expr) : SimArgs args (args.map simplify) := by
    cases args with
    | nil => exact .nil
    | cons e es => exact .cons (simExpr_simplify e) (simArgs_map_simplify es)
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

mutual
  theorem Expr.substVar_self (x : Var) (e : Expr) : e.substVar x x = e := by
    cases e with
    | val _ | panic => simp [substVar]
    | var y =>
      simp only [substVar]
      split
      · rename_i h; have heq := beq_iff_eq.mp h; subst heq; rfl
      · rfl
    | unop op e =>
      simp [substVar, e.substVar_self x]
    | binop op e₀ e₁ | pair e₀ e₁ =>
      simp [substVar, e₀.substVar_self x, e₁.substVar_self x]
    | fst e | snd e | inl e | inr e =>
      simp [substVar, e.substVar_self x]
    | matchSum e x₀ e₀ x₁ e₁ =>
      simp only [substVar, e.substVar_self x]
      congr 1
      · split <;> simp [e₀.substVar_self x]
      · split <;> simp [e₁.substVar_self x]
    | ite ec et ee =>
      simp [substVar, ec.substVar_self x, et.substVar_self x, ee.substVar_self x]
    | letIn w e₁ e₂ =>
      simp only [substVar, e₁.substVar_self x]
      congr 1
      split <;> simp [e₂.substVar_self x]
    | lam w body =>
      simp only [substVar]
      congr 1
      split <;> simp [body.substVar_self x]
    | app ef ea =>
      simp [substVar, ef.substVar_self x, ea.substVar_self x]
    | call fn args =>
      simp [substVar, Expr.substVarList_self x args]
    | loop ei x_acc eb =>
      simp only [substVar, ei.substVar_self x]
      congr 1
      split <;> simp [eb.substVar_self x]

  theorem Expr.substVarList_self (x : Var) (args : List Expr) :
      args.map (·.substVar x x) = args := by
    cases args with
    | nil => rfl
    | cons e es =>
      simp [e.substVar_self x, Expr.substVarList_self x es]
end

mutual
  theorem Expr.hasVar_substVar_self_of_ne {x y : Var} (hxy : x ≠ y) (e : Expr) :
      (e.substVar x y).hasVar x = false := by
    cases e with
    | val _ | panic => simp [substVar, hasVar]
    | var z =>
      simp only [substVar]
      split
      · simp only [hasVar]; exact beq_false_of_ne (Ne.symm hxy)
      · rename_i h; simp only [hasVar]; cases hzx : (z == x) with | true => contradiction | false => rfl
    | unop _ e =>
      simp only [substVar, hasVar]
      exact e.hasVar_substVar_self_of_ne hxy
    | binop _ e₀ e₁ | pair e₀ e₁ =>
      simp only [substVar, hasVar]
      rw [e₀.hasVar_substVar_self_of_ne hxy, e₁.hasVar_substVar_self_of_ne hxy]
      rfl
    | fst e | snd e | inl e | inr e =>
      simp only [substVar, hasVar]
      exact e.hasVar_substVar_self_of_ne hxy
    | matchSum e x₀ e₀ x₁ e₁ =>
      simp only [substVar, hasVar]
      rw [e.hasVar_substVar_self_of_ne hxy]
      simp only [Bool.false_or, Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · split <;> simp_all [e₀.hasVar_substVar_self_of_ne hxy]
      · split <;> simp_all [e₁.hasVar_substVar_self_of_ne hxy]
    | ite ec et ee =>
      simp only [substVar, hasVar]
      rw [ec.hasVar_substVar_self_of_ne hxy, et.hasVar_substVar_self_of_ne hxy, ee.hasVar_substVar_self_of_ne hxy]
      rfl
    | letIn z e₁ e₂ =>
      simp only [substVar, hasVar]
      rw [e₁.hasVar_substVar_self_of_ne hxy]
      simp only [Bool.false_or]
      split <;> simp_all [e₂.hasVar_substVar_self_of_ne hxy]
    | lam z body =>
      simp only [substVar, hasVar]
      split <;> simp_all [body.hasVar_substVar_self_of_ne hxy]
    | app ef ea =>
      simp only [substVar, hasVar]
      rw [ef.hasVar_substVar_self_of_ne hxy, ea.hasVar_substVar_self_of_ne hxy]
      rfl
    | call _ args =>
      simp only [substVar, hasVar]
      exact Expr.hasVarList_substVarList_self_of_ne hxy args
    | loop ei x_acc eb =>
      simp only [substVar, hasVar]
      rw [ei.hasVar_substVar_self_of_ne hxy]
      simp only [Bool.false_or]
      split <;> simp_all [eb.hasVar_substVar_self_of_ne hxy]

  theorem Expr.hasVarList_substVarList_self_of_ne {x y : Var} (hxy : x ≠ y) (args : List Expr) :
      Expr.hasVarList x (args.map (·.substVar x y)) = false := by
    cases args with
    | nil => rfl
    | cons e es =>
      simp only [List.map_cons, hasVarList]
      rw [e.hasVar_substVar_self_of_ne hxy, Expr.hasVarList_substVarList_self_of_ne hxy es]
      rfl
end

theorem Expr.subst_substVar_same_var {x y z : Var} {v : Val} (hxy : x ≠ y) :
    ((Expr.var z).substVar x y).subst y v = ((Expr.var z).subst y v).subst x v := by
  by_cases hzx : z = x
  · have hx : (z == x) = true := beq_iff_eq.mpr hzx
    have hy : (z == y) = false := beq_false_of_ne (hzx ▸ hxy)
    simp [substVar, subst, hx, hy]
  · by_cases hzy : z = y
    · have hy : (z == y) = true := beq_iff_eq.mpr hzy
      have hx : (z == x) = false := beq_false_of_ne (hzy ▸ (Ne.symm hxy))
      simp [substVar, subst, hx, hy]
    · have hx : (z == x) = false := beq_false_of_ne hzx
      have hy : (z == y) = false := beq_false_of_ne hzy
      simp [substVar, subst, hx, hy]

theorem Expr.subst_substVar_same_binder {x y w : Var} {v : Val} (hxy : x ≠ y) (e : Expr)
    (hcan : (if w == x then true else if w == y then !e.hasVar x else e.canSubstVar x y) = true)
    (ih : e.canSubstVar x y = true → (e.substVar x y).subst y v = (e.subst y v).subst x v) :
    (if w == y then (if w == x then e else e.substVar x y)
     else (if w == x then e else e.substVar x y).subst y v) =
    (if w == x then (if w == y then e else e.subst y v)
     else (if w == y then e else e.subst y v).subst x v) := by
  by_cases hwx : w = x
  · have hx : (w == x) = true := beq_iff_eq.mpr hwx
    have hy : (w == y) = false := beq_false_of_ne (hwx ▸ hxy)
    simp [hx, hy]
  · by_cases hwy : w = y
    · have hy : (w == y) = true := beq_iff_eq.mpr hwy
      have hx : (w == x) = false := beq_false_of_ne (hwy ▸ (Ne.symm hxy))
      rw [hx, hy] at hcan
      have hnot : e.hasVar x = false := by simpa using hcan
      simp only [hx, hy, ite_true]
      rw [e.subst_of_hasVar_false x v hnot, Expr.substVar_of_hasVar_false hnot]
    · have hx : (w == x) = false := beq_false_of_ne hwx
      have hy : (w == y) = false := beq_false_of_ne hwy
      rw [hx, hy] at hcan
      simp only [hx, hy]
      exact ih hcan

mutual
  theorem Expr.subst_substVar_same {x y : Var} {v : Val} (hxy : x ≠ y) (e : Expr)
      (hcan : e.canSubstVar x y = true) :
      (e.substVar x y).subst y v = (e.subst y v).subst x v := by
    cases e with
    | val _ | panic => simp [substVar, subst]
    | var z => exact Expr.subst_substVar_same_var hxy
    | unop op e =>
      simp only [canSubstVar] at hcan
      simp only [substVar, subst]
      rw [e.subst_substVar_same hxy hcan]
    | binop op e₀ e₁ =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [e₀.subst_substVar_same hxy hcan.1, e₁.subst_substVar_same hxy hcan.2]
    | pair e₀ e₁ =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [e₀.subst_substVar_same hxy hcan.1, e₁.subst_substVar_same hxy hcan.2]
    | fst e | snd e | inl e | inr e =>
      simp only [canSubstVar] at hcan
      simp only [substVar, subst]
      rw [e.subst_substVar_same hxy hcan]
    | matchSum e x₀ e₀ x₁ e₁ =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [e.subst_substVar_same hxy hcan.1.1]
      congr 1
      · exact Expr.subst_substVar_same_binder hxy e₀ hcan.1.2 (e₀.subst_substVar_same hxy)
      · exact Expr.subst_substVar_same_binder hxy e₁ hcan.2 (e₁.subst_substVar_same hxy)
    | ite ec et ee =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [ec.subst_substVar_same hxy hcan.1.1, et.subst_substVar_same hxy hcan.1.2, ee.subst_substVar_same hxy hcan.2]
    | letIn w e₁ e₂ =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [e₁.subst_substVar_same hxy hcan.1]
      congr 1
      exact Expr.subst_substVar_same_binder hxy e₂ hcan.2 (e₂.subst_substVar_same hxy)
    | lam w body =>
      simp only [canSubstVar] at hcan
      simp only [substVar, subst]
      congr 1
      exact Expr.subst_substVar_same_binder hxy body hcan (body.subst_substVar_same hxy)
    | app ef ea =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [ef.subst_substVar_same hxy hcan.1, ea.subst_substVar_same hxy hcan.2]
    | call fn args =>
      simp only [canSubstVar] at hcan
      simp only [substVar, subst]
      rw [Expr.substList_substVarList_same hxy args hcan]
    | loop ei x_acc eb =>
      simp only [canSubstVar, Bool.and_eq_true] at hcan
      simp only [substVar, subst]
      rw [ei.subst_substVar_same hxy hcan.1]
      congr 1
      exact Expr.subst_substVar_same_binder hxy eb hcan.2 (eb.subst_substVar_same hxy)

  theorem Expr.substList_substVarList_same {x y : Var} {v : Val} (hxy : x ≠ y) (args : List Expr)
      (hcan : (args.map (·.canSubstVar x y)).all id = true) :
      Expr.substList y v (args.map (·.substVar x y)) = Expr.substList x v (Expr.substList y v args) := by
    cases args with
    | nil => rfl
    | cons e es =>
      simp only [List.map_cons, substList]
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, id] at hcan
      rw [e.subst_substVar_same hxy hcan.1, Expr.substList_substVarList_same hxy es hcan.2]
end

theorem Expr.subst_substVar_of_ne_var {x y z w : Var} {v : Val} (hzx : z ≠ x) (hzy : z ≠ y) :
    ((Expr.var w).substVar x y).subst z v = ((Expr.var w).subst z v).substVar x y := by
  dsimp [substVar, subst]
  by_cases hwx : w = x
  · have hx : (w == x) = true := beq_iff_eq.mpr hwx
    have hz : (y == z) = false := beq_false_of_ne (Ne.symm hzy)
    have hwz : (w == z) = false := beq_false_of_ne (hwx ▸ (Ne.symm hzx))
    simp [hx, hz, hwz, substVar, subst]
  · by_cases hwz : w = z
    · have hz : (w == z) = true := beq_iff_eq.mpr hwz
      have hx : (w == x) = false := beq_false_of_ne (hwz ▸ hzx)
      simp [hx, hz, substVar, subst]
    · have hx : (w == x) = false := beq_false_of_ne hwx
      have hz : (w == z) = false := beq_false_of_ne hwz
      simp [hx, hz, substVar, subst]

theorem Expr.subst_substVar_of_ne_binder {x y z w : Var} {v : Val} (hzx : z ≠ x) (e : Expr)
    (ih : (e.substVar x y).subst z v = (e.subst z v).substVar x y) :
    (if w == z then (if w == x then e else e.substVar x y)
     else (if w == x then e else e.substVar x y).subst z v) =
    (if w == x then (if w == z then e else e.subst z v)
     else (if w == z then e else e.subst z v).substVar x y) := by
  by_cases hwx : w = x
  · have hx : (w == x) = true := beq_iff_eq.mpr hwx
    have hz : (w == z) = false := beq_false_of_ne (hwx ▸ (Ne.symm hzx))
    simp [hx, hz]
  · by_cases hwz : w = z
    · have hz : (w == z) = true := beq_iff_eq.mpr hwz
      have hx : (w == x) = false := beq_false_of_ne (hwz ▸ hzx)
      simp [hx, hz]
    · have hx : (w == x) = false := beq_false_of_ne hwx
      have hz : (w == z) = false := beq_false_of_ne hwz
      simp [hx, hz, ih]

mutual
  theorem Expr.subst_substVar_of_ne {x y z : Var} {v : Val} (hzx : z ≠ x) (hzy : z ≠ y) (e : Expr) :
      (e.substVar x y).subst z v = (e.subst z v).substVar x y := by
    cases e with
    | val _ | panic => simp [substVar, subst]
    | var w => exact Expr.subst_substVar_of_ne_var hzx hzy
    | unop op e =>
      simp only [substVar, subst]; rw [e.subst_substVar_of_ne hzx hzy]
    | binop op e₀ e₁ =>
      simp only [substVar, subst]; rw [e₀.subst_substVar_of_ne hzx hzy, e₁.subst_substVar_of_ne hzx hzy]
    | pair e₀ e₁ =>
      simp only [substVar, subst]; rw [e₀.subst_substVar_of_ne hzx hzy, e₁.subst_substVar_of_ne hzx hzy]
    | fst e | snd e | inl e | inr e =>
      simp only [substVar, subst]; rw [e.subst_substVar_of_ne hzx hzy]
    | matchSum e x₀ e₀ x₁ e₁ =>
      simp only [substVar, subst]
      rw [e.subst_substVar_of_ne hzx hzy]
      congr 1
      · exact Expr.subst_substVar_of_ne_binder hzx e₀ (e₀.subst_substVar_of_ne hzx hzy)
      · exact Expr.subst_substVar_of_ne_binder hzx e₁ (e₁.subst_substVar_of_ne hzx hzy)
    | ite ec et ee =>
      simp only [substVar, subst]
      rw [ec.subst_substVar_of_ne hzx hzy, et.subst_substVar_of_ne hzx hzy, ee.subst_substVar_of_ne hzx hzy]
    | letIn w e₁ e₂ =>
      simp only [substVar, subst]
      rw [e₁.subst_substVar_of_ne hzx hzy]
      congr 1
      exact Expr.subst_substVar_of_ne_binder hzx e₂ (e₂.subst_substVar_of_ne hzx hzy)
    | lam w body =>
      simp only [substVar, subst]
      congr 1
      exact Expr.subst_substVar_of_ne_binder hzx body (body.subst_substVar_of_ne hzx hzy)
    | app ef ea =>
      simp only [substVar, subst]; rw [ef.subst_substVar_of_ne hzx hzy, ea.subst_substVar_of_ne hzx hzy]
    | call fn args =>
      simp only [substVar, subst]
      rw [Expr.substList_substVarList_of_ne hzx hzy args]
    | loop ei x_acc eb =>
      simp only [substVar, subst]
      rw [ei.subst_substVar_of_ne hzx hzy]
      congr 1
      exact Expr.subst_substVar_of_ne_binder hzx eb (eb.subst_substVar_of_ne hzx hzy)

  theorem Expr.substList_substVarList_of_ne {x y z : Var} {v : Val} (hzx : z ≠ x) (hzy : z ≠ y)
      (args : List Expr) :
      Expr.substList z v (args.map (·.substVar x y)) = (Expr.substList z v args).map (·.substVar x y) := by
    cases args with
    | nil => rfl
    | cons e es =>
      simp only [List.map_cons, substList]
      rw [e.subst_substVar_of_ne hzx hzy, Expr.substList_substVarList_of_ne hzx hzy es]
end

theorem Expr.canSubstVar_subst_of_ne_binder {x y z w : Var} {v : Val} (_hzx : z ≠ x) (_hzy : z ≠ y) (e : Expr)
    (hcan : (if w == x then true else if w == y then !e.hasVar x else e.canSubstVar x y) = true)
    (ih : e.canSubstVar x y = true → (e.subst z v).canSubstVar x y = true) :
    (if w == x then true else if w == y then !(if w == z then e else e.subst z v).hasVar x
     else (if w == z then e else e.subst z v).canSubstVar x y) = true := by
  by_cases hwz : w = z
  · have hz : (w == z) = true := beq_iff_eq.mpr hwz
    simp only [hz, ite_true]
    exact hcan
  · have hz : (w == z) = false := beq_false_of_ne hwz
    simp only [hz]
    by_cases hwx : w = x
    · have hx : (w == x) = true := beq_iff_eq.mpr hwx
      simp [hx]
    · have hx : (w == x) = false := beq_false_of_ne hwx
      by_cases hwy : w = y
      · have hy : (w == y) = true := beq_iff_eq.mpr hwy
        rw [hx, hy] at hcan
        have hnot : e.hasVar x = false := by simpa using hcan
        have hnot' := e.hasVar_subst_false_of_false hnot (z := z) (v := v)
        simp only [hx, hy]
        split <;> simp_all
      · have hy : (w == y) = false := beq_false_of_ne hwy
        rw [hx, hy] at hcan
        simp only [hx, hy]
        exact ih hcan

mutual
  theorem Expr.canSubstVar_subst_of_ne {x y z : Var} {v : Val} (hzx : z ≠ x) (hzy : z ≠ y) (e : Expr)
      (hcan : e.canSubstVar x y = true) :
      (e.subst z v).canSubstVar x y = true := by
    cases e with
    | val _ | panic =>
      unfold subst; unfold canSubstVar; rfl
    | var w =>
      simp only [subst]
      split <;> (unfold canSubstVar; rfl)
    | unop op e =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact e.canSubstVar_subst_of_ne hzx hzy hcan
    | binop op e₀ e₁ =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₀.canSubstVar_subst_of_ne hzx hzy hcan.1, e₁.canSubstVar_subst_of_ne hzx hzy hcan.2⟩
    | pair e₀ e₁ =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₀.canSubstVar_subst_of_ne hzx hzy hcan.1, e₁.canSubstVar_subst_of_ne hzx hzy hcan.2⟩
    | fst e =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact e.canSubstVar_subst_of_ne hzx hzy hcan
    | snd e =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact e.canSubstVar_subst_of_ne hzx hzy hcan
    | inl e =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact e.canSubstVar_subst_of_ne hzx hzy hcan
    | inr e =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact e.canSubstVar_subst_of_ne hzx hzy hcan
    | matchSum e x₀ e₀ x₁ e₁ =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      refine ⟨⟨e.canSubstVar_subst_of_ne hzx hzy hcan.1.1, ?_⟩, ?_⟩
      · exact Expr.canSubstVar_subst_of_ne_binder hzx hzy e₀ hcan.1.2 (e₀.canSubstVar_subst_of_ne hzx hzy)
      · exact Expr.canSubstVar_subst_of_ne_binder hzx hzy e₁ hcan.2 (e₁.canSubstVar_subst_of_ne hzx hzy)
    | ite ec et ee =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      exact ⟨⟨ec.canSubstVar_subst_of_ne hzx hzy hcan.1.1, et.canSubstVar_subst_of_ne hzx hzy hcan.1.2⟩, ee.canSubstVar_subst_of_ne hzx hzy hcan.2⟩
    | letIn w e₁ e₂ =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      exact ⟨e₁.canSubstVar_subst_of_ne hzx hzy hcan.1, Expr.canSubstVar_subst_of_ne_binder hzx hzy e₂ hcan.2 (e₂.canSubstVar_subst_of_ne hzx hzy)⟩
    | lam w body =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact Expr.canSubstVar_subst_of_ne_binder hzx hzy body hcan (body.canSubstVar_subst_of_ne hzx hzy)
    | app ef ea =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      exact ⟨ef.canSubstVar_subst_of_ne hzx hzy hcan.1, ea.canSubstVar_subst_of_ne hzx hzy hcan.2⟩
    | call fn args =>
      simp only [subst, canSubstVar] at hcan ⊢
      exact Expr.canSubstVarList_substList_of_ne hzx hzy args hcan
    | loop ei x_acc eb =>
      simp only [subst, canSubstVar, Bool.and_eq_true] at hcan ⊢
      exact ⟨ei.canSubstVar_subst_of_ne hzx hzy hcan.1, Expr.canSubstVar_subst_of_ne_binder hzx hzy eb hcan.2 (eb.canSubstVar_subst_of_ne hzx hzy)⟩

  theorem Expr.canSubstVarList_substList_of_ne {x y z : Var} {v : Val} (hzx : z ≠ x) (hzy : z ≠ y)
      (args : List Expr) (hcan : (args.map (·.canSubstVar x y)).all id = true) :
      ((Expr.substList z v args).map (·.canSubstVar x y)).all id = true := by
    cases args with
    | nil => rfl
    | cons e es =>
      simp only [substList, List.map_cons, List.all_cons, Bool.and_eq_true, id] at hcan ⊢
      exact ⟨e.canSubstVar_subst_of_ne hzx hzy hcan.1, Expr.canSubstVarList_substList_of_ne hzx hzy es hcan.2⟩
end

mutual
  theorem SimExpr.subst {e₁ e₂ : Expr} {v₁ v₂ : Val} (x : Var)
      (he : SimExpr e₁ e₂) (hv : SimVal v₁ v₂) :
      SimExpr (e₁.subst x v₁) (e₂.subst x v₂) := by
    match he with
    | .val hw =>
      dsimp [Expr.subst]
      exact .val hw
    | .var y =>
      dsimp [Expr.subst]
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ite_true]
        exact .val hv
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx']
        exact .var y
    | .panic =>
      dsimp [Expr.subst]
      exact .panic
    | .unop op he =>
      dsimp [Expr.subst]
      exact .unop op (SimExpr.subst x he hv)
    | .binop op he₀ he₁ =>
      dsimp [Expr.subst]
      exact .binop op (SimExpr.subst x he₀ hv) (SimExpr.subst x he₁ hv)
    | .pair he₀ he₁ =>
      dsimp [Expr.subst]
      exact .pair (SimExpr.subst x he₀ hv) (SimExpr.subst x he₁ hv)
    | .fst he =>
      dsimp [Expr.subst]
      exact .fst (SimExpr.subst x he hv)
    | .snd he =>
      dsimp [Expr.subst]
      exact .snd (SimExpr.subst x he hv)
    | .inl he =>
      dsimp [Expr.subst]
      exact .inl (SimExpr.subst x he hv)
    | .inr he =>
      dsimp [Expr.subst]
      exact .inr (SimExpr.subst x he hv)
    | .matchSum (x₀ := x₀) (x₁ := x₁) he he₀ he₁ =>
      dsimp [Expr.subst]
      refine .matchSum (SimExpr.subst x he hv) ?_ ?_
      · by_cases hx₀ : x₀ = x
        · have hx₀' : (x₀ == x) = true := beq_iff_eq.mpr hx₀
          simp only [hx₀', ite_true]; exact he₀
        · have hx₀' : (x₀ == x) = false := beq_false_of_ne hx₀
          simp only [hx₀']; exact SimExpr.subst x he₀ hv
      · by_cases hx₁ : x₁ = x
        · have hx₁' : (x₁ == x) = true := beq_iff_eq.mpr hx₁
          simp only [hx₁', ite_true]; exact he₁
        · have hx₁' : (x₁ == x) = false := beq_false_of_ne hx₁
          simp only [hx₁']; exact SimExpr.subst x he₁ hv
    | .ite hec het hee =>
      dsimp [Expr.subst]
      exact .ite (SimExpr.subst x hec hv) (SimExpr.subst x het hv) (SimExpr.subst x hee hv)
    | .letIn y he₁ he₂ =>
      dsimp [Expr.subst]
      have he₁' := SimExpr.subst x he₁ hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ite_true]
        exact .letIn y he₁' he₂
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx']
        exact .letIn y he₁' (SimExpr.subst x he₂ hv)
    | .lam y hb =>
      dsimp [Expr.subst]
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ite_true]
        exact .lam y hb
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx']
        exact .lam y (SimExpr.subst x hb hv)
    | .app hf ha =>
      dsimp [Expr.subst]
      exact .app (SimExpr.subst x hf hv) (SimExpr.subst x ha hv)
    | .call fn has =>
      dsimp [Expr.subst]
      exact .call fn (SimArgs.subst x has hv)
    | .loop y hei heb =>
      dsimp [Expr.subst]
      have hei' := SimExpr.subst x hei hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ite_true]
        exact .loop y hei' heb
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx']
        exact .loop y hei' (SimExpr.subst x heb hv)
    | .redAppToLet (x := y) (a₂ := a₂) (b₂ := b₂) hf ha =>
      dsimp [Expr.subst]
      have hf' := SimExpr.subst x hf hv
      have ha' := SimExpr.subst x ha hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [Expr.subst, hyx', ite_true] at hf' ⊢
        exact .redAppToLet y hf' ha'
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [Expr.subst, hyx'] at hf' ⊢
        exact .redAppToLet y hf' ha'
    | .redAppId (x := y) (a₂ := a₂) hf ha =>
      dsimp [Expr.subst]
      have hf' := SimExpr.subst x hf hv
      have ha' := SimExpr.subst x ha hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [Expr.subst, hyx', ite_true] at hf' ⊢
        exact .redAppId y hf' ha'
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [Expr.subst, hyx'] at hf' ⊢
        exact .redAppId y hf' ha'
    | .redLetVal (x := y) (v₂ := w₂) (b₂ := b₂) ha hb =>
      dsimp [Expr.subst]
      have ha' := SimExpr.subst x ha hv
      have hb' := SimExpr.subst x hb hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [hyx', ite_true]
        have heq : ((b₂.subst y w₂).subst x v₂) = b₂.subst y w₂ := by
          have hyx_eq : y = x := hyx
          rw [hyx_eq]
          exact Expr.subst_of_hasVar_false x v₂ _ (Expr.hasVar_subst_self x w₂ b₂)
        rw [heq]
        exact .redLetVal y ha' hb
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [hyx']
        have heq : ((b₂.subst y w₂).subst x v₂) = (b₂.subst x v₂).subst y w₂ :=
          Expr.subst_comm hyx b₂
        rw [heq]
        exact .redLetVal y ha' hb'
    | .redAppVal (x := y) (v₂ := w₂) (b₂ := b₂) hf ha =>
      dsimp [Expr.subst]
      have hf' := SimExpr.subst x hf hv
      have ha' := SimExpr.subst x ha hv
      by_cases hyx : y = x
      · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
        simp only [Expr.subst, hyx', ite_true] at hf'
        have heq : ((b₂.subst y w₂).subst x v₂) = b₂.subst y w₂ := by
          have hyx_eq : y = x := hyx
          rw [hyx_eq]
          exact Expr.subst_of_hasVar_false x v₂ _ (Expr.hasVar_subst_self x w₂ b₂)
        rw [heq]
        exact .redAppVal y hf' ha'
      · have hyx' : (y == x) = false := beq_false_of_ne hyx
        simp only [Expr.subst, hyx'] at hf'
        have heq : ((b₂.subst y w₂).subst x v₂) = (b₂.subst x v₂).subst y w₂ :=
          Expr.subst_comm hyx b₂
        rw [heq]
        exact .redAppVal y hf' ha'
    | .redLetVar (x := y) (y := z) (b₂ := b₂) ha hcan hb =>
      dsimp [Expr.subst]
      have ha' := SimExpr.subst x ha hv
      have hb' := SimExpr.subst x hb hv
      by_cases hzx : z = x
      · have hzx' : (z == x) = true := beq_iff_eq.mpr hzx
        simp only [Expr.subst, hzx', ite_true] at ha'
        by_cases hyx : y = x
        · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
          simp only [hyx', ite_true]
          have heq : ((b₂.substVar y z).subst x v₂) = b₂.subst y v₂ := by
            have hy_eq : y = x := hyx
            have hz_eq : z = x := hzx
            rw [hy_eq, hz_eq, b₂.substVar_self, ← hy_eq]
          rw [heq]
          exact .redLetVal y ha' hb
        · have hyx' : (y == x) = false := beq_false_of_ne hyx
          simp only [hyx']
          have heq : ((b₂.substVar y z).subst x v₂) = (b₂.subst x v₂).subst y v₂ := by
            have hz_eq : z = x := hzx
            rw [hz_eq]
            exact Expr.subst_substVar_same hyx b₂ (hz_eq ▸ hcan)
          rw [heq]
          exact .redLetVal y ha' hb'
      · have hzx' : (z == x) = false := beq_false_of_ne hzx
        simp only [Expr.subst, hzx'] at ha'
        by_cases hyx : y = x
        · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
          simp only [hyx', ite_true]
          have heq : ((b₂.substVar y z).subst x v₂) = b₂.substVar y z := by
            have hy_eq : y = x := hyx
            rw [hy_eq]
            exact Expr.subst_of_hasVar_false x v₂ _ (Expr.hasVar_substVar_self_of_ne (Ne.symm hzx) b₂)
          rw [heq]
          exact .redLetVar y z ha' hcan hb
        · have hyx' : (y == x) = false := beq_false_of_ne hyx
          simp only [hyx']
          have heq : ((b₂.substVar y z).subst x v₂) = (b₂.subst x v₂).substVar y z :=
            Expr.subst_substVar_of_ne (Ne.symm hyx) (Ne.symm hzx) b₂
          have hcan' : (b₂.subst x v₂).canSubstVar y z = true :=
            b₂.canSubstVar_subst_of_ne (Ne.symm hyx) (Ne.symm hzx) hcan
          rw [heq]
          exact .redLetVar y z ha' hcan' hb'
    | .redAppVar (x := y) (y := z) (b₂ := b₂) hf ha hcan =>
      dsimp [Expr.subst]
      have hf' := SimExpr.subst x hf hv
      have ha' := SimExpr.subst x ha hv
      by_cases hzx : z = x
      · have hzx' : (z == x) = true := beq_iff_eq.mpr hzx
        simp only [Expr.subst, hzx', ite_true] at ha'
        by_cases hyx : y = x
        · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
          simp only [Expr.subst, hyx', ite_true] at hf'
          have heq : ((b₂.substVar y z).subst x v₂) = b₂.subst y v₂ := by
            have hy_eq : y = x := hyx
            have hz_eq : z = x := hzx
            rw [hy_eq, hz_eq, b₂.substVar_self, ← hy_eq]
          rw [heq]
          exact .redAppVal y hf' ha'
        · have hyx' : (y == x) = false := beq_false_of_ne hyx
          simp only [Expr.subst, hyx'] at hf'
          have heq : ((b₂.substVar y z).subst x v₂) = (b₂.subst x v₂).subst y v₂ := by
            have hz_eq : z = x := hzx
            rw [hz_eq]
            exact Expr.subst_substVar_same hyx b₂ (hz_eq ▸ hcan)
          rw [heq]
          exact .redAppVal y hf' ha'
      · have hzx' : (z == x) = false := beq_false_of_ne hzx
        simp only [Expr.subst, hzx'] at ha'
        by_cases hyx : y = x
        · have hyx' : (y == x) = true := beq_iff_eq.mpr hyx
          simp only [Expr.subst, hyx', ite_true] at hf'
          have heq : ((b₂.substVar y z).subst x v₂) = b₂.substVar y z := by
            have hy_eq : y = x := hyx
            rw [hy_eq]
            exact Expr.subst_of_hasVar_false x v₂ _ (Expr.hasVar_substVar_self_of_ne (Ne.symm hzx) b₂)
          rw [heq]
          exact .redAppVar y z hf' ha' hcan
        · have hyx' : (y == x) = false := beq_false_of_ne hyx
          simp only [Expr.subst, hyx'] at hf'
          have heq : ((b₂.substVar y z).subst x v₂) = (b₂.subst x v₂).substVar y z :=
            Expr.subst_substVar_of_ne (Ne.symm hyx) (Ne.symm hzx) b₂
          have hcan' : (b₂.subst x v₂).canSubstVar y z = true :=
            b₂.canSubstVar_subst_of_ne (Ne.symm hyx) (Ne.symm hzx) hcan
          rw [heq]
          exact .redAppVar y z hf' ha' hcan'

theorem SimExpr.substMany_aux : ∀ {bs₁ bs₂ : List (Var × Val)}
    (_hbs : List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ SimVal p₁.2 p₂.2) bs₁ bs₂)
    {e₁ e₂ : Expr}, SimExpr e₁ e₂ → SimExpr (e₁.substMany bs₁) (e₂.substMany bs₂)
  | [], [], .nil, _, _, he => he
  | (x₁, v₁) :: bs₁, (x₂, v₂) :: bs₂, .cons ⟨hx, hv⟩ hbs, _, _, he => by
    dsimp [Expr.substMany]
    have hx_eq : x₁ = x₂ := hx
    rw [hx_eq]
    have he' := SimExpr.subst x₂ he hv
    exact SimExpr.substMany_aux hbs he'

theorem SimExpr.substMany {params : List Var} {vs₁ vs₂ : List Val}
    (hargs : List.Forall₂ SimVal vs₁ vs₂) {e₁ e₂ : Expr} (he : SimExpr e₁ e₂) :
    SimExpr (e₁.substMany (params.zip vs₁)) (e₂.substMany (params.zip vs₂)) := by
  apply SimExpr.substMany_aux _ he
  induction hargs generalizing params with
  | nil =>
    cases params <;> exact .nil
  | cons hv _ ih =>
    cases params with
    | nil => exact .nil
    | cons x xs =>
      exact .cons ⟨rfl, hv⟩ (ih (params := xs))

  theorem SimArgs.subst {args₁ args₂ : List Expr} {v₁ v₂ : Val} (x : Var)
      (ha : SimArgs args₁ args₂) (hv : SimVal v₁ v₂) :
      SimArgs (Expr.substList x v₁ args₁) (Expr.substList x v₂ args₂) := by
    match ha with
    | .nil => exact .nil
    | .cons he hes =>
      dsimp [Expr.substList]
      exact .cons (SimExpr.subst x he hv) (SimArgs.subst x hes hv)
end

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
  body_sim  : SimExpr fd₁.body fd₂.body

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

theorem simProg_simplifyProg (prog : Prog) : SimProg prog (simplifyProg prog) := by
  intro fn
  rw [findFun?_simplifyProg]
  cases prog.findFun? fn with
  | none => trivial
  | some fd =>
    dsimp
    exact ⟨rfl, rfl, rfl, simExpr_simplify fd.body⟩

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

mutual
  theorem StepEval.of_simExpr {prog₁ prog₂ : Prog} {n : Nat} {e₁ e₂ : Expr} {res₁ : Result}
      (hprog : SimProg prog₁ prog₂) (hsim : SimExpr e₁ e₂) (heval : StepEval prog₁ n e₁ res₁) (hne : res₁ ≠ .div) :
      ∃ res₂, StepEval prog₂ n e₂ res₂ ∧ SimResult res₁ res₂ := match heval with
    | .zero _ => by
      exact (hne rfl).elim
    | .val m v => by
      cases hsim with
      | val hv => exact ⟨.val _, .val m _, .val hv⟩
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
    | .fstVal he => by
      cases hsim with
      | fst he_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | pair hv₀ hv₁ =>
            exact ⟨.val _, .fstVal he₂, .val hv₀⟩
    | .fstAbort he habort => by
      cases hsim with
      | fst he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .fstAbort he₂ (hre.isAbort habort), hre⟩
    | .sndVal he => by
      cases hsim with
      | snd he_sim =>
        obtain ⟨res, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he nofun
        cases hre with
        | val hv =>
          cases hv with
          | pair hv₀ hv₁ =>
            exact ⟨.val _, .sndVal he₂, .val hv₁⟩
    | .sndAbort he habort => by
      cases hsim with
      | snd he_sim =>
        obtain ⟨res₂, he₂, hre⟩ := StepEval.of_simExpr hprog he_sim he hne
        exact ⟨res₂, .sndAbort he₂ (hre.isAbort habort), hre⟩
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
              StepEval.of_simExpr hprog (SimExpr.subst x₀ he₀_sim hv) hbranch hne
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
              StepEval.of_simExpr hprog (SimExpr.subst x₁ he₁_sim hv) hbranch hne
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
            StepEval.of_simExpr hprog (SimExpr.subst x heb_sim hvi) hbody nofun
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
            StepEval.of_simExpr hprog (SimExpr.subst x heb_sim hvi) hbody nofun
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
            StepEval.of_simExpr hprog (SimExpr.subst x heb_sim hvi) hbody hne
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
          have hbody_sim : SimExpr (fd.body.substMany ((fd.params.map Prod.fst).zip vs))
                                  (fd₂.body.substMany ((fd₂.params.map Prod.fst).zip vs₂)) := by
            have hsub := SimExpr.substMany (params := fd.params.map Prod.fst) hvs hsim_fd.body_sim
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
            StepEval.of_simExpr hprog (SimExpr.subst x hb_sim hva) he₂ hne
          exact ⟨res₂, .letVal ha₂ hb₂, hrb⟩
      | redLetVal _ ha_sim hb_sim =>
        obtain ⟨res_a, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ nofun
        have hval := stepEval_val_inv ha₂
        subst hval
        cases hra with
        | val hva =>
          obtain ⟨res₂, hb₂, hrb⟩ :=
            StepEval.of_simExpr hprog (SimExpr.subst x hb_sim hva) he₂ hne
          exact ⟨res₂, hb₂, hrb⟩
      | redLetVar _ _ ha_sim _ _ =>
        obtain ⟨res_a, ha₂, _⟩ := StepEval.of_simExpr hprog ha_sim he₁ nofun
        exact (not_stepEval_var ha₂).elim
    | .letAbort he₁ habort => by
      cases hsim with
      | letIn _ ha_sim hb_sim =>
        obtain ⟨res₂, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ hne
        exact ⟨res₂, .letAbort ha₂ (hra.isAbort habort), hra⟩
      | redLetVal _ ha_sim _ =>
        obtain ⟨res_a, ha₂, hra⟩ := StepEval.of_simExpr hprog ha_sim he₁ hne
        exact (not_stepEval_val_abort ha₂ (hra.isAbort habort)).elim
      | redLetVar _ _ ha_sim _ _ =>
        obtain ⟨res_a, ha₂, _⟩ := StepEval.of_simExpr hprog ha_sim he₁ hne
        exact (not_stepEval_var ha₂).elim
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
                StepEval.of_simExpr hprog (SimExpr.subst x hb_sim hva) hbody hne
              exact ⟨res₂, .appVal hef₂ hea₂ hbody₂, hr⟩
      | redAppVal y hf_sim ha_sim =>
        obtain ⟨res_f, hef₂, hrf⟩ := StepEval.of_simExpr hprog hf_sim hef nofun
        have hf_inv := stepEval_lam_inv hef₂
        subst hf_inv
        cases hrf with
        | val hvf =>
          cases hvf with
          | lam _ hb_sim =>
            obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
            have ha_inv := stepEval_val_inv hea₂
            subst ha_inv
            cases hra with
            | val hva =>
              obtain ⟨res₂, hbody₂, hr⟩ :=
                StepEval.of_simExpr hprog (SimExpr.subst x hb_sim hva) hbody hne
              have hne₂ : res₂ ≠ .div := by rintro rfl; cases hr; contradiction
              have hbody₂' := StepEval.mono_fuel (Nat.le_succ _) hbody₂ hne₂
              exact ⟨res₂, hbody₂', hr⟩
      | redAppVar y z hf_sim ha_sim hcan =>
        obtain ⟨res_a, hea₂, _⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
        exact (not_stepEval_var hea₂).elim
      | redAppToLet y hf_sim ha_sim =>
        obtain ⟨res_f, hef₂, hrf⟩ := StepEval.of_simExpr hprog hf_sim hef nofun
        have hf_inv := stepEval_lam_inv hef₂
        subst hf_inv
        cases hrf with
        | val hvf =>
          cases hvf with
          | lam _ hb_sim =>
            obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
            cases hra with
            | val hva =>
              obtain ⟨res₂, hbody₂, hr⟩ :=
                StepEval.of_simExpr hprog (SimExpr.subst x hb_sim hva) hbody hne
              have hne₂ : res₂ ≠ .div := by rintro rfl; cases hr; contradiction
              have hbody₂' := StepEval.mono_fuel (Nat.le_succ _) hbody₂ hne₂
              exact ⟨res₂, .letVal hea₂ hbody₂', hr⟩
      | redAppId y hf_sim ha_sim =>
        obtain ⟨res_f, hef₂, hrf⟩ := StepEval.of_simExpr hprog hf_sim hef nofun
        have hf_inv := stepEval_lam_inv hef₂
        subst hf_inv
        cases hrf with
        | val hvf =>
          cases hvf with
          | lam _ hb_sim =>
            obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea nofun
            cases hra with
            | @val _ v₂ hva =>
              have hsub := SimExpr.subst x hb_sim hva
              simp only [Expr.subst, beq_self_eq_true, ite_true] at hsub
              obtain ⟨res₂, hbody₂, hr⟩ := StepEval.of_simExpr hprog hsub hbody hne
              cases hbody₂ with
              | zero => cases hne (by cases hr; rfl)
              | val _ _ =>
                exact ⟨_, hea₂, hr⟩
    | .appAbortFn hef habort => by
      cases hsim with
      | app hf_sim ha_sim =>
        obtain ⟨res₂, hef₂, hr⟩ := StepEval.of_simExpr hprog hf_sim hef hne
        exact ⟨res₂, .appAbortFn hef₂ (hr.isAbort habort), hr⟩
      | redAppVal _ hf_sim _ | redAppVar _ _ hf_sim _ _
      | redAppToLet _ hf_sim _ | redAppId _ hf_sim _ =>
        obtain ⟨res_f, hef₂, hr⟩ := StepEval.of_simExpr hprog hf_sim hef hne
        exact (not_stepEval_lam_abort hef₂ (hr.isAbort habort)).elim
    | .appAbortArg hef hea habort => by
      cases hsim with
      | app hf_sim ha_sim =>
        obtain ⟨res_f, hef₂, hrf⟩ := StepEval.of_simExpr hprog hf_sim hef nofun
        cases hrf with
        | val hvf =>
          obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
          exact ⟨res₂, .appAbortArg hef₂ hea₂ (hra.isAbort habort), hra⟩
      | redAppVal _ _ ha_sim =>
        obtain ⟨res_a, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        exact (not_stepEval_val_abort hea₂ (hra.isAbort habort)).elim
      | redAppVar _ _ _ ha_sim _ =>
        obtain ⟨res_a, hea₂, _⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        exact (not_stepEval_var hea₂).elim
      | redAppToLet _ _ ha_sim =>
        obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        exact ⟨res₂, .letAbort hea₂ (hra.isAbort habort), hra⟩
      | redAppId _ _ ha_sim =>
        obtain ⟨res₂, hea₂, hra⟩ := StepEval.of_simExpr hprog ha_sim hea hne
        exact ⟨res₂, hea₂, hra⟩

  theorem StepEvalArgs.of_simArgs {prog₁ prog₂ : Prog} {n : Nat} {args₁ args₂ : List Expr} {res₁ : Result ⊕ List Val}
      (hprog : SimProg prog₁ prog₂) (hsim : SimArgs args₁ args₂) (heval : StepEvalArgs prog₁ n args₁ res₁)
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

/-! ## Top-Level Semantic Preservation Theorems -/

/-- Full recursive semantic evaluation preservation:
if `e` evaluates to non-dividing result `res₁` in `prog`,
then `simplify e` evaluates to a simulated result in `simplifyProg prog`. -/
theorem stepEval_simplify {prog : Prog} {n : Nat} {e : Expr} {res₁ : Result}
    (heval : StepEval prog n e res₁) (hne : res₁ ≠ .div) :
    ∃ res₂, StepEval (simplifyProg prog) n (simplify e) res₂ ∧ SimResult res₁ res₂ :=
  StepEval.of_simExpr (simProg_simplifyProg prog) (simExpr_simplify e) heval hne

/-- When `e` evaluates to value `v₁`, `simplify e` evaluates to a simulated value `v₂`. -/
theorem stepEval_simplify_val_sim {prog : Prog} {n : Nat} {e : Expr} {v₁ : Val}
    (heval : StepEval prog n e (.val v₁)) :
    ∃ v₂, StepEval (simplifyProg prog) n (simplify e) (.val v₂) ∧ SimVal v₁ v₂ := by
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

/-- When `e` evaluates to a non-lambda value `v` (e.g. int, bool, unit, pair),
`simplify e` evaluates to the EXACT SAME value `v`. -/
theorem stepEval_simplify_val_of_hasNoLam {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (heval : StepEval prog n e (.val v)) (hnolam : v.hasNoLam) :
    StepEval (simplifyProg prog) n (simplify e) (.val v) := by
  obtain ⟨v₂, heval₂, hv⟩ := stepEval_simplify_val_sim heval
  have heq := SimVal.eq_of_hasNoLam hv hnolam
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
