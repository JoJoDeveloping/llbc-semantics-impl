import LeanDev.HLLC.Simplifier
import LeanDev.HLLC.Simplifier.Typing
import LeanDev.HLLC.Iris.WeakestPre

namespace LeanDev.HLLC
open LeanDev.LLBC (Var UnOp BinOp)

/-! # Semantic Correctness of the HLLC Simplifier

The simplifier is related to its input by iterated syntactic parallel reduction (`SimExprN`,
`SimFunDeclListN`), whose steps are typing-preserving (`TyPres`). On top of this, the
weakest-precondition section proves the simplifier correct w.r.t. `LeanDev.HLLC.Iris.wp` in both
directions (`wp_simplify`, `wp_simplify_symm`), for well-typed programs and expressions. -/

/-! ## Substitution Simp Lemmas -/

@[simp]
theorem subst_var_same (x : Var) (v : Val) : (.var x : Expr).subst x v = .val v := by
  simp [Expr.subst]

@[simp]
theorem subst_val (x : Var) (v w : Val) : (.val w : Expr).subst x v = .val w := by
  simp [Expr.subst]

/-! ## Syntactic Parallel Reduction (`CongrExpr`, `SimExpr`, `SimVal`, `SimArgs`) -/

mutual
  /-- Pure structural congruence relating expressions identical except for `SimVal`-related values. -/
  inductive CongrExpr : Expr → Expr → Prop where
    | val {v₁ v₂ : Val} : SimVal v₁ v₂ → CongrExpr (.val v₁) (.val v₂)
    | var (x : Var) : CongrExpr (.var x) (.var x)
    | panic : CongrExpr .panic .panic
    | ub : CongrExpr .ub .ub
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
    | magic (op : MagicName) (τ : Ty) {args₁ args₂ : List Expr} :
        CongrArgs args₁ args₂ → CongrExpr (.magic op τ args₁) (.magic op τ args₂)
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
    | ub {bound} : SimExpr bound .ub .ub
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
    | magic {bound} (op : MagicName) (τ : Ty) {args₁ args₂ : List Expr} :
        SimArgs bound args₁ args₂ → SimExpr bound (.magic op τ args₁) (.magic op τ args₂)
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
    | valInl {bound} {v₁ : Val} {e₂ : Expr} :
        SimExpr bound (.val v₁) e₂ → SimExpr bound (.val (.inl v₁)) (.inl e₂)
    | valInr {bound} {v₁ : Val} {e₂ : Expr} :
        SimExpr bound (.val v₁) e₂ → SimExpr bound (.val (.inr v₁)) (.inr e₂)
    | valFst {bound} {v₁₀ v₁₁ : Val} {e₂ : Expr} :
        SimExpr bound (.val (.pair v₁₀ v₁₁)) e₂ →
        SimExpr bound (.val v₁₀) (.fst e₂)
    | valSnd {bound} {v₁₀ v₁₁ : Val} {e₂ : Expr} :
        SimExpr bound (.val (.pair v₁₀ v₁₁)) e₂ →
        SimExpr bound (.val v₁₁) (.snd e₂)
    | redLetSimple {bound} (x : Var) {s₁ s₂ b₁ b₂ : Expr} :
        CongrExpr s₁ s₂ → s₂.isSimple = true →
        b₂.canSubstSimpleExpr x s₂ = true → CongrExpr b₁ b₂ →
        SimExpr bound (.letIn x s₁ b₁) (b₂.substSimpleExpr x s₂)
    | redAppSimple {bound} (x : Var) {b₁ b₂ s₁ s₂ : Expr} :
        CongrExpr b₁ b₂ → CongrExpr s₁ s₂ →
        s₂.isSimple = true → b₂.canSubstSimpleExpr x s₂ = true →
        SimExpr bound (.app (.lam x b₁) s₁) (b₂.substSimpleExpr x s₂)
    | redAppToLet {bound} (x : Var) {b₁ b₂ a₁ a₂ : Expr} :
        CongrExpr b₁ b₂ → SimExpr bound a₁ a₂ →
        SimExpr bound (.app (.lam x b₁) a₁) (.letIn x a₂ b₂)
    | redAppId {bound} (x : Var) {a₁ a₂ : Expr} :
        SimExpr bound a₁ a₂ → SimExpr bound (.app (.lam x (.var x)) a₁) a₂
    | redLetId {bound} (x : Var) {a₁ a₂ : Expr} :
        SimExpr bound a₁ a₂ → SimExpr bound (.letIn x a₁ (.var x)) a₂
    | redFstPair {bound} {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        CongrExpr e₁₀ e₂₀ → CongrExpr e₁₁ e₂₁ → e₂₁.isSimple = true →
        SimExpr bound (.fst (.pair e₁₀ e₁₁)) e₂₀
    | redSndPair {bound} {e₁₀ e₁₁ e₂₀ e₂₁ : Expr} :
        CongrExpr e₁₀ e₂₀ → CongrExpr e₁₁ e₂₁ → e₂₀.isSimple = true →
        SimExpr bound (.snd (.pair e₁₀ e₁₁)) e₂₁
    | redFstValPair {bound} {v₁₀ v₁₁ v₂₀ v₂₁ : Val} :
        SimVal v₁₀ v₂₀ → SimVal v₁₁ v₂₁ →
        SimExpr bound (.fst (.val (.pair v₁₀ v₁₁))) (.val v₂₀)
    | redSndValPair {bound} {v₁₀ v₁₁ v₂₀ v₂₁ : Val} :
        SimVal v₁₀ v₂₀ → SimVal v₁₁ v₂₁ →
        SimExpr bound (.snd (.val (.pair v₁₀ v₁₁))) (.val v₂₁)

  inductive SimVal : Val → Val → Prop where
    | lit (l : LeanDev.LLBC.Lit) : SimVal (.lit l) (.lit l)
    | rawPtr (bi off : Nat) : SimVal (.rawPtr bi off) (.rawPtr bi off)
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
    | .ub => .ub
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
    | .magic op τ args => .magic op τ (SimArgs.refl args)
    | .loop ei x eb => .loop x (SimExpr.refl ei) (SimExpr.refl eb)

  theorem SimVal.refl : (v : Val) → SimVal v v
    | .lit l => .lit l
    | .rawPtr bi off => .rawPtr bi off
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
    | .ub => .ub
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
    | .magic op τ args => .magic op τ (CongrArgs.refl args)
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
    | .ub => exact .ub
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
    | .magic op τ hcs => exact .magic op τ hcs.toSimArgs
    | .loop x hci hcb => exact .loop x hci.toSimExpr hcb.toSimExpr

  theorem CongrArgs.toSimArgs {bound : List Var} {as₁ as₂ : List Expr}
      (hc : CongrArgs as₁ as₂) : SimArgs bound as₁ as₂ := by
    match hc with
    | .nil => exact .nil
    | .cons hce hces => exact .cons hce.toSimExpr hces.toSimArgs
end

theorem simExpr_of_substSimple {bound : List Var} {x : Var} {a b e' : Expr}
    (h : Expr.substSimple x a b = some e') :
    SimExpr bound (.letIn x a b) e' := by
  obtain ⟨⟨hs, _, hcan⟩, rfl⟩ := Expr.substSimple_some_iff.mp h
  exact .redLetSimple x (.refl _) hs hcan (.refl _)

theorem simExpr_betaStep {bound : List Var} (x : Var) (body ea : Expr) :
    SimExpr bound (.app (.lam x body) ea) (betaStep x body ea) := by
  unfold betaStep
  split
  · rename_i hid
    have heq := Expr.eq_var_of_isVarOf hid
    subst heq
    exact .redAppId x (.refl _)
  · split
    · split
      · rename_i e_sub hsub
        obtain ⟨⟨hs, _, hcan⟩, rfl⟩ := Expr.substSimple_some_iff.mp hsub
        exact .redAppSimple x (.refl _) (.refl _) hs hcan
      · exact .redAppToLet x (.refl _) (.refl _)
    · exact .redAppToLet x (.refl _) (.refl _)

theorem simExpr_valLam_of_closedIn {bound : List Var} {x : Var} {body : Expr}
    (hc : body.closedIn [x] = true) :
    SimExpr bound (.val (.lam x body)) (.lam x body) :=
  .valLam x (fun u _ => Expr.hasVar_lam_false_of_closedIn hc u) (.refl _)

theorem simExpr_of_simplifyHeadRecStep? {bound : List Var} {e e_red : Expr}
    (h : simplifyHeadRecStep? e = some e_red) :
    SimExpr bound e e_red := by
  match e with
  | .val v =>
    cases v with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        exact simExpr_valLam_of_closedIn hc
      · contradiction
    | pair v₀ v₁ =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h; subst h
        exact .valPair (.refl _) (.refl _)
    | inl v =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h; subst h
        exact .valInl (.refl _)
    | inr v =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h; subst h
        exact .valInr (.refl _)
    | lit _ | rawPtr _ _ => simp [simplifyHeadRecStep?] at h
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?] at h
    split at h
    · rename_i hid
      simp only [Option.some.injEq] at h; subst h
      have heq := Expr.eq_var_of_isVarOf hid
      subst heq
      exact .redLetId x (.refl _)
    · exact simExpr_of_substSimple h
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?, Option.some.injEq] at h
      subst h
      exact simExpr_betaStep x body ea
    | val v =>
      cases v with
      | lam x body =>
        simp only [simplifyHeadRecStep?] at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h; subst h
          exact .app (simExpr_valLam_of_closedIn hc) (.refl _)
        · contradiction
      | _ => simp [simplifyHeadRecStep?] at h
    | _ => simp [simplifyHeadRecStep?] at h
  | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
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
        exact .redFstPair (.refl _) (.refl _) hs₁
      · exact .refl _
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [simplifyHeadProj]
        exact .redFstValPair (.refl _) (.refl _)
      | _ => exact .refl _
    | _ => exact .refl _
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · rename_i hs₀
        exact .redSndPair (.refl _) (.refl _) hs₀
      · exact .refl _
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [simplifyHeadProj]
        exact .redSndValPair (.refl _) (.refl _)
      | _ => exact .refl _
    | _ => exact .refl _
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    exact .refl _

/-! ## Magic Return-Type Validity & Preservation (`MagicRetValid`, `MagicRetPres`) -/

mutual
  @[simp] def Expr.MagicRetValid (P : MagicName → Ty → Prop) : Expr → Prop
    | .val v => Val.MagicRetValid P v
    | .var _ | .panic | .ub => True
    | .unop _ e | .fst e | .snd e | .inl e | .inr e => Expr.MagicRetValid P e
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      Expr.MagicRetValid P e₀ ∧ Expr.MagicRetValid P e₁
    | .matchSum e _ e₀ _ e₁ =>
      Expr.MagicRetValid P e ∧ Expr.MagicRetValid P e₀ ∧ Expr.MagicRetValid P e₁
    | .ite ec et ee =>
      Expr.MagicRetValid P ec ∧ Expr.MagicRetValid P et ∧ Expr.MagicRetValid P ee
    | .letIn _ e₁ e₂ | .loop e₁ _ e₂ =>
      Expr.MagicRetValid P e₁ ∧ Expr.MagicRetValid P e₂
    | .lam _ b => Expr.MagicRetValid P b
    | .call _ args => Expr.MagicRetValidList P args
    | .magic op retTy args => P op retTy ∧ Expr.MagicRetValidList P args

  @[simp] def Expr.MagicRetValidList (P : MagicName → Ty → Prop) : List Expr → Prop
    | [] => True
    | e :: es => Expr.MagicRetValid P e ∧ Expr.MagicRetValidList P es

  @[simp] def Val.MagicRetValid (P : MagicName → Ty → Prop) : Val → Prop
    | .lit _ | .rawPtr _ _ => True
    | .pair v₀ v₁ => Val.MagicRetValid P v₀ ∧ Val.MagicRetValid P v₁
    | .inl v | .inr v => Val.MagicRetValid P v
    | .lam _ b => Expr.MagicRetValid P b
end

@[simp] def _root_.LeanDev.HLLC.Iris.RtVal.MagicRetValid (P : MagicName → Ty → Prop) :
    LeanDev.HLLC.Iris.RtVal → Prop
  | .val v => Val.MagicRetValid P v
  | .panic => True

def Prog.MagicRetValid (P : MagicName → Ty → Prop) (prog : Prog) : Prop :=
  ∀ fd ∈ prog, Expr.MagicRetValid P fd.body

mutual
  theorem Expr.magicRetValid_top (e : Expr) : Expr.MagicRetValid (fun _ _ => True) e := by
    match e with
    | .val v => exact Val.magicRetValid_top v
    | .var _ | .panic | .ub => trivial
    | .unop _ e | .fst e | .snd e | .inl e | .inr e | .lam _ e => exact Expr.magicRetValid_top e
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ | .letIn _ e₀ e₁ | .loop e₀ _ e₁ =>
      exact And.intro (Expr.magicRetValid_top e₀) (Expr.magicRetValid_top e₁)
    | .matchSum e _ e₀ _ e₁ | .ite e e₀ e₁ =>
      exact And.intro (Expr.magicRetValid_top e)
        (And.intro (Expr.magicRetValid_top e₀) (Expr.magicRetValid_top e₁))
    | .call _ args => exact Expr.magicRetValidList_top args
    | .magic _ _ args => exact And.intro trivial (Expr.magicRetValidList_top args)

  theorem Expr.magicRetValidList_top (es : List Expr) :
      Expr.MagicRetValidList (fun _ _ => True) es := by
    match es with
    | [] => trivial
    | e :: es => exact And.intro (Expr.magicRetValid_top e) (Expr.magicRetValidList_top es)

  theorem Val.magicRetValid_top (v : Val) : Val.MagicRetValid (fun _ _ => True) v := by
    match v with
    | .lit _ | .rawPtr _ _ => trivial
    | .pair v₀ v₁ => exact And.intro (Val.magicRetValid_top v₀) (Val.magicRetValid_top v₁)
    | .inl v | .inr v => exact Val.magicRetValid_top v
    | .lam _ b => exact Expr.magicRetValid_top b
end

@[simp] theorem Expr.magicRetValid_top_iff (e : Expr) :
    Expr.MagicRetValid (fun _ _ => True) e ↔ True :=
  ⟨fun _ => trivial, fun _ => e.magicRetValid_top⟩

@[simp] theorem Prog.magicRetValid_top_iff (prog : Prog) :
    Prog.MagicRetValid (fun _ _ => True) prog ↔ True :=
  ⟨fun _ => trivial, fun _ fd _ => fd.body.magicRetValid_top⟩

mutual
  theorem Expr.magicRetValid_subst {P : MagicName → Ty → Prop} {e : Expr} {x : Var} {v : Val}
      (he : Expr.MagicRetValid P e) (hv : Val.MagicRetValid P v) :
      Expr.MagicRetValid P (e.subst x v) := by
    match e with
    | .val _ | .panic | .ub => exact he
    | .var y =>
      dsimp [Expr.subst]
      split
      · exact hv
      · exact trivial
    | .unop _ e' | .fst e' | .snd e' | .inl e' | .inr e' =>
      exact Expr.magicRetValid_subst (e := e') he hv
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      exact And.intro (Expr.magicRetValid_subst he.1 hv) (Expr.magicRetValid_subst he.2 hv)
    | .matchSum e' _ e₀ _ e₁ =>
      dsimp [Expr.subst, Expr.MagicRetValid]
      refine ⟨Expr.magicRetValid_subst he.1 hv, ?_, ?_⟩
      · split
        · exact he.2.1
        · exact Expr.magicRetValid_subst he.2.1 hv
      · split
        · exact he.2.2
        · exact Expr.magicRetValid_subst he.2.2 hv
    | .ite ec et ee =>
      exact And.intro (Expr.magicRetValid_subst he.1 hv)
        (And.intro (Expr.magicRetValid_subst he.2.1 hv) (Expr.magicRetValid_subst he.2.2 hv))
    | .letIn _ e₁ e₂ | .loop e₁ _ e₂ =>
      dsimp [Expr.subst, Expr.MagicRetValid]
      refine ⟨Expr.magicRetValid_subst he.1 hv, ?_⟩
      split
      · exact he.2
      · exact Expr.magicRetValid_subst he.2 hv
    | .lam _ b =>
      dsimp [Expr.subst]
      split
      · exact he
      · exact Expr.magicRetValid_subst (e := b) he hv
    | .call _ args => exact Expr.magicRetValidList_subst he hv
    | .magic _ _ args => exact And.intro he.1 (Expr.magicRetValidList_subst he.2 hv)

  theorem Expr.magicRetValidList_subst {P : MagicName → Ty → Prop} {es : List Expr} {x : Var}
      {v : Val} (hes : Expr.MagicRetValidList P es) (hv : Val.MagicRetValid P v) :
      Expr.MagicRetValidList P (Expr.substList x v es) := by
    match es with
    | [] => trivial
    | a :: rest =>
      exact And.intro (Expr.magicRetValid_subst hes.1 hv)
        (Expr.magicRetValidList_subst hes.2 hv)
end

theorem Expr.magicRetValid_substMany {P : MagicName → Ty → Prop} {e : Expr}
    {env : List (Var × Val)} (he : Expr.MagicRetValid P e)
    (henv : ∀ p ∈ env, Val.MagicRetValid P p.2) :
    Expr.MagicRetValid P (e.substMany env) := by
  induction env generalizing e with
  | nil => exact he
  | cons p ps ih =>
    exact ih (Expr.magicRetValid_subst he (henv p List.mem_cons_self))
      (fun q hq => henv q (List.mem_cons_of_mem p hq))

mutual
  theorem Expr.magicRetValid_substSimpleExpr {P : MagicName → Ty → Prop} {e s : Expr} {x : Var}
      (he : Expr.MagicRetValid P e) (hs : Expr.MagicRetValid P s) :
      Expr.MagicRetValid P (e.substSimpleExpr x s) := by
    match e with
    | .val _ | .panic | .ub => exact he
    | .var y =>
      dsimp [Expr.substSimpleExpr]
      split
      · exact hs
      · exact trivial
    | .unop _ e' | .fst e' | .snd e' | .inl e' | .inr e' =>
      exact Expr.magicRetValid_substSimpleExpr (e := e') he hs
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      exact And.intro (Expr.magicRetValid_substSimpleExpr he.1 hs)
        (Expr.magicRetValid_substSimpleExpr he.2 hs)
    | .matchSum e' x₀ e₀ x₁ e₁ =>
      dsimp [Expr.substSimpleExpr, Expr.MagicRetValid]
      refine ⟨Expr.magicRetValid_substSimpleExpr he.1 hs, ?_, ?_⟩
      · split
        · exact he.2.1
        · exact Expr.magicRetValid_substSimpleExpr he.2.1 hs
      · split
        · exact he.2.2
        · exact Expr.magicRetValid_substSimpleExpr he.2.2 hs
    | .ite ec et ee =>
      exact And.intro (Expr.magicRetValid_substSimpleExpr he.1 hs)
        (And.intro (Expr.magicRetValid_substSimpleExpr he.2.1 hs)
          (Expr.magicRetValid_substSimpleExpr he.2.2 hs))
    | .letIn z e₁ e₂ =>
      dsimp [Expr.substSimpleExpr, Expr.MagicRetValid]
      refine ⟨Expr.magicRetValid_substSimpleExpr he.1 hs, ?_⟩
      split
      · exact he.2
      · exact Expr.magicRetValid_substSimpleExpr he.2 hs
    | .loop e₁ z e₂ =>
      dsimp [Expr.substSimpleExpr, Expr.MagicRetValid]
      refine ⟨Expr.magicRetValid_substSimpleExpr he.1 hs, ?_⟩
      split
      · exact he.2
      · exact Expr.magicRetValid_substSimpleExpr he.2 hs
    | .lam z b =>
      dsimp [Expr.substSimpleExpr]
      split
      · exact he
      · exact Expr.magicRetValid_substSimpleExpr (e := b) he hs
    | .call _ args =>
      dsimp [Expr.substSimpleExpr, Expr.MagicRetValid]
      exact Expr.magicRetValidList_substSimpleExpr he hs
    | .magic _ _ args =>
      dsimp [Expr.substSimpleExpr, Expr.MagicRetValid]
      exact And.intro he.1 (Expr.magicRetValidList_substSimpleExpr he.2 hs)

  theorem Expr.magicRetValidList_substSimpleExpr {P : MagicName → Ty → Prop}
      {es : List Expr} {s : Expr} {x : Var}
      (hes : Expr.MagicRetValidList P es) (hs : Expr.MagicRetValid P s) :
      Expr.MagicRetValidList P (Expr.substSimpleExprList es x s) := by
    match es with
    | [] => trivial
    | a :: rest =>
      exact And.intro (Expr.magicRetValid_substSimpleExpr hes.1 hs)
        (Expr.magicRetValidList_substSimpleExpr hes.2 hs)
end

/-- `e₁ ↦ e₂` preserves magic return-type validity under every predicate `P`. -/
def MagicRetPres (e₁ e₂ : Expr) : Prop :=
  ∀ (P : MagicName → Ty → Prop), Expr.MagicRetValid P e₁ → Expr.MagicRetValid P e₂

/-- Pointwise preservation of magic return-type validity on argument lists. -/
def MagicRetPresArgs (as₁ as₂ : List Expr) : Prop :=
  ∀ (P : MagicName → Ty → Prop), Expr.MagicRetValidList P as₁ → Expr.MagicRetValidList P as₂

namespace MagicRetPres

theorem refl (e : Expr) : MagicRetPres e e := fun _ h => h

theorem unop (op : UnOp) {a b : Expr} (h : MagicRetPres a b) :
    MagicRetPres (.unop op a) (.unop op b) :=
  fun P he => h P he

theorem binop (op : BinOp) {a₁ a₂ c₁ c₂ : Expr} (ha : MagicRetPres a₁ a₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.binop op a₁ c₁) (.binop op a₂ c₂) :=
  fun P he => ⟨ha P he.1, hc P he.2⟩

theorem pair {a₁ a₂ c₁ c₂ : Expr} (ha : MagicRetPres a₁ a₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.pair a₁ c₁) (.pair a₂ c₂) :=
  fun P he => ⟨ha P he.1, hc P he.2⟩

theorem fst {a b : Expr} (h : MagicRetPres a b) : MagicRetPres (.fst a) (.fst b) :=
  fun P he => h P he

theorem snd {a b : Expr} (h : MagicRetPres a b) : MagicRetPres (.snd a) (.snd b) :=
  fun P he => h P he

theorem inl {a b : Expr} (h : MagicRetPres a b) : MagicRetPres (.inl a) (.inl b) :=
  fun P he => h P he

theorem inr {a b : Expr} (h : MagicRetPres a b) : MagicRetPres (.inr a) (.inr b) :=
  fun P he => h P he

theorem matchSum (x₀ x₁ : Var) {a₁ a₂ b₁ b₂ c₁ c₂ : Expr}
    (ha : MagicRetPres a₁ a₂) (hb : MagicRetPres b₁ b₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.matchSum a₁ x₀ b₁ x₁ c₁) (.matchSum a₂ x₀ b₂ x₁ c₂) :=
  fun P he => ⟨ha P he.1, hb P he.2.1, hc P he.2.2⟩

theorem ite {a₁ a₂ b₁ b₂ c₁ c₂ : Expr}
    (ha : MagicRetPres a₁ a₂) (hb : MagicRetPres b₁ b₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.ite a₁ b₁ c₁) (.ite a₂ b₂ c₂) :=
  fun P he => ⟨ha P he.1, hb P he.2.1, hc P he.2.2⟩

theorem letIn (x : Var) {a₁ a₂ c₁ c₂ : Expr} (ha : MagicRetPres a₁ a₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.letIn x a₁ c₁) (.letIn x a₂ c₂) :=
  fun P he => ⟨ha P he.1, hc P he.2⟩

theorem lam (x : Var) {a b : Expr} (h : MagicRetPres a b) : MagicRetPres (.lam x a) (.lam x b) :=
  fun P he => h P he

theorem app {a₁ a₂ c₁ c₂ : Expr} (ha : MagicRetPres a₁ a₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.app a₁ c₁) (.app a₂ c₂) :=
  fun P he => ⟨ha P he.1, hc P he.2⟩

theorem call (fn : LeanDev.LLBC.FunName) {as₁ as₂ : List Expr} (h : MagicRetPresArgs as₁ as₂) :
    MagicRetPres (.call fn as₁) (.call fn as₂) :=
  fun P he => h P he

theorem magic (op : MagicName) (τ_ret : Ty) {as₁ as₂ : List Expr} (h : MagicRetPresArgs as₁ as₂) :
    MagicRetPres (.magic op τ_ret as₁) (.magic op τ_ret as₂) :=
  fun P he => ⟨he.1, h P he.2⟩

theorem loop (x : Var) {a₁ a₂ c₁ c₂ : Expr} (ha : MagicRetPres a₁ a₂) (hc : MagicRetPres c₁ c₂) :
    MagicRetPres (.loop a₁ x c₁) (.loop a₂ x c₂) :=
  fun P he => ⟨ha P he.1, hc P he.2⟩

end MagicRetPres

theorem MagicRetPresArgs.refl (es : List Expr) : MagicRetPresArgs es es := fun _ h => h

theorem MagicRetPresArgs.cons {e₁ e₂ : Expr} {es₁ es₂ : List Expr}
    (he : MagicRetPres e₁ e₂) (hes : MagicRetPresArgs es₁ es₂) :
    MagicRetPresArgs (e₁ :: es₁) (e₂ :: es₂) :=
  fun P he' => ⟨he P he'.1, hes P he'.2⟩

theorem simplifyHeadProj_magicRetValid (e : Expr) : MagicRetPres e (simplifyHeadProj e) := by
  intro P he
  match e with
  | .fst inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · exact he.1
      · exact he
    | val v =>
      cases v with
      | pair v₀ v₁ => exact he.1
      | _ => exact he
    | _ => exact he
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · exact he.2
      · exact he
    | val v =>
      cases v with
      | pair v₀ v₁ => exact he.2
      | _ => exact he
    | _ => exact he
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    exact he

theorem simplifyHeadRecStep?_magicRetValid {e e_red : Expr}
    (h : simplifyHeadRecStep? e = some e_red) : MagicRetPres e e_red := by
  intro P he
  match e with
  | .val v =>
    cases v with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact he
      · contradiction
    | pair v₀ v₁ =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h; subst h; exact ⟨he.1, he.2⟩
    | inl v =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h; subst h; exact he
    | inr v =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h; subst h; exact he
    | lit _ | rawPtr _ _ => simp [simplifyHeadRecStep?] at h
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact he.1
    · obtain ⟨_, rfl⟩ := Expr.substSimple_some_iff.mp h
      exact Expr.magicRetValid_substSimpleExpr he.2 he.1
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?, Option.some.injEq] at h
      subst h
      unfold betaStep
      split
      · exact he.2
      · split
        · split
          · rename_i hsub
            obtain ⟨_, rfl⟩ := Expr.substSimple_some_iff.mp hsub
            exact Expr.magicRetValid_substSimpleExpr he.1 he.2
          · exact ⟨he.2, he.1⟩
        · exact ⟨he.2, he.1⟩
    | val v =>
      cases v with
      | lam x body =>
        simp only [simplifyHeadRecStep?] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; exact he
        · contradiction
      | _ => simp [simplifyHeadRecStep?] at h
    | _ => simp [simplifyHeadRecStep?] at h
  | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    simp [simplifyHeadRecStep?] at h

/-! ## Typing-Preserving Rewrites (`TyPres`, `TyPresArgs`) -/

/-- `e₁ ↦ e₂` preserves typing in every program and every typing context. -/
def TyPres (e₁ e₂ : Expr) : Prop :=
  ∀ (prog : Prog) (Γ : TyEnv) (τ : Ty), HasType prog Γ e₁ τ → HasType prog Γ e₂ τ

/-- Pointwise typing preservation of argument lists. -/
def TyPresArgs (as₁ as₂ : List Expr) : Prop :=
  ∀ (prog : Prog) (Γ : TyEnv) (τs : List Ty),
    ArgsHaveType prog Γ as₁ τs → ArgsHaveType prog Γ as₂ τs

namespace TyPres

theorem refl (e : Expr) : TyPres e e := fun _ _ _ h => h

theorem ub : TyPres .ub .ub := refl .ub

theorem unop (op : UnOp) {a b : Expr} (h : TyPres a b) : TyPres (.unop op a) (.unop op b) := by
  intro p Γ τ ht; cases ht with | unop he hop => exact .unop (h _ _ _ he) hop

theorem binop (op : BinOp) {a₁ a₂ c₁ c₂ : Expr} (ha : TyPres a₁ a₂) (hc : TyPres c₁ c₂) :
    TyPres (.binop op a₁ c₁) (.binop op a₂ c₂) := by
  intro p Γ τ ht; cases ht with | binop h₀ h₁ hop => exact .binop (ha _ _ _ h₀) (hc _ _ _ h₁) hop

theorem pair {a₁ a₂ c₁ c₂ : Expr} (ha : TyPres a₁ a₂) (hc : TyPres c₁ c₂) :
    TyPres (.pair a₁ c₁) (.pair a₂ c₂) := by
  intro p Γ τ ht; cases ht with | pair h₀ h₁ => exact .pair (ha _ _ _ h₀) (hc _ _ _ h₁)

theorem fst {a b : Expr} (h : TyPres a b) : TyPres (.fst a) (.fst b) := by
  intro p Γ τ ht; cases ht with | fst he => exact .fst (h _ _ _ he)

theorem snd {a b : Expr} (h : TyPres a b) : TyPres (.snd a) (.snd b) := by
  intro p Γ τ ht; cases ht with | snd he => exact .snd (h _ _ _ he)

theorem inl {a b : Expr} (h : TyPres a b) : TyPres (.inl a) (.inl b) := by
  intro p Γ τ ht; cases ht with | inl he => exact .inl (h _ _ _ he)

theorem inr {a b : Expr} (h : TyPres a b) : TyPres (.inr a) (.inr b) := by
  intro p Γ τ ht; cases ht with | inr he => exact .inr (h _ _ _ he)

theorem matchSum (x₀ x₁ : Var) {a₁ a₂ b₁ b₂ c₁ c₂ : Expr}
    (ha : TyPres a₁ a₂) (hb : TyPres b₁ b₂) (hc : TyPres c₁ c₂) :
    TyPres (.matchSum a₁ x₀ b₁ x₁ c₁) (.matchSum a₂ x₀ b₂ x₁ c₂) := by
  intro p Γ τ ht
  cases ht with
  | matchSum he he₀ he₁ => exact .matchSum (ha _ _ _ he) (hb _ _ _ he₀) (hc _ _ _ he₁)

theorem ite {a₁ a₂ b₁ b₂ c₁ c₂ : Expr}
    (ha : TyPres a₁ a₂) (hb : TyPres b₁ b₂) (hc : TyPres c₁ c₂) :
    TyPres (.ite a₁ b₁ c₁) (.ite a₂ b₂ c₂) := by
  intro p Γ τ ht
  cases ht with | ite hc' ht' he' => exact .ite (ha _ _ _ hc') (hb _ _ _ ht') (hc _ _ _ he')

theorem letIn (x : Var) {a₁ a₂ c₁ c₂ : Expr} (ha : TyPres a₁ a₂) (hc : TyPres c₁ c₂) :
    TyPres (.letIn x a₁ c₁) (.letIn x a₂ c₂) := by
  intro p Γ τ ht; cases ht with | letIn h₁ h₂ => exact .letIn (ha _ _ _ h₁) (hc _ _ _ h₂)

theorem lam (x : Var) {a b : Expr} (h : TyPres a b) : TyPres (.lam x a) (.lam x b) := by
  intro p Γ τ ht; cases ht with | lam hb => exact .lam (h _ _ _ hb)

theorem app {a₁ a₂ c₁ c₂ : Expr} (ha : TyPres a₁ a₂) (hc : TyPres c₁ c₂) :
    TyPres (.app a₁ c₁) (.app a₂ c₂) := by
  intro p Γ τ ht; cases ht with | app hf ha' => exact .app (ha _ _ _ hf) (hc _ _ _ ha')

theorem call (fn : LeanDev.LLBC.FunName) {as₁ as₂ : List Expr} (h : TyPresArgs as₁ as₂) :
    TyPres (.call fn as₁) (.call fn as₂) := by
  intro p Γ τ ht; cases ht with | call hfind hargs => exact .call hfind (h _ _ _ hargs)

theorem magic (op : MagicName) (τ_ret : Ty) {as₁ as₂ : List Expr} (h : TyPresArgs as₁ as₂) :
    TyPres (.magic op τ_ret as₁) (.magic op τ_ret as₂) := by
  intro p Γ τ ht; cases ht with | magic hargs => exact .magic (h _ _ _ hargs)

theorem loop (x : Var) {a₁ a₂ c₁ c₂ : Expr} (ha : TyPres a₁ a₂) (hc : TyPres c₁ c₂) :
    TyPres (.loop a₁ x c₁) (.loop a₂ x c₂) := by
  intro p Γ τ ht; cases ht with | loop hi hb => exact .loop (ha _ _ _ hi) (hc _ _ _ hb)

end TyPres

theorem TyPresArgs.refl (es : List Expr) : TyPresArgs es es := fun _ _ _ h => h

theorem TyPresArgs.cons {e₁ e₂ : Expr} {es₁ es₂ : List Expr}
    (he : TyPres e₁ e₂) (hes : TyPresArgs es₁ es₂) : TyPresArgs (e₁ :: es₁) (e₂ :: es₂) := by
  intro p Γ τs ht; cases ht with | cons h hs => exact .cons (he _ _ _ h) (hes _ _ _ hs)

/-! ## Iterated Parallel Reduction (`SimExprN`, `SimArgsN`)

Each step of an iterated reduction is a `SimExpr` step that is also typing-preserving
(`TyPres`), so the intermediate terms of a simplification chain stay well-typed. -/

inductive SimExprN (bound : List Var) : Nat → Expr → Expr → Prop where
  | zero (e : Expr) : SimExprN bound 0 e e
  | step {k : Nat} {e₁ e₂ e₃ : Expr} :
      SimExpr bound e₁ e₂ → TyPres e₁ e₂ → MagicRetPres e₁ e₂ →
      SimExprN bound k e₂ e₃ → SimExprN bound (k + 1) e₁ e₃

inductive SimArgsN (bound : List Var) : Nat → List Expr → List Expr → Prop where
  | zero (args : List Expr) : SimArgsN bound 0 args args
  | step {k : Nat} {a₁ a₂ a₃ : List Expr} :
      SimArgs bound a₁ a₂ → TyPresArgs a₁ a₂ → MagicRetPresArgs a₁ a₂ →
      SimArgsN bound k a₂ a₃ → SimArgsN bound (k + 1) a₁ a₃

theorem SimExprN.trans {bound : List Var} {k₁ k₂ : Nat} {e₁ e₂ e₃ : Expr}
    (h₁ : SimExprN bound k₁ e₁ e₂) (h₂ : SimExprN bound k₂ e₂ e₃) :
    SimExprN bound (k₁ + k₂) e₁ e₃ := by
  induction h₁ with
  | zero _ => simpa only [Nat.zero_add] using h₂
  | @step k _ _ _ hs ht hm _ ih =>
    rw [Nat.succ_add]
    exact .step hs ht hm (ih h₂)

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
    · exact .step (.refl e₁) (TyPres.refl e₁) (MagicRetPres.refl e₁) (ih h (by omega))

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
    · exact .step (.refl a₁) (TyPresArgs.refl a₁) (MagicRetPresArgs.refl a₁) (ih h (by omega))

theorem SimExprN.lift₁ {b₁ b₂ : List Var} {f : Expr → Expr}
    (hf : ∀ {a b}, SimExpr b₁ a b → SimExpr b₂ (f a) (f b))
    (hft : ∀ {a b}, TyPres a b → TyPres (f a) (f b))
    (hfm : ∀ {a b}, MagicRetPres a b → MagicRetPres (f a) (f b))
    {k : Nat} {e₁ e₂ : Expr} (h : SimExprN b₁ k e₁ e₂) :
    SimExprN b₂ k (f e₁) (f e₂) := by
  induction h with
  | zero e => exact .zero (f e)
  | step hs ht hm _ ih => exact .step (hf hs) (hft ht) (hfm hm) ih

theorem SimExprN.lift₂_eq {b₁ b₂ b₃ : List Var} {f : Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂}, SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ (f a₁ c₁) (f a₂ c₂))
    (hft : ∀ {a₁ a₂ c₁ c₂}, TyPres a₁ a₂ → TyPres c₁ c₂ → TyPres (f a₁ c₁) (f a₂ c₂))
    (hfm : ∀ {a₁ a₂ c₁ c₂},
      MagicRetPres a₁ a₂ → MagicRetPres c₁ c₂ → MagicRetPres (f a₁ c₁) (f a₂ c₂))
    {k : Nat} {a₁ a₂ c₁ c₂ : Expr}
    (ha : SimExprN b₁ k a₁ a₂) (hc : SimExprN b₂ k c₁ c₂) :
    SimExprN b₃ k (f a₁ c₁) (f a₂ c₂) := by
  induction k generalizing a₁ c₁ with
  | zero =>
    cases ha; cases hc; exact .zero _
  | succ k ih =>
    cases ha with
    | step hsa hta hma ha' =>
      cases hc with
      | step hsc htc hmc hc' =>
        exact .step (hf hsa hsc) (hft hta htc) (hfm hma hmc) (ih ha' hc')

theorem SimExprN.lift₂ {b₁ b₂ b₃ : List Var} {f : Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂}, SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ (f a₁ c₁) (f a₂ c₂))
    (hft : ∀ {a₁ a₂ c₁ c₂}, TyPres a₁ a₂ → TyPres c₁ c₂ → TyPres (f a₁ c₁) (f a₂ c₂))
    (hfm : ∀ {a₁ a₂ c₁ c₂},
      MagicRetPres a₁ a₂ → MagicRetPres c₁ c₂ → MagicRetPres (f a₁ c₁) (f a₂ c₂))
    {k₁ k₂ : Nat} {a₁ a₂ c₁ c₂ : Expr}
    (ha : SimExprN b₁ k₁ a₁ a₂) (hc : SimExprN b₂ k₂ c₁ c₂) :
    SimExprN b₃ (max k₁ k₂) (f a₁ c₁) (f a₂ c₂) :=
  SimExprN.lift₂_eq hf hft hfm (ha.mono (Nat.le_max_left _ _)) (hc.mono (Nat.le_max_right _ _))

theorem SimExprN.lift₃_eq {b₁ b₂ b₃ b₄ : List Var} {f : Expr → Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ d₁ d₂ → SimExpr b₄ (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    (hft : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      TyPres a₁ a₂ → TyPres c₁ c₂ → TyPres d₁ d₂ → TyPres (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    (hfm : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      MagicRetPres a₁ a₂ → MagicRetPres c₁ c₂ → MagicRetPres d₁ d₂ →
      MagicRetPres (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    {k : Nat} {a₁ a₂ c₁ c₂ d₁ d₂ : Expr}
    (ha : SimExprN b₁ k a₁ a₂) (hc : SimExprN b₂ k c₁ c₂) (hd : SimExprN b₃ k d₁ d₂) :
    SimExprN b₄ k (f a₁ c₁ d₁) (f a₂ c₂ d₂) := by
  induction k generalizing a₁ c₁ d₁ with
  | zero =>
    cases ha; cases hc; cases hd; exact .zero _
  | succ k ih =>
    cases ha with
    | step hsa hta hma ha' =>
      cases hc with
      | step hsc htc hmc hc' =>
        cases hd with
        | step hsd htd hmd hd' =>
          exact .step (hf hsa hsc hsd) (hft hta htc htd) (hfm hma hmc hmd) (ih ha' hc' hd')

theorem SimExprN.lift₃ {b₁ b₂ b₃ b₄ : List Var} {f : Expr → Expr → Expr → Expr}
    (hf : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      SimExpr b₁ a₁ a₂ → SimExpr b₂ c₁ c₂ → SimExpr b₃ d₁ d₂ → SimExpr b₄ (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    (hft : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      TyPres a₁ a₂ → TyPres c₁ c₂ → TyPres d₁ d₂ → TyPres (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    (hfm : ∀ {a₁ a₂ c₁ c₂ d₁ d₂},
      MagicRetPres a₁ a₂ → MagicRetPres c₁ c₂ → MagicRetPres d₁ d₂ →
      MagicRetPres (f a₁ c₁ d₁) (f a₂ c₂ d₂))
    {k₁ k₂ k₃ : Nat} {a₁ a₂ c₁ c₂ d₁ d₂ : Expr}
    (ha : SimExprN b₁ k₁ a₁ a₂) (hc : SimExprN b₂ k₂ c₁ c₂) (hd : SimExprN b₃ k₃ d₁ d₂) :
    SimExprN b₄ (max (max k₁ k₂) k₃) (f a₁ c₁ d₁) (f a₂ c₂ d₂) :=
  SimExprN.lift₃_eq hf hft hfm
    (ha.mono (by omega))
    (hc.mono (by omega))
    (hd.mono (by omega))

theorem SimExprN.call {bound : List Var} (fn : LeanDev.LLBC.FunName) {k : Nat} {args₁ args₂ : List Expr}
    (h : SimArgsN bound k args₁ args₂) :
    SimExprN bound k (.call fn args₁) (.call fn args₂) := by
  induction h with
  | zero args => exact .zero (.call fn args)
  | step hs ht hm _ ih => exact .step (.call fn hs) (TyPres.call fn ht) (MagicRetPres.call fn hm) ih

theorem SimExprN.magic {bound : List Var} (op : MagicName) (τ_ret : Ty) {k : Nat}
    {args₁ args₂ : List Expr} (h : SimArgsN bound k args₁ args₂) :
    SimExprN bound k (.magic op τ_ret args₁) (.magic op τ_ret args₂) := by
  induction h with
  | zero args => exact .zero (.magic op τ_ret args)
  | step hs ht hm _ ih =>
    exact .step (.magic op τ_ret hs) (TyPres.magic op τ_ret ht) (MagicRetPres.magic op τ_ret hm) ih

theorem SimArgsN.cons_eq {bound : List Var} {k : Nat} {e₁ e₂ : Expr} {es₁ es₂ : List Expr}
    (he : SimExprN bound k e₁ e₂) (hes : SimArgsN bound k es₁ es₂) :
    SimArgsN bound k (e₁ :: es₁) (e₂ :: es₂) := by
  induction k generalizing e₁ es₁ with
  | zero =>
    cases he; cases hes; exact .zero _
  | succ k ih =>
    cases he with
    | step hse hte hme he' =>
      cases hes with
      | step hses htes hmes hes' =>
        exact .step (.cons hse hses) (TyPresArgs.cons hte htes)
          (MagicRetPresArgs.cons hme hmes) (ih he' hes')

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
      exact ⟨1, .step (simExpr_of_simplifyHeadProj e)
        (fun _ _ _ ht => simplifyHeadProj_hasType ht)
        (simplifyHeadProj_magicRetValid e) (.zero _)⟩
    | some e_red =>
      have hlt : e_red.redexWeight < e.redexWeight := simplifyHeadRecStep?_redexWeight_lt h
      obtain ⟨k, hk⟩ := simExprN_simplify e_red
      exact ⟨k + 1, .step (simExpr_of_simplifyHeadRecStep? h)
        (fun _ _ _ ht => simplifyHeadRecStep?_hasType ht h)
        (simplifyHeadRecStep?_magicRetValid h) hk⟩
  termination_by (e.redexWeight, 0, 0)
  decreasing_by
    exact lex3_of_lt₁ hlt

  theorem simExprN_simplify {bound : List Var} (e : Expr) :
      ∃ k, SimExprN bound k e (simplify e) := by
    match e with
    | .val v =>
      have hle : (Expr.val v).redexWeight ≤ (Expr.val v).redexWeight := Nat.le_refl _
      simp only [simplify_val]
      exact simExprN_simplifyHead (.val v)
    | .var x => simp only [simplify_var]; exact ⟨0, .zero (.var x)⟩
    | .panic => simp only [simplify_panic]; exact ⟨0, .zero .panic⟩
    | .ub => simp only [simplify_ub]; exact ⟨0, .zero .ub⟩
    | .unop op e₁ =>
      have hle : (Expr.unop op (simplify e₁)).redexWeight ≤ (Expr.unop op e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.unop op (simplify e₁))
      simp only [simplify_unop]
      exact ⟨_, (hk₁.lift₁ (.unop op) (TyPres.unop op) (MagicRetPres.unop op)).trans hkh⟩
    | .binop op e₀ e₁ =>
      have hle : (Expr.binop op (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.binop op e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      obtain ⟨k₀, hk₀⟩ := simExprN_simplify (bound := bound) e₀
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.binop op (simplify e₀) (simplify e₁))
      simp only [simplify_binop]
      exact ⟨_, (SimExprN.lift₂ (.binop op) (TyPres.binop op) (MagicRetPres.binop op) hk₀ hk₁).trans hkh⟩
    | .pair e₀ e₁ =>
      have hle : (Expr.pair (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.pair e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      obtain ⟨k₀, hk₀⟩ := simExprN_simplify (bound := bound) e₀
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.pair (simplify e₀) (simplify e₁))
      simp only [simplify_pair]
      exact ⟨_, (SimExprN.lift₂ .pair TyPres.pair MagicRetPres.pair hk₀ hk₁).trans hkh⟩
    | .fst e₁ =>
      have hle : (Expr.fst (simplify e₁)).redexWeight ≤ (Expr.fst e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.fst (simplify e₁))
      simp only [simplify_fst]
      exact ⟨_, (hk₁.lift₁ .fst TyPres.fst MagicRetPres.fst).trans hkh⟩
    | .snd e₁ =>
      have hle : (Expr.snd (simplify e₁)).redexWeight ≤ (Expr.snd e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.snd (simplify e₁))
      simp only [simplify_snd]
      exact ⟨_, (hk₁.lift₁ .snd TyPres.snd MagicRetPres.snd).trans hkh⟩
    | .inl e₁ =>
      have hle : (Expr.inl (simplify e₁)).redexWeight ≤ (Expr.inl e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.inl (simplify e₁))
      simp only [simplify_inl]
      exact ⟨_, (hk₁.lift₁ .inl TyPres.inl MagicRetPres.inl).trans hkh⟩
    | .inr e₁ =>
      have hle : (Expr.inr (simplify e₁)).redexWeight ≤ (Expr.inr e₁).redexWeight :=
        simplify_redexWeight_le e₁
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.inr (simplify e₁))
      simp only [simplify_inr]
      exact ⟨_, (hk₁.lift₁ .inr TyPres.inr MagicRetPres.inr).trans hkh⟩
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
      exact ⟨_, (SimExprN.lift₃ (f := fun a b c => .matchSum a x₀ b x₁ c) .matchSum
        (TyPres.matchSum x₀ x₁) (MagicRetPres.matchSum x₀ x₁) hks hk₀ hk₁).trans hkh⟩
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
      exact ⟨_, (SimExprN.lift₃ .ite TyPres.ite MagicRetPres.ite hkc hkt hke).trans hkh⟩
    | .letIn x e₁ e₂ =>
      have hle : (Expr.letIn x (simplify e₁) (simplify e₂)).redexWeight ≤
          (Expr.letIn x e₁ e₂).redexWeight := by
        have := simplify_redexWeight_le e₁; have := simplify_redexWeight_le e₂
        simp only [Expr.redexWeight]; omega
      obtain ⟨k₁, hk₁⟩ := simExprN_simplify (bound := bound) e₁
      obtain ⟨k₂, hk₂⟩ := simExprN_simplify (bound := x :: bound) e₂
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.letIn x (simplify e₁) (simplify e₂))
      simp only [simplify_letIn]
      exact ⟨_, (SimExprN.lift₂ (.letIn x) (TyPres.letIn x) (MagicRetPres.letIn x) hk₁ hk₂).trans hkh⟩
    | .lam x b =>
      have hle : (Expr.lam x (simplify b)).redexWeight ≤ (Expr.lam x b).redexWeight :=
        simplify_redexWeight_le b
      obtain ⟨kb, hkb⟩ := simExprN_simplify (bound := x :: bound) b
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.lam x (simplify b))
      simp only [simplify_lam]
      exact ⟨_, (hkb.lift₁ (.lam x) (TyPres.lam x) (MagicRetPres.lam x)).trans hkh⟩
    | .app ef ea =>
      have hle : (Expr.app (simplify ef) (simplify ea)).redexWeight ≤
          (Expr.app ef ea).redexWeight := by
        have := simplify_redexWeight_le ef; have := simplify_redexWeight_le ea
        simp only [Expr.redexWeight]; omega
      obtain ⟨kf, hkf⟩ := simExprN_simplify (bound := bound) ef
      obtain ⟨ka, hka⟩ := simExprN_simplify (bound := bound) ea
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.app (simplify ef) (simplify ea))
      simp only [simplify_app]
      exact ⟨_, (SimExprN.lift₂ .app TyPres.app MagicRetPres.app hkf hka).trans hkh⟩
    | .call fn args =>
      have hle : (Expr.call fn (args.map simplify)).redexWeight ≤ (Expr.call fn args).redexWeight :=
        simplify_redexWeightList_le args
      obtain ⟨ka, hka⟩ := simArgsN_map_simplify (bound := bound) args
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.call fn (args.map simplify))
      simp only [simplify_call]
      exact ⟨_, (SimExprN.call fn hka).trans hkh⟩
    | .magic op retTy args =>
      have hle : (Expr.magic op retTy (args.map simplify)).redexWeight ≤ (Expr.magic op retTy args).redexWeight :=
        simplify_redexWeightList_le args
      obtain ⟨ka, hka⟩ := simArgsN_map_simplify (bound := bound) args
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.magic op retTy (args.map simplify))
      simp only [simplify_magic]
      exact ⟨_, (SimExprN.magic op retTy hka).trans hkh⟩
    | .loop ei x eb =>
      have hle : (Expr.loop (simplify ei) x (simplify eb)).redexWeight ≤
          (Expr.loop ei x eb).redexWeight := by
        have := simplify_redexWeight_le ei; have := simplify_redexWeight_le eb
        simp only [Expr.redexWeight]; omega
      obtain ⟨ki, hki⟩ := simExprN_simplify (bound := bound) ei
      obtain ⟨kb, hkb⟩ := simExprN_simplify (bound := x :: bound) eb
      obtain ⟨kh, hkh⟩ := simExprN_simplifyHead (bound := bound) (.loop (simplify ei) x (simplify eb))
      simp only [simplify_loop]
      exact ⟨_, (SimExprN.lift₂ (f := fun a b => .loop a x b) (.loop x) (TyPres.loop x)
        (MagicRetPres.loop x) hki hkb).trans hkh⟩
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
    | val _ | panic | ub => rfl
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
      all_goals rfl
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
      all_goals rfl
    | call _ args =>
      dsimp [subst, hasVar]
      exact Expr.hasVarList_substList_self x v args
    | magic _ _ args =>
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
      all_goals rfl
end

mutual
  theorem Expr.subst_of_hasVar_false (x : Var) (v : Val) (e : Expr) (h : e.hasVar x = false) :
      e.subst x v = e := by
    cases e with
    | val _ | panic | ub => rfl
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
    | magic op τ args =>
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
      | val _ | panic | ub => rfl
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
      | magic op τ args =>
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
    | val _ | panic | ub => rfl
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
    | magic op τ args =>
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
  | .lam z body => rfl
  | .pair e₀ e₁ =>
    simp only [Expr.isSimple, Bool.and_eq_true] at hs
    simp only [Expr.subst, Expr.isSimple, e₀.isSimple_subst hs.1, e₁.isSimple_subst hs.2, Bool.and_self]
  | .inl e =>
    simp only [Expr.isSimple] at hs
    simp only [Expr.subst, Expr.isSimple, e.isSimple_subst hs]
  | .inr e =>
    simp only [Expr.isSimple] at hs
    simp only [Expr.subst, Expr.isSimple, e.isSimple_subst hs]
  | .fst e | .snd e =>
    simp only [Expr.isSimple] at hs
    simp only [Expr.subst, Expr.isSimple, e.isSimple_subst hs]
  | .unop _ _ | .binop _ _ _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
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
    | .val _ | .var _ | .panic | .ub => rfl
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
    | .magic _ _ args =>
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
    | .val _ | .var _ | .panic | .ub => rfl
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
    | .magic _ _ args =>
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
    | .val _ | .panic | .ub => rfl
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
    | .magic op τ args =>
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
    | .val _ | .panic | .ub => rfl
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
    | .magic _ _ args =>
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
    | .val _ | .panic | .ub => rfl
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
    | .magic op τ args =>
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
    | .val _ | .var _ | .panic | .ub => rfl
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
    | .magic _ _ hcs =>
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
    | .ub => exact .ub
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
    | .magic op τ hcs => exact .magic op τ (hcs.subst x hv)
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
    | .ub => exact .ub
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
    | .magic op τ has => exact .magic op τ (has.mono_bound hsub)
    | .loop x hei heb =>
      exact .loop x (hei.mono_bound hsub) (heb.mono_bound (mono_bound_cons x hsub))
    | .valLam x hfree hb =>
      exact .valLam x (fun u hu => hfree u (hsub u hu)) hb
    | .valPair hs₀ hs₁ => exact .valPair (hs₀.mono_bound hsub) (hs₁.mono_bound hsub)
    | .valInl hs => exact .valInl (hs.mono_bound hsub)
    | .valInr hs => exact .valInr (hs.mono_bound hsub)
    | .valFst hs => exact .valFst (hs.mono_bound hsub)
    | .valSnd hs => exact .valSnd (hs.mono_bound hsub)
    | .redLetSimple x hc hs₂ hcan hb =>
      exact .redLetSimple x hc hs₂ hcan hb
    | .redAppSimple x hb hc hs₂ hcan =>
      exact .redAppSimple x hb hc hs₂ hcan
    | .redAppToLet x hb ha => exact .redAppToLet x hb (ha.mono_bound hsub)
    | .redAppId x ha => exact .redAppId x (ha.mono_bound hsub)
    | .redLetId x ha => exact .redLetId x (ha.mono_bound hsub)
    | .redFstPair hc₀ hc₁ hs₁ => exact .redFstPair hc₀ hc₁ hs₁
    | .redSndPair hc₀ hc₁ hs₀ => exact .redSndPair hc₀ hc₁ hs₀
    | .redFstValPair hv₀ hv₁ => exact .redFstValPair hv₀ hv₁
    | .redSndValPair hv₀ hv₁ => exact .redSndValPair hv₀ hv₁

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
    | .ub => exact .ub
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
    | .magic op τ has => exact .magic op τ (has.subst x hx hv)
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
    | .valInl hs => exact .valInl (hs.subst x hx hv)
    | .valInr hs => exact .valInr (hs.subst x hx hv)
    | .valFst hs => exact .valFst (hs.subst x hx hv)
    | .valSnd hs => exact .valSnd (hs.subst x hx hv)
    | .redLetSimple (s₂ := s₂) (b₂ := b₂) y ha hs₂ hcan hb =>
      dsimp [Expr.subst]
      have ha' := ha.subst x hv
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
      have ha' := ha.subst x hv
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
    | .redLetId y ha =>
      have ha' := ha.subst x hx hv
      cases h : (y == x)
      · simp only [Expr.subst, h, Bool.false_eq_true, ↓reduceIte]
        exact .redLetId y ha'
      · simp only [Expr.subst, h, ↓reduceIte]
        exact .redLetId y ha'
    | .redFstPair hc₀ hc₁ hs₁ =>
      exact .redFstPair (hc₀.subst x hv) (hc₁.subst x hv) (Expr.isSimple_subst hs₁)
    | .redSndPair hc₀ hc₁ hs₀ =>
      exact .redSndPair (hc₀.subst x hv) (hc₁.subst x hv) (Expr.isSimple_subst hs₀)
    | .redFstValPair hv₀ hv₁ =>
      exact .redFstValPair hv₀ hv₁
    | .redSndValPair hv₀ hv₁ =>
      exact .redSndValPair hv₀ hv₁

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

structure SimFunDecl (fd₁ fd₂ : FunDecl) : Prop where
  name_eq    : fd₁.name = fd₂.name
  params_eq  : fd₁.params = fd₂.params
  retTy_eq   : fd₁.retTy = fd₂.retTy
  body_sim   : SimExpr (fd₁.params.map Prod.fst) fd₁.body fd₂.body
  body_ty    : TyPres fd₁.body fd₂.body
  body_magic : MagicRetPres fd₁.body fd₂.body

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
  ⟨rfl, rfl, rfl, .refl fd.body, TyPres.refl fd.body, MagicRetPres.refl fd.body⟩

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
    | @step _ _ b_mid _ hsb htb hmb hb' =>
      cases hfds with
      | @step _ _ fds_mid _ hsfds hfds' =>
        have hstep_fd : SimFunDecl { fd with body := b₁ } { fd with body := b_mid } :=
          ⟨rfl, rfl, rfl, hsb, htb, hmb⟩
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
    | .ub => exact .ub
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
    | .magic op τ hcs =>
      simp only [Expr.canSubstSimpleExpr] at hcan
      exact .magic op τ (hcs.of_congrArgs_substList_substSimpleExprList hcan hfree hval)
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

/-! ## Typing Transfer Between Simulated Programs -/

theorem SimProg.findFun?_some {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
    {fn : LeanDev.LLBC.FunName} {fd₁ : FunDecl} (hfind : prog₁.findFun? fn = some fd₁) :
    ∃ fd₂, prog₂.findFun? fn = some fd₂ ∧ SimFunDecl fd₁ fd₂ := by
  have hp := hprog fn
  rw [hfind] at hp
  cases h : prog₂.findFun? fn with
  | none => rw [h] at hp; exact hp.elim
  | some fd₂ => rw [h] at hp; exact ⟨fd₂, rfl, hp⟩

mutual
  theorem HasType.of_simProg {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
      {Γ : TyEnv} {e : Expr} {τ : Ty} (he : HasType prog₁ Γ e τ) : HasType prog₂ Γ e τ := by
    match he with
    | .val hv => exact .val (ValHasType.of_simProg hprog hv)
    | .var hlook => exact .var hlook
    | .unop he hop => exact .unop (HasType.of_simProg hprog he) hop
    | .binop he₀ he₁ hop =>
      exact .binop (HasType.of_simProg hprog he₀) (HasType.of_simProg hprog he₁) hop
    | .pair he₀ he₁ => exact .pair (HasType.of_simProg hprog he₀) (HasType.of_simProg hprog he₁)
    | .fst he => exact .fst (HasType.of_simProg hprog he)
    | .snd he => exact .snd (HasType.of_simProg hprog he)
    | .inl he => exact .inl (HasType.of_simProg hprog he)
    | .inr he => exact .inr (HasType.of_simProg hprog he)
    | .matchSum he he₀ he₁ =>
      exact .matchSum (HasType.of_simProg hprog he)
        (HasType.of_simProg hprog he₀) (HasType.of_simProg hprog he₁)
    | .ite hc ht he =>
      exact .ite (HasType.of_simProg hprog hc) (HasType.of_simProg hprog ht)
        (HasType.of_simProg hprog he)
    | .letIn he₁ he₂ => exact .letIn (HasType.of_simProg hprog he₁) (HasType.of_simProg hprog he₂)
    | .lam hbody => exact .lam (HasType.of_simProg hprog hbody)
    | .app hef hea => exact .app (HasType.of_simProg hprog hef) (HasType.of_simProg hprog hea)
    | .call hfind hargs =>
      obtain ⟨fd₂, hfind₂, hfd⟩ := hprog.findFun?_some hfind
      have hargs₂ := ArgsHaveType.of_simProg hprog hargs
      rw [hfd.params_eq] at hargs₂
      rw [hfd.retTy_eq]
      exact .call hfind₂ hargs₂
    | .magic hargs => exact .magic (ArgsHaveType.of_simProg hprog hargs)
    | .loop hinit hbody =>
      exact .loop (HasType.of_simProg hprog hinit) (HasType.of_simProg hprog hbody)
    | .panic => exact .panic
    | .ub => exact .ub

  theorem ValHasType.of_simProg {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
      {v : Val} {τ : Ty} (hv : ValHasType prog₁ v τ) : ValHasType prog₂ v τ := by
    match hv with
    | .litBool b => exact .litBool b
    | .litInt n => exact .litInt n
    | .litUnit => exact .litUnit
    | .pair hv₀ hv₁ => exact .pair (ValHasType.of_simProg hprog hv₀) (ValHasType.of_simProg hprog hv₁)
    | .inl hv => exact .inl (ValHasType.of_simProg hprog hv)
    | .inr hv => exact .inr (ValHasType.of_simProg hprog hv)
    | .lam hbody => exact .lam (HasType.of_simProg hprog hbody)
    | .rawPtr bi off => exact .rawPtr bi off

  theorem ArgsHaveType.of_simProg {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
      {Γ : TyEnv} {es : List Expr} {τs : List Ty} (hes : ArgsHaveType prog₁ Γ es τs) :
      ArgsHaveType prog₂ Γ es τs := by
    match hes with
    | .nil => exact .nil
    | .cons he hes => exact .cons (HasType.of_simProg hprog he) (ArgsHaveType.of_simProg hprog hes)
end

theorem SimProg.findFun?_some_symm {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
    {fn : LeanDev.LLBC.FunName} {fd₂ : FunDecl} (hfind : prog₂.findFun? fn = some fd₂) :
    ∃ fd₁, prog₁.findFun? fn = some fd₁ ∧ SimFunDecl fd₁ fd₂ := by
  have hp := hprog fn
  rw [hfind] at hp
  cases h : prog₁.findFun? fn with
  | none => rw [h] at hp; exact hp.elim
  | some fd₁ => rw [h] at hp; exact ⟨fd₁, rfl, hp⟩

mutual
  theorem HasType.of_simProg_symm {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
      {Γ : TyEnv} {e : Expr} {τ : Ty} (he : HasType prog₂ Γ e τ) : HasType prog₁ Γ e τ := by
    match he with
    | .val hv => exact .val (ValHasType.of_simProg_symm hprog hv)
    | .var hlook => exact .var hlook
    | .unop he hop => exact .unop (HasType.of_simProg_symm hprog he) hop
    | .binop he₀ he₁ hop =>
      exact .binop (HasType.of_simProg_symm hprog he₀) (HasType.of_simProg_symm hprog he₁) hop
    | .pair he₀ he₁ =>
      exact .pair (HasType.of_simProg_symm hprog he₀) (HasType.of_simProg_symm hprog he₁)
    | .fst he => exact .fst (HasType.of_simProg_symm hprog he)
    | .snd he => exact .snd (HasType.of_simProg_symm hprog he)
    | .inl he => exact .inl (HasType.of_simProg_symm hprog he)
    | .inr he => exact .inr (HasType.of_simProg_symm hprog he)
    | .matchSum he he₀ he₁ =>
      exact .matchSum (HasType.of_simProg_symm hprog he)
        (HasType.of_simProg_symm hprog he₀) (HasType.of_simProg_symm hprog he₁)
    | .ite hc ht he =>
      exact .ite (HasType.of_simProg_symm hprog hc) (HasType.of_simProg_symm hprog ht)
        (HasType.of_simProg_symm hprog he)
    | .letIn he₁ he₂ =>
      exact .letIn (HasType.of_simProg_symm hprog he₁) (HasType.of_simProg_symm hprog he₂)
    | .lam hbody => exact .lam (HasType.of_simProg_symm hprog hbody)
    | .app hef hea =>
      exact .app (HasType.of_simProg_symm hprog hef) (HasType.of_simProg_symm hprog hea)
    | .call hfind hargs =>
      obtain ⟨fd₁, hfind₁, hfd⟩ := hprog.findFun?_some_symm hfind
      have hargs₁ := ArgsHaveType.of_simProg_symm hprog hargs
      rw [← hfd.params_eq] at hargs₁
      rw [← hfd.retTy_eq]
      exact .call hfind₁ hargs₁
    | .magic hargs => exact .magic (ArgsHaveType.of_simProg_symm hprog hargs)
    | .loop hinit hbody =>
      exact .loop (HasType.of_simProg_symm hprog hinit) (HasType.of_simProg_symm hprog hbody)
    | .panic => exact .panic
    | .ub => exact .ub

  theorem ValHasType.of_simProg_symm {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
      {v : Val} {τ : Ty} (hv : ValHasType prog₂ v τ) : ValHasType prog₁ v τ := by
    match hv with
    | .litBool b => exact .litBool b
    | .litInt n => exact .litInt n
    | .litUnit => exact .litUnit
    | .pair hv₀ hv₁ =>
      exact .pair (ValHasType.of_simProg_symm hprog hv₀) (ValHasType.of_simProg_symm hprog hv₁)
    | .inl hv => exact .inl (ValHasType.of_simProg_symm hprog hv)
    | .inr hv => exact .inr (ValHasType.of_simProg_symm hprog hv)
    | .lam hbody => exact .lam (HasType.of_simProg_symm hprog hbody)
    | .rawPtr bi off => exact .rawPtr bi off

  theorem ArgsHaveType.of_simProg_symm {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
      {Γ : TyEnv} {es : List Expr} {τs : List Ty} (hes : ArgsHaveType prog₂ Γ es τs) :
      ArgsHaveType prog₁ Γ es τs := by
    match hes with
    | .nil => exact .nil
    | .cons he hes =>
      exact .cons (HasType.of_simProg_symm hprog he) (ArgsHaveType.of_simProg_symm hprog hes)
end

theorem forall₂_simFunDecl_mem_right {p₁ p₂ : Prog} (h : List.Forall₂ SimFunDecl p₁ p₂)
    {fd₂ : FunDecl} (hmem : fd₂ ∈ p₂) : ∃ fd₁ ∈ p₁, SimFunDecl fd₁ fd₂ := by
  induction h with
  | nil => nomatch hmem
  | @cons fd₁ fd₂' _ _ hfd _ ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨fd₁, List.mem_cons_self, hfd⟩
    · obtain ⟨fd₁', hmem₁, hfd'⟩ := ih htl
      exact ⟨fd₁', List.mem_cons_of_mem _ hmem₁, hfd'⟩

/-- Function-by-function simplification preserves program well-typedness. -/
theorem progWellTyped_of_forall₂ {p₁ p₂ : Prog} (h : List.Forall₂ SimFunDecl p₁ p₂)
    (hwt : ProgWellTyped p₁) : ProgWellTyped p₂ := by
  intro fd₂ hmem
  obtain ⟨fd₁, hmem₁, hfd⟩ := forall₂_simFunDecl_mem_right h hmem
  have h₁ : HasType p₁ fd₁.params fd₁.body fd₁.retTy := hwt fd₁ hmem₁
  have h₂ := (hfd.body_ty _ _ _ h₁).of_simProg (simProg_of_forall₂ h)
  dsimp only [FunWellTyped]
  rw [← hfd.params_eq, ← hfd.retTy_eq]
  exact h₂

/-! ## Weakest-Precondition Correctness of the Simplifier

The simplifier is proved correct with respect to the syntactic weakest precondition
`LeanDev.HLLC.Iris.wp` in `IProp GF` (for any `[InvGS_gen hlc GF]` and mask `E : CoPset`), in both
directions, for well-typed programs and expressions. Typing is only used structurally: closed
well-typed simple expressions evaluate (purely) to typed values, and values flowing through `wp`
are typed, so substitutions stay well-typed. -/

section WpSimulation

open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode

/-! ### Pure Evaluation of Simple Expressions -/

/-- Pure evaluator for the simple fragment (`Expr.isSimple`). -/
def evalSimple : Expr → Option Val
  | .val v => some v
  | .lam x b => some (.lam x b)
  | .pair e₀ e₁ =>
    match evalSimple e₀, evalSimple e₁ with
    | some v₀, some v₁ => some (.pair v₀ v₁)
    | _, _ => none
  | .inl e => (evalSimple e).map .inl
  | .inr e => (evalSimple e).map .inr
  | .fst e =>
    match evalSimple e with
    | some (.pair v₀ _) => some v₀
    | _ => none
  | .snd e =>
    match evalSimple e with
    | some (.pair _ v₁) => some v₁
    | _ => none
  | _ => none


theorem wpStep_of_evalSimple {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) {E : CoPset} {prog : Prog} {k : Cont GF}
    (e : Expr) {v : Val} (h : evalSimple e = some v) (Φ : Post GF) :
    wpStep MSpecs E prog k e Φ = iprop(|={E}=> Φ (.val v)) := by
  match e with
  | .val w =>
    simp only [evalSimple, Option.some.injEq] at h; subst h; simp
  | .lam x b =>
    simp only [evalSimple, Option.some.injEq] at h; subst h; simp
  | .pair e₀ e₁ =>
    simp only [evalSimple] at h
    split at h
    · rename_i v₀ v₁ h₀ h₁
      simp only [Option.some.injEq] at h; subst h
      rw [wpStep_pair, wpStep_of_evalSimple MSpecs e₀ h₀, bindVal_val,
        wpStep_of_evalSimple MSpecs e₁ h₁, bindVal_val, fupd_idem_eq, fupd_idem_eq]
    · contradiction
  | .inl e =>
    simp only [evalSimple, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    rw [wpStep_inl, wpStep_of_evalSimple MSpecs e hw, bindVal_val, fupd_idem_eq]
  | .inr e =>
    simp only [evalSimple, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    rw [wpStep_inr, wpStep_of_evalSimple MSpecs e hw, bindVal_val, fupd_idem_eq]
  | .fst e =>
    simp only [evalSimple] at h
    split at h
    · rename_i v₀ v₁ he
      simp only [Option.some.injEq] at h; subst h
      rw [wpStep_fst, wpStep_of_evalSimple MSpecs e he, bindVal_val, fupd_idem_eq]
    · contradiction
  | .snd e =>
    simp only [evalSimple] at h
    split at h
    · rename_i v₀ v₁ he
      simp only [Option.some.injEq] at h; subst h
      rw [wpStep_snd, wpStep_of_evalSimple MSpecs e he, bindVal_val, fupd_idem_eq]
    · contradiction
  | .var _ | .unop _ _ | .binop _ _ _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    simp [evalSimple] at h

theorem wpWith_of_evalSimple {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) {E : CoPset} {prog : Prog} {e : Expr} {v : Val}
    (h : evalSimple e = some v) (Φ : Post GF) :
    wpWith MSpecs E prog e Φ = iprop(|={E}=> Φ (.val v)) := by
  rw [wpWith_eq_wpStep, wpStep_of_evalSimple MSpecs e h]

theorem wp_of_evalSimple {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} {e : Expr} {v : Val}
    (h : evalSimple e = some v) (Φ : Post GF) :
    wp E prog e Φ = iprop(|={E}=> Φ (.val v)) :=
  wpWith_of_evalSimple MagicSpecs.empty h Φ

/-- The right-hand side of a value-simulation is a simple expression evaluating to a related
    value. -/
theorem evalSimple_of_simExpr_val {bound : List Var} {v₁ : Val} {e₂ : Expr}
    (hsim : SimExpr bound (.val v₁) e₂) : ∃ v₂, evalSimple e₂ = some v₂ ∧ SimVal v₁ v₂ := by
  cases hsim with
  | val hv => exact ⟨_, rfl, hv⟩
  | valLam x _ hb => exact ⟨_, rfl, .lam x hb⟩
  | valPair hs₀ hs₁ =>
    obtain ⟨v₂₀, h₀, hv₀⟩ := evalSimple_of_simExpr_val hs₀
    obtain ⟨v₂₁, h₁, hv₁⟩ := evalSimple_of_simExpr_val hs₁
    exact ⟨.pair v₂₀ v₂₁, by simp [evalSimple, h₀, h₁], .pair hv₀ hv₁⟩
  | valInl hs =>
    obtain ⟨v₂, h, hv⟩ := evalSimple_of_simExpr_val hs
    exact ⟨.inl v₂, by simp [evalSimple, h], .inl hv⟩
  | valInr hs =>
    obtain ⟨v₂, h, hv⟩ := evalSimple_of_simExpr_val hs
    exact ⟨.inr v₂, by simp [evalSimple, h], .inr hv⟩
  | valFst hs =>
    obtain ⟨v₂, h, hv⟩ := evalSimple_of_simExpr_val hs
    cases hv with
    | pair hv₀ _ => exact ⟨_, by simp [evalSimple, h], hv₀⟩
  | valSnd hs =>
    obtain ⟨v₂, h, hv⟩ := evalSimple_of_simExpr_val hs
    cases hv with
    | pair _ hv₁ => exact ⟨_, by simp [evalSimple, h], hv₁⟩
termination_by e₂.numNodes
decreasing_by
  all_goals (subst_vars; dsimp [Expr.numNodes]; omega)

/-- A closed well-typed expression congruent to a simple expression `s₂` evaluates purely to a
    typed value `v₁`, and `v₁` is simulated by `s₂` under any binders not free in `s₂`. -/
theorem evalSimple_of_congr_simple {prog : Prog} {s₁ s₂ : Expr} {τ : Ty}
    (hc : CongrExpr s₁ s₂) (hs : s₂.isSimple = true) (hwt : HasType prog [] s₁ τ) :
    ∃ v₁, evalSimple s₁ = some v₁ ∧ ValHasType prog v₁ τ ∧
      ∀ {bound : List Var}, (∀ u ∈ bound, s₂.hasVar u = false) →
        SimExpr bound (.val v₁) s₂ := by
  match s₂ with
  | .val w =>
    cases hc with
    | val hv => cases hwt with | val hv₁ => exact ⟨_, rfl, hv₁, fun _ => .val hv⟩
  | .var _ =>
    cases hc with
    | var _ => cases hwt with | var h => simp at h
  | .lam x b₂ =>
    cases hc with
    | lam _ hb =>
      cases hwt with
      | lam hbody => exact ⟨_, rfl, .lam hbody, fun hfree => .valLam x hfree hb.toSimExpr⟩
  | .pair e₂₀ e₂₁ =>
    simp only [Expr.isSimple, Bool.and_eq_true] at hs
    cases hc with
    | pair hc₀ hc₁ =>
      cases hwt with
      | pair h₀ h₁ =>
        obtain ⟨v₀, he₀, ht₀, hs₀⟩ := evalSimple_of_congr_simple hc₀ hs.1 h₀
        obtain ⟨v₁, he₁, ht₁, hs₁⟩ := evalSimple_of_congr_simple hc₁ hs.2 h₁
        refine ⟨.pair v₀ v₁, by simp [evalSimple, he₀, he₁], .pair ht₀ ht₁, fun hfree => ?_⟩
        exact .valPair (hs₀ fun u hu => (Bool.or_eq_false_iff.mp (hfree u hu)).1)
          (hs₁ fun u hu => (Bool.or_eq_false_iff.mp (hfree u hu)).2)
  | .inl e₂ =>
    simp only [Expr.isSimple] at hs
    cases hc with
    | inl hc =>
      cases hwt with
      | inl h =>
        obtain ⟨v, he, ht, hsv⟩ := evalSimple_of_congr_simple hc hs h
        exact ⟨.inl v, by simp [evalSimple, he], .inl ht, fun hfree => .valInl (hsv hfree)⟩
  | .inr e₂ =>
    simp only [Expr.isSimple] at hs
    cases hc with
    | inr hc =>
      cases hwt with
      | inr h =>
        obtain ⟨v, he, ht, hsv⟩ := evalSimple_of_congr_simple hc hs h
        exact ⟨.inr v, by simp [evalSimple, he], .inr ht, fun hfree => .valInr (hsv hfree)⟩
  | .fst e₂ =>
    simp only [Expr.isSimple] at hs
    cases hc with
    | fst hc =>
      cases hwt with
      | fst h =>
        obtain ⟨v, he, ht, hsv⟩ := evalSimple_of_congr_simple hc hs h
        obtain ⟨v₀, v₁, rfl, ht₀, _⟩ := ValHasType.canonical_pair ht
        exact ⟨v₀, by simp [evalSimple, he], ht₀, fun hfree => .valFst (hsv hfree)⟩
  | .snd e₂ =>
    simp only [Expr.isSimple] at hs
    cases hc with
    | snd hc =>
      cases hwt with
      | snd h =>
        obtain ⟨v, he, ht, hsv⟩ := evalSimple_of_congr_simple hc hs h
        obtain ⟨v₀, v₁, rfl, _, ht₁⟩ := ValHasType.canonical_pair ht
        exact ⟨v₁, by simp [evalSimple, he], ht₁, fun hfree => .valSnd (hsv hfree)⟩
  | .unop _ _ | .binop _ _ _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    simp [Expr.isSimple] at hs
termination_by s₂.numNodes
decreasing_by
  all_goals (simp [Expr.numNodes] <;> omega)

/-! ### Simulation of Runtime Results -/

inductive SimRtVal : RtVal → RtVal → Prop where
  | val {v₁ v₂ : Val} : SimVal v₁ v₂ → SimRtVal (.val v₁) (.val v₂)
  | panic : SimRtVal .panic .panic

/-- Typing of runtime results (a panic inhabits every type). -/
def RtValHasType (prog : Prog) : RtVal → Ty → Prop
  | .val v, τ => ValHasType prog v τ
  | .panic, _ => True

/-- Result relation of the one-step simulation: related results whose left side is typed. -/
def SimRtValTy (prog : Prog) (τ : Ty) (r₁ r₂ : RtVal) : Prop :=
  SimRtVal r₁ r₂ ∧ RtValHasType prog r₁ τ

theorem SimRtValTy.val' {prog : Prog} {τ : Ty} {v₁ v₂ : Val}
    (hv : SimVal v₁ v₂) (ht : ValHasType prog v₁ τ) : SimRtValTy prog τ (.val v₁) (.val v₂) :=
  ⟨.val hv, ht⟩

theorem SimRtValTy.panic' {prog : Prog} {τ : Ty} : SimRtValTy prog τ .panic .panic :=
  ⟨.panic, trivial⟩

inductive SimValStar : Val → Val → Prop where
  | refl (v : Val) : SimValStar v v
  | step {v₁ v₂ v₃ : Val} : SimVal v₁ v₂ → SimValStar v₂ v₃ → SimValStar v₁ v₃

inductive SimRtValStar : RtVal → RtVal → Prop where
  | val {v₁ v₂ : Val} : SimValStar v₁ v₂ → SimRtValStar (.val v₁) (.val v₂)
  | panic : SimRtValStar .panic .panic

theorem SimRtValStar.refl : ∀ r : RtVal, SimRtValStar r r
  | .val v => .val (.refl v)
  | .panic => .panic

theorem SimRtValStar.step {r₁ r₂ r₃ : RtVal} (h₁ : SimRtVal r₁ r₂) (h₂ : SimRtValStar r₂ r₃) :
    SimRtValStar r₁ r₃ := by
  cases h₁ with
  | val hv => cases h₂ with | val hvs => exact .val (.step hv hvs)
  | panic => cases h₂; exact .panic

/-- Combined panic / value postcondition of an argument list. -/
abbrev argsPost {PROP : Type u} (Ψ : RtVal → PROP) (K : List Val → PROP) : Option (List Val) → PROP
  | none => Ψ .panic
  | some vs => K vs

/-- Relation on argument-list outcomes: both panic, or related typed value lists. -/
def SimArgsOut (prog : Prog) (τs : List Ty) : Option (List Val) → Option (List Val) → Prop
  | none, none => True
  | some vs₁, some vs₂ => List.Forall₂ SimVal vs₁ vs₂ ∧ List.Forall₂ (ValHasType prog) vs₁ τs
  | _, _ => False

@[simp] theorem bindVal_bindVal_eta {PROP : Type u} (Φ : RtVal → PROP) (f : Val → PROP) :
    bindVal (bindVal Φ f) (fun v => Φ (.val v)) = Φ := by
  funext r; cases r <;> rfl

theorem wpWith_bindVal_fupd_eta {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) {E : CoPset} {prog : Prog} (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog e (bindVal Φ fun v => iprop(|={E}=> Φ (.val v))) =
      wpWith MSpecs E prog e Φ :=
  wpWith_congr_fupd fun r => by cases r <;> simp [fupd_idem_eq]

theorem wp_bindVal_fupd_eta {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} (e : Expr) (Φ : Post GF) :
    wp E prog e (bindVal Φ fun v => iprop(|={E}=> Φ (.val v))) = wp E prog e Φ :=
  wpWith_bindVal_fupd_eta MagicSpecs.empty e Φ

theorem wpWith_bindVal_bindVal_fupd_eta {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) {E : CoPset} {prog : Prog} (e : Expr) (Φ : Post GF)
    (f : Val → IProp GF) :
    wpWith MSpecs E prog e (bindVal (bindVal Φ f) fun v => iprop(|={E}=> Φ (.val v))) =
      wpWith MSpecs E prog e Φ :=
  wpWith_congr_fupd fun r => by cases r <;> simp [fupd_idem_eq]

theorem wp_bindVal_bindVal_fupd_eta {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} (e : Expr) (Φ : Post GF) (f : Val → IProp GF) :
    wp E prog e (bindVal (bindVal Φ f) fun v => iprop(|={E}=> Φ (.val v))) = wp E prog e Φ :=
  wpWith_bindVal_bindVal_fupd_eta MagicSpecs.empty e Φ f

/-! ### First-Order Value Helpers -/

/-- Closure-free types (`Ty.fn` never appears). -/
@[simp] def Ty.isFirstOrder : Ty → Bool
  | .bool | .int | .unit | .ptr => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isFirstOrder && τ₁.isFirstOrder
  | .fn _ _ => false

/-- Closure-free runtime values (`Val.lam` never appears). -/
@[simp] def Val.isFirstOrder : Val → Bool
  | .lit _ | .rawPtr _ _ => true
  | .pair v₀ v₁ => v₀.isFirstOrder && v₁.isFirstOrder
  | .inl v | .inr v => v.isFirstOrder
  | .lam _ _ => false

@[simp] def _root_.LeanDev.HLLC.Iris.RtVal.isFirstOrder : RtVal → Bool
  | .val v => v.isFirstOrder
  | .panic => true

theorem ValHasType.isFirstOrder {prog : Prog} {v : Val} {τ : Ty}
    (hv : ValHasType prog v τ) (hfo : τ.isFirstOrder = true) : v.isFirstOrder = true := by
  match hv with
  | .litBool _ | .litInt _ | .litUnit | .rawPtr _ _ => rfl
  | .pair h₀ h₁ =>
    simp only [Ty.isFirstOrder, Bool.and_eq_true] at hfo
    have hres₀ := ValHasType.isFirstOrder h₀ hfo.1
    have hres₁ := ValHasType.isFirstOrder h₁ hfo.2
    simp only [Val.isFirstOrder, hres₀, hres₁, Bool.and_self]
  | .inl h' =>
    simp only [Ty.isFirstOrder, Bool.and_eq_true] at hfo
    have hres := ValHasType.isFirstOrder h' hfo.1
    exact hres
  | .inr h' =>
    simp only [Ty.isFirstOrder, Bool.and_eq_true] at hfo
    have hres := ValHasType.isFirstOrder h' hfo.2
    exact hres
  | .lam _ => simp [Ty.isFirstOrder] at hfo
termination_by sizeOf v

theorem Val.magicRetValid_of_isFirstOrder (P : MagicName → Ty → Prop) {v : Val}
    (hfo : v.isFirstOrder = true) : Val.MagicRetValid P v := by
  match v with
  | .lit _ | .rawPtr _ _ => trivial
  | .pair v₀ v₁ =>
    simp only [Val.isFirstOrder, Bool.and_eq_true] at hfo
    exact And.intro (Val.magicRetValid_of_isFirstOrder P hfo.1)
      (Val.magicRetValid_of_isFirstOrder P hfo.2)
  | .inl v' =>
    have hres := Val.magicRetValid_of_isFirstOrder P (v := v') hfo
    exact hres
  | .inr v' =>
    have hres := Val.magicRetValid_of_isFirstOrder P (v := v') hfo
    exact hres
  | .lam _ _ => simp [Val.isFirstOrder] at hfo
termination_by sizeOf v

theorem _root_.LeanDev.HLLC.Iris.RtVal.magicRetValid_of_isFirstOrder (P : MagicName → Ty → Prop)
    {r : RtVal} (hfo : r.isFirstOrder = true) : RtVal.MagicRetValid P r := by
  cases r with
  | panic => trivial
  | val v => exact Val.magicRetValid_of_isFirstOrder P hfo

theorem SimVal.eq_of_isFirstOrder_left {v₁ v₂ : Val}
    (hv : SimVal v₁ v₂) (hfo : v₁.isFirstOrder = true) : v₁ = v₂ := by
  match hv with
  | .lit _ | .rawPtr _ _ => rfl
  | .pair h₀ h₁ =>
    simp only [Val.isFirstOrder, Bool.and_eq_true] at hfo
    rw [SimVal.eq_of_isFirstOrder_left h₀ hfo.1, SimVal.eq_of_isFirstOrder_left h₁ hfo.2]
  | .inl h' => rw [SimVal.eq_of_isFirstOrder_left h' hfo]
  | .inr h' => rw [SimVal.eq_of_isFirstOrder_left h' hfo]
  | .lam _ _ => simp [Val.isFirstOrder] at hfo
termination_by sizeOf v₁

theorem SimVal.eq_of_isFirstOrder_right {v₁ v₂ : Val}
    (hv : SimVal v₁ v₂) (hfo : v₂.isFirstOrder = true) : v₁ = v₂ := by
  match hv with
  | .lit _ | .rawPtr _ _ => rfl
  | .pair h₀ h₁ =>
    simp only [Val.isFirstOrder, Bool.and_eq_true] at hfo
    rw [SimVal.eq_of_isFirstOrder_right h₀ hfo.1, SimVal.eq_of_isFirstOrder_right h₁ hfo.2]
  | .inl h' => rw [SimVal.eq_of_isFirstOrder_right h' hfo]
  | .inr h' => rw [SimVal.eq_of_isFirstOrder_right h' hfo]
  | .lam _ _ => simp [Val.isFirstOrder] at hfo
termination_by sizeOf v₂

theorem SimRtVal.refl : ∀ r : RtVal, SimRtVal r r
  | .val v => .val (.refl v)
  | .panic => .panic

/-- Backward result transfer: results of the right-hand side transfer to related, typed results
    of the left-hand side. -/
abbrev PostB {GF : BundledGFunctors} (prog₁ : Prog) (τ : Ty) (Ψ₂ Ψ₁ : Post GF) : IProp GF :=
  iprop(∀ (r₁ r₂ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂), Ψ₂ r₂ -∗ Ψ₁ r₁)

/-- Forward result transfer: typed results of the left-hand side transfer to related results
    of the right-hand side. -/
abbrev PostF {GF : BundledGFunctors} (prog₁ : Prog) (τ : Ty) (Ψ₁ Ψ₂ : Post GF) : IProp GF :=
  iprop(∀ (r₁ r₂ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂), Ψ₁ r₁ -∗ Ψ₂ r₂)

/-- Compatibility of a `MagicSpecs` table with program simplification: running `MSpecs` on
    simplified arguments transfers backward and forward across `SimArgsOut` and `PostB` / `PostF`
    for operations satisfying `validRet`. -/
structure _root_.LeanDev.HLLC.Iris.MagicSpecs.SimCompatible {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (prog₁ : Prog) (MSpecs : MagicSpecs GF) where
  validRet : MagicName → Ty → Prop := fun _ _ => True
  bwd : ∀ (op : MagicName) (E : CoPset) (τs : List Ty) (τ_ret : Ty),
    validRet op τ_ret →
    ∀ {vs₁ vs₂ : List Val}, SimArgsOut prog₁ τs (some vs₁) (some vs₂) →
    ∀ (Φ₁ Φ₂ : Post GF),
      ⊢ (∀ (r₁ r₂ : RtVal) (_ : SimRtValTy prog₁ τ_ret r₁ r₂ ∧ RtVal.MagicRetValid validRet r₁),
          Φ₂ r₂ -∗ Φ₁ r₁) -∗
        MSpecs.run op τ_ret E vs₂ Φ₂ ={E}=∗ MSpecs.run op τ_ret E vs₁ Φ₁
  fwd : ∀ (op : MagicName) (E : CoPset) (τs : List Ty) (τ_ret : Ty),
    validRet op τ_ret →
    ∀ {vs₁ vs₂ : List Val}, SimArgsOut prog₁ τs (some vs₁) (some vs₂) →
    ∀ (Φ₁ Φ₂ : Post GF),
      ⊢ (∀ (r₁ r₂ : RtVal) (_ : SimRtValTy prog₁ τ_ret r₁ r₂ ∧ RtVal.MagicRetValid validRet r₁),
          Φ₁ r₁ -∗ Φ₂ r₂) -∗
        MSpecs.run op τ_ret E vs₁ Φ₁ ={E}=∗ MSpecs.run op τ_ret E vs₂ Φ₂

def _root_.LeanDev.HLLC.Iris.MagicSpecs.SimCompatible.empty {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (prog₁ : Prog) :
    MagicSpecs.SimCompatible prog₁ (MagicSpecs.empty (GF := GF)) where
  validRet := fun _ _ => True
  bwd := fun _ E _ _ _ _ _ _ _ _ => by
    dsimp [MagicSpecs.empty]
    iintro _ H
    imod H
    iexfalso
    iexact H
  fwd := fun _ E _ _ _ _ _ _ _ _ => by
    dsimp [MagicSpecs.empty]
    iintro _ H
    imod H
    iexfalso
    iexact H

private theorem simArgsOut_of_simProg_symm {prog₁ prog₂ : Prog} (hprog : SimProg prog₁ prog₂)
    {τs : List Ty} {vs₁ vs₂ : List Val} (hargs : SimArgsOut prog₂ τs (some vs₁) (some vs₂)) :
    SimArgsOut prog₁ τs (some vs₁) (some vs₂) := by
  refine ⟨hargs.1, ?_⟩
  have hts := hargs.2
  clear hargs
  induction hts with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.of_simProg_symm hprog) ih

def _root_.LeanDev.HLLC.Iris.MagicSpecs.SimCompatible.of_simProg {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {prog₁ prog₂ : Prog} {MSpecs : MagicSpecs GF}
    (hprog : SimProg prog₁ prog₂) (hc : MSpecs.SimCompatible prog₁) :
    MSpecs.SimCompatible prog₂ where
  validRet := hc.validRet
  bwd := fun op E τs τ_ret hret vs₁ vs₂ hargs Φ₁ Φ₂ => by
    have hargs₁ := simArgsOut_of_simProg_symm hprog hargs
    iintro W H
    iapply (hc.bwd op E τs τ_ret hret hargs₁ Φ₁ Φ₂) $$ [W] H
    iintro %r₁ %r₂ %hR H₂
    have hR₂ : SimRtValTy prog₂ τ_ret r₁ r₂ := ⟨hR.1.1, by
      cases r₁ with
      | panic => trivial
      | val v => exact hR.1.2.of_simProg hprog⟩
    iapply W $$ %r₁ %r₂ %⟨hR₂, hR.2⟩ H₂
  fwd := fun op E τs τ_ret hret vs₁ vs₂ hargs Φ₁ Φ₂ => by
    have hargs₁ := simArgsOut_of_simProg_symm hprog hargs
    iintro W H
    iapply (hc.fwd op E τs τ_ret hret hargs₁ Φ₁ Φ₂) $$ [W] H
    iintro %r₁ %r₂ %hR H₁
    have hR₂ : SimRtValTy prog₂ τ_ret r₁ r₂ := ⟨hR.1.1, by
      cases r₁ with
      | panic => trivial
      | val v => exact hR.1.2.of_simProg hprog⟩
    iapply W $$ %r₁ %r₂ %⟨hR₂, hR.2⟩ H₁

/-- A Hoare-pair table `MagicSpecs.ofHoareTable tbl` is `SimCompatible` whenever each spec's `Pre`
    and `Post` respect `SimArgsOut` and `SimRtValTy`. -/
def _root_.LeanDev.HLLC.Iris.MagicSpecs.ofHoareTable_simCompatible {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] (prog₁ : Prog)
    (tbl : MagicName → Option (HoareMagicSpec GF))
    (validRet : MagicName → Ty → Prop)
    (hpre : ∀ op s, tbl op = some s → ∀ τs τ_ret {vs₁ vs₂ : List Val},
      validRet op τ_ret → SimArgsOut prog₁ τs (some vs₁) (some vs₂) →
      (∀ i, ⊢ s.Pre i τ_ret vs₂ -∗ s.Pre i τ_ret vs₁) ∧
      (∀ i, ⊢ s.Pre i τ_ret vs₁ -∗ s.Pre i τ_ret vs₂))
    (hpost_bwd : ∀ op s, tbl op = some s → ∀ τs τ_ret {vs₁ vs₂ : List Val} (i : s.Idx) (r₁ : RtVal),
      validRet op τ_ret → SimArgsOut prog₁ τs (some vs₁) (some vs₂) →
      ⊢ s.Post i τ_ret vs₁ r₁ -∗
        ∃ r₂ : RtVal, ⌜SimRtValTy prog₁ τ_ret r₁ r₂ ∧ RtVal.MagicRetValid validRet r₁⌝ ∗
          s.Post i τ_ret vs₂ r₂)
    (hpost_fwd : ∀ op s, tbl op = some s → ∀ τs τ_ret {vs₁ vs₂ : List Val} (i : s.Idx) (r₂ : RtVal),
      validRet op τ_ret → SimArgsOut prog₁ τs (some vs₁) (some vs₂) →
      ⊢ s.Post i τ_ret vs₂ r₂ -∗
        ∃ r₁ : RtVal, ⌜SimRtValTy prog₁ τ_ret r₁ r₂ ∧ RtVal.MagicRetValid validRet r₁⌝ ∗
          s.Post i τ_ret vs₁ r₁) :
    MagicSpecs.SimCompatible prog₁ (MagicSpecs.ofHoareTable tbl) where
  validRet := validRet
  bwd := fun op E τs τ_ret hret vs₁ vs₂ hargs Φ₁ Φ₂ => by
    dsimp [MagicSpecs.ofHoareTable]
    cases htbl : tbl op with
    | none =>
      iintro _ H
      iapply fupd_intro
      iexact H
    | some s =>
      iintro W H
      imod H
      icases H with ⟨%i, Hpre, Hpost⟩
      imodintro
      imodintro
      iexists i
      isplitl [Hpre]
      · iapply ((hpre op s htbl τs τ_ret hret hargs).1 i) $$ Hpre
      · iintro %r₁ Hp₁
        ihave H₂ : iprop(∃ r₂ : RtVal,
            ⌜SimRtValTy prog₁ τ_ret r₁ r₂ ∧ RtVal.MagicRetValid validRet r₁⌝ ∗
            s.Post i τ_ret vs₂ r₂) $$ [Hp₁]
        · iapply (hpost_bwd op s htbl τs τ_ret i r₁ hret hargs) $$ Hp₁
        icases H₂ with ⟨%r₂, %hR, Hp₂⟩
        ihave HΦ₂ : (|={E}=> Φ₂ r₂) $$ [Hpost Hp₂]
        · iapply Hpost $$ %r₂ Hp₂
        iapply fupd_wand_wand $$ [W] HΦ₂
        iapply W $$ %r₁ %r₂ %hR
  fwd := fun op E τs τ_ret hret vs₁ vs₂ hargs Φ₁ Φ₂ => by
    dsimp [MagicSpecs.ofHoareTable]
    cases htbl : tbl op with
    | none =>
      iintro _ H
      iapply fupd_intro
      iexact H
    | some s =>
      iintro W H
      imod H
      icases H with ⟨%i, Hpre, Hpost⟩
      imodintro
      imodintro
      iexists i
      isplitl [Hpre]
      · iapply ((hpre op s htbl τs τ_ret hret hargs).2 i) $$ Hpre
      · iintro %r₂ Hp₂
        ihave H₁ : iprop(∃ r₁ : RtVal,
            ⌜SimRtValTy prog₁ τ_ret r₁ r₂ ∧ RtVal.MagicRetValid validRet r₁⌝ ∗
            s.Post i τ_ret vs₁ r₁) $$ [Hp₂]
        · iapply (hpost_fwd op s htbl τs τ_ret i r₂ hret hargs) $$ Hp₂
        icases H₁ with ⟨%r₁, %hR, Hp₁⟩
        ihave HΦ₁ : (|={E}=> Φ₁ r₁) $$ [Hpost Hp₁]
        · iapply Hpost $$ %r₁ Hp₁
        iapply fupd_wand_wand $$ [W] HΦ₁
        iapply W $$ %r₁ %r₂ %hR

/-- Closure-free helper for `MagicSpecs.ofHoareTable_simCompatible`: when preconditions restrict
    arguments to first-order values (where `SimVal` collapses to equality) and postconditions ensure
    results have first-order type `τ_ret`, `ofHoareTable tbl` is automatically `SimCompatible`. -/
def _root_.LeanDev.HLLC.Iris.MagicSpecs.ofHoareTable_simCompatible_firstOrder {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] (prog₁ : Prog)
    (tbl : MagicName → Option (HoareMagicSpec GF))
    (validRet : MagicName → Ty → Prop)
    (hpre_fo : ∀ op s, tbl op = some s → ∀ (i : s.Idx) (τ_ret : Ty) (vs : List Val),
      validRet op τ_ret →
      ⊢ s.Pre i τ_ret vs -∗ ⌜∀ v ∈ vs, v.isFirstOrder = true⌝ ∗ s.Pre i τ_ret vs)
    (hpost_ty : ∀ op s, tbl op = some s → ∀ (i : s.Idx) (τ_ret : Ty) (vs : List Val) (r : RtVal),
      validRet op τ_ret →
      ⊢ s.Post i τ_ret vs r -∗ ⌜RtValHasType prog₁ r τ_ret ∧ r.isFirstOrder = true⌝ ∗
        s.Post i τ_ret vs r) :
    MagicSpecs.SimCompatible prog₁ (MagicSpecs.ofHoareTable tbl) where
  validRet := validRet
  bwd := fun op E τs τ_ret hret vs₁ vs₂ hargs Φ₁ Φ₂ => by
    have args_eq_right : ∀ {us₁ us₂ : List Val},
        List.Forall₂ SimVal us₁ us₂ → (∀ v ∈ us₂, v.isFirstOrder = true) → us₁ = us₂ := by
      intro us₁ us₂ hus hfo
      induction hus with
      | nil => rfl
      | cons hv _ ih =>
        rw [SimVal.eq_of_isFirstOrder_right hv (hfo _ List.mem_cons_self),
          ih (fun v hm => hfo v (List.mem_cons_of_mem _ hm))]
    dsimp [MagicSpecs.ofHoareTable]
    cases htbl : tbl op with
    | none =>
      iintro _ H
      iapply fupd_intro
      iexact H
    | some s =>
      iintro W H
      imod H
      icases H with ⟨%i, Hpre, Hpost⟩
      ihave Hfo : iprop(⌜∀ v ∈ vs₂, v.isFirstOrder = true⌝ ∗ s.Pre i τ_ret vs₂) $$ [Hpre]
      · iapply (hpre_fo op s htbl i τ_ret vs₂ hret) $$ Hpre
      icases Hfo with ⟨%hfo, Hpre'⟩
      have heq : vs₁ = vs₂ := args_eq_right hargs.1 hfo
      subst heq
      imodintro
      imodintro
      iexists i
      isplitl [Hpre']
      · iexact Hpre'
      · iintro %r Hp
        ihave Hty : iprop(⌜RtValHasType prog₁ r τ_ret ∧ r.isFirstOrder = true⌝ ∗
            s.Post i τ_ret vs₁ r) $$ [Hp]
        · iapply (hpost_ty op s htbl i τ_ret vs₁ r hret) $$ Hp
        icases Hty with ⟨%hty, Hp'⟩
        ihave HΦ₂ : (|={E}=> Φ₂ r) $$ [Hpost Hp']
        · iapply Hpost $$ %r Hp'
        iapply fupd_wand_wand $$ [W] HΦ₂
        have hR : SimRtValTy prog₁ τ_ret r r ∧ RtVal.MagicRetValid validRet r :=
          ⟨⟨SimRtVal.refl r, hty.1⟩, RtVal.magicRetValid_of_isFirstOrder validRet hty.2⟩
        iapply W $$ %r %r %hR
  fwd := fun op E τs τ_ret hret vs₁ vs₂ hargs Φ₁ Φ₂ => by
    have args_eq_left : ∀ {us₁ us₂ : List Val},
        List.Forall₂ SimVal us₁ us₂ → (∀ v ∈ us₁, v.isFirstOrder = true) → us₁ = us₂ := by
      intro us₁ us₂ hus hfo
      induction hus with
      | nil => rfl
      | cons hv _ ih =>
        rw [SimVal.eq_of_isFirstOrder_left hv (hfo _ List.mem_cons_self),
          ih (fun v hm => hfo v (List.mem_cons_of_mem _ hm))]
    dsimp [MagicSpecs.ofHoareTable]
    cases htbl : tbl op with
    | none =>
      iintro _ H
      iapply fupd_intro
      iexact H
    | some s =>
      iintro W H
      imod H
      icases H with ⟨%i, Hpre, Hpost⟩
      ihave Hfo : iprop(⌜∀ v ∈ vs₁, v.isFirstOrder = true⌝ ∗ s.Pre i τ_ret vs₁) $$ [Hpre]
      · iapply (hpre_fo op s htbl i τ_ret vs₁ hret) $$ Hpre
      icases Hfo with ⟨%hfo, Hpre'⟩
      have heq : vs₁ = vs₂ := args_eq_left hargs.1 hfo
      subst heq
      imodintro
      imodintro
      iexists i
      isplitl [Hpre']
      · iexact Hpre'
      · iintro %r Hp
        ihave Hty : iprop(⌜RtValHasType prog₁ r τ_ret ∧ r.isFirstOrder = true⌝ ∗
            s.Post i τ_ret vs₁ r) $$ [Hp]
        · iapply (hpost_ty op s htbl i τ_ret vs₁ r hret) $$ Hp
        icases Hty with ⟨%hty, Hp'⟩
        ihave HΦ₁ : (|={E}=> Φ₁ r) $$ [Hpost Hp']
        · iapply Hpost $$ %r Hp'
        iapply fupd_wand_wand $$ [W] HΦ₁
        have hR : SimRtValTy prog₁ τ_ret r r ∧ RtVal.MagicRetValid validRet r :=
          ⟨⟨SimRtVal.refl r, hty.1⟩, RtVal.magicRetValid_of_isFirstOrder validRet hty.2⟩
        iapply W $$ %r %r %hR

theorem Prog.magicRetValid_of_forall₂ {P : MagicName → Ty → Prop} {p₁ p₂ : Prog}
    (h : List.Forall₂ SimFunDecl p₁ p₂) (hp : Prog.MagicRetValid P p₁) :
    Prog.MagicRetValid P p₂ := by
  intro fd₂ hmem
  obtain ⟨fd₁, hmem₁, hfd⟩ := forall₂_simFunDecl_mem_right h hmem
  exact hfd.body_magic P (hp fd₁ hmem₁)

theorem Val.magicRetValid_of_evalSimple {P : MagicName → Ty → Prop} {e : Expr} {v : Val}
    (he : Expr.MagicRetValid P e) (hev : evalSimple e = some v) :
    Val.MagicRetValid P v := by
  match e with
  | .val w =>
    simp only [evalSimple, Option.some.injEq] at hev; subst hev; exact he
  | .lam x b =>
    simp only [evalSimple, Option.some.injEq] at hev; subst hev; exact he
  | .pair e₀ e₁ =>
    simp only [evalSimple] at hev
    split at hev
    · rename_i v₀ v₁ h₀ h₁
      simp only [Option.some.injEq] at hev; subst hev
      exact And.intro (Val.magicRetValid_of_evalSimple (e := e₀) he.1 h₀)
        (Val.magicRetValid_of_evalSimple (e := e₁) he.2 h₁)
    · contradiction
  | .inl e' =>
    simp only [evalSimple, Option.map_eq_some_iff] at hev
    obtain ⟨w, hw, rfl⟩ := hev
    exact Val.magicRetValid_of_evalSimple (e := e') (v := w) he hw
  | .inr e' =>
    simp only [evalSimple, Option.map_eq_some_iff] at hev
    obtain ⟨w, hw, rfl⟩ := hev
    exact Val.magicRetValid_of_evalSimple (e := e') (v := w) he hw
  | .fst e' =>
    simp only [evalSimple] at hev
    split at hev
    · rename_i v₀ v₁ he₀
      simp only [Option.some.injEq] at hev; subst hev
      exact (Val.magicRetValid_of_evalSimple (e := e') he he₀).1
    · contradiction
  | .snd e' =>
    simp only [evalSimple] at hev
    split at hev
    · rename_i v₀ v₁ he₀
      simp only [Option.some.injEq] at hev; subst hev
      exact (Val.magicRetValid_of_evalSimple (e := e') he he₀).2
    · contradiction
  | .var _ | .unop _ _ | .binop _ _ _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    simp [evalSimple] at hev

theorem evalUnOp_magicRetValid {P : MagicName → Ty → Prop} {op : LeanDev.LLBC.UnOp} {v w : Val}
    (h : evalUnOp op v = some w) : Val.MagicRetValid P w := by
  unfold evalUnOp at h
  split at h
  all_goals first | contradiction | (simp only [Option.some.injEq] at h; subst h; trivial)

theorem evalBinOp_magicRetValid {P : MagicName → Ty → Prop} {op : LeanDev.LLBC.BinOp}
    {v₀ v₁ w : Val} (h : evalBinOp op v₀ v₁ = some w) : Val.MagicRetValid P w := by
  unfold evalBinOp at h
  split at h
  all_goals first | contradiction | (simp only [Option.some.injEq] at h; subst h; trivial)

def OptValsMagicRetValid (P : MagicName → Ty → Prop) : Option (List Val) → Prop
  | none => True
  | some vs => ∀ v ∈ vs, Val.MagicRetValid P v

/-! ### Backward Simulation (`wp` of the simplified term implies `wp` of the source) -/

section Backward

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

/-- Backward result transfer with magic-return-type validity tracking. -/
abbrev PostBM (prog₁ : Prog) (P : MagicName → Ty → Prop) (τ : Ty)
    (Ψ₂ Ψ₁ : Post GF) : IProp GF :=
  iprop(∀ (r₁ r₂ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂ ∧ RtVal.MagicRetValid P r₁),
    Ψ₂ r₂ -∗ Ψ₁ r₁)

/-- Backward continuation hypothesis: the left continuation `k₁` simulates `wpWith MSpecs E prog₂`. -/
abbrev ContB (MSpecs : MagicSpecs GF) (E : CoPset) (prog₁ prog₂ : Prog)
    (P : MagicName → Ty → Prop) (k₁ : Cont GF) : IProp GF :=
  iprop(∀ (e₁ e₂ : Expr) (τ : Ty)
      (_ : HasType prog₁ [] e₁ τ ∧ SimExpr [] e₁ e₂ ∧ Expr.MagicRetValid P e₁)
      (Ψ₁ Ψ₂ : Post GF), PostBM prog₁ P τ Ψ₂ Ψ₁ -∗ wpWith MSpecs E prog₂ e₂ Ψ₂ -∗ k₁ e₁ Ψ₁)

/-- Backward argument-list result transfer. -/
abbrev ArgsPostB (prog₁ : Prog) (P : MagicName → Ty → Prop) (τs : List Ty) (Ψ₂ Ψ₁ : Post GF)
    (K₂ K₁ : List Val → IProp GF) : IProp GF :=
  iprop(∀ (o₁ o₂ : Option (List Val)) (_ : SimArgsOut prog₁ τs o₁ o₂ ∧ OptValsMagicRetValid P o₁),
    argsPost Ψ₂ K₂ o₂ -∗ argsPost Ψ₁ K₁ o₁)

theorem postBM_apply {prog₁ : Prog} {P : MagicName → Ty → Prop} {τ : Ty} {r₁ r₂ : RtVal}
    {Ψ₁ Ψ₂ : Post GF} (hR : SimRtValTy prog₁ τ r₁ r₂) (hm : RtVal.MagicRetValid P r₁) :
    ⊢ PostBM prog₁ P τ Ψ₂ Ψ₁ -∗ Ψ₂ r₂ -∗ Ψ₁ r₁ := by
  iintro W H
  iapply W $$ %r₁ %r₂ %⟨hR, hm⟩ H

theorem postBM_apply_fupd {prog₁ : Prog} {P : MagicName → Ty → Prop} {τ : Ty} {r₁ r₂ : RtVal}
    {Ψ₁ Ψ₂ : Post GF} (hR : SimRtValTy prog₁ τ r₁ r₂) (hm : RtVal.MagicRetValid P r₁) :
    ⊢ PostBM prog₁ P τ Ψ₂ Ψ₁ -∗ (|={E}=> Ψ₂ r₂) ={E}=∗ Ψ₁ r₁ := by
  iintro W H
  iapply fupd_wand_wand $$ [W] H
  iapply (postBM_apply hR hm) $$ W

theorem contB_apply {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog} {P : MagicName → Ty → Prop}
    {k₁ : Cont GF} {e₁ e₂ : Expr} {τ : Ty} {Ψ₁ Ψ₂ : Post GF}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂) (hm : Expr.MagicRetValid P e₁) :
    ⊢ ContB MSpecs E prog₁ prog₂ P k₁ -∗ PostBM prog₁ P τ Ψ₂ Ψ₁ -∗
        wpWith MSpecs E prog₂ e₂ Ψ₂ -∗ k₁ e₁ Ψ₁ := by
  iintro Hk W H
  iapply Hk $$ %e₁ %e₂ %τ %⟨hwt, hsim, hm⟩ %Ψ₁ %Ψ₂ W H

theorem contB_apply_fupd {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    {P : MagicName → Ty → Prop} {k₁ : Cont GF} {e₁ e₂ : Expr} {τ : Ty} {Ψ₁ Ψ₂ : Post GF}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂) (hm : Expr.MagicRetValid P e₁) :
    ⊢ ContB MSpecs E prog₁ prog₂ P k₁ -∗ PostBM prog₁ P τ Ψ₂ Ψ₁ -∗
        wpWith MSpecs E prog₂ e₂ Ψ₂ ={E}=∗ k₁ e₁ Ψ₁ := by
  iintro Hk W H
  iapply fupd_intro_wand
  iapply (contB_apply hwt hsim hm) $$ Hk W H

theorem argsPostB_apply {prog₁ : Prog} {P : MagicName → Ty → Prop} {τs : List Ty}
    {o₁ o₂ : Option (List Val)} {Ψ₁ Ψ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hO : SimArgsOut prog₁ τs o₁ o₂) (hm : OptValsMagicRetValid P o₁) :
    ⊢ ArgsPostB prog₁ P τs Ψ₂ Ψ₁ K₂ K₁ -∗ argsPost Ψ₂ K₂ o₂ -∗ argsPost Ψ₁ K₁ o₁ := by
  iintro W H
  iapply W $$ %o₁ %o₂ %⟨hO, hm⟩ H

theorem argsPostB_apply_fupd {prog₁ : Prog} {P : MagicName → Ty → Prop} {τs : List Ty}
    {o₁ o₂ : Option (List Val)} {Ψ₁ Ψ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hO : SimArgsOut prog₁ τs o₁ o₂) (hm : OptValsMagicRetValid P o₁) :
    ⊢ ArgsPostB prog₁ P τs Ψ₂ Ψ₁ K₂ K₁ -∗ (|={E}=> argsPost Ψ₂ K₂ o₂) ={E}=∗
        argsPost Ψ₁ K₁ o₁ := by
  iintro W H
  iapply fupd_wand_wand $$ [W] H
  iapply (argsPostB_apply hO hm) $$ W

theorem bwd_val {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog} {P : MagicName → Ty → Prop}
    {v₁ : Val} {e₂ : Expr} {τ : Ty} {Ψ₁ Ψ₂ : Post GF}
    (hsim : SimExpr [] (.val v₁) e₂) (hwt : HasType prog₁ [] (.val v₁) τ)
    (hm : Val.MagicRetValid P v₁) :
    ⊢ PostBM prog₁ P τ Ψ₂ Ψ₁ -∗ wpWith MSpecs E prog₂ e₂ Ψ₂ ={E}=∗ Ψ₁ (.val v₁) := by
  obtain ⟨v₂, he, hsv⟩ := evalSimple_of_simExpr_val hsim
  have hv : ValHasType prog₁ v₁ τ := by cases hwt with | val h => exact h
  rw [wpWith_of_evalSimple MSpecs he]
  exact postBM_apply_fupd (SimRtValTy.val' hsv hv) hm

mutual
/-- **Backward one-step structural simulation.** -/
theorem wpStep_bwd {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁) {k₁ : Cont GF}
    (e₁ e₂ : Expr) (τ : Ty) (Ψ₁ Ψ₂ : Post GF)
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂)
    (hm : Expr.MagicRetValid hmagic.validRet e₁) :
    ⊢ □ ContB MSpecs E prog₁ prog₂ hmagic.validRet k₁ -∗
        PostBM prog₁ hmagic.validRet τ Ψ₂ Ψ₁ -∗ wpWith MSpecs E prog₂ e₂ Ψ₂ -∗
      wpStep MSpecs E prog₁ k₁ e₁ Ψ₁ := by
  match hsim with
  | .val hv =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.val hv) hwt hm) $$ W H
  | .valLam x hfree hb =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.valLam x hfree hb) hwt hm) $$ W H
  | .valPair h₀ h₁ =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.valPair h₀ h₁) hwt hm) $$ W H
  | .valInl h =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.valInl h) hwt hm) $$ W H
  | .valInr h =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.valInr h) hwt hm) $$ W H
  | .valFst h =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.valFst h) hwt hm) $$ W H
  | .valSnd h =>
    rw [wpStep_val]; iintro #_ W H; iapply (bwd_val (.valSnd h) hwt hm) $$ W H
  | .var x => cases hwt with | var h => simp at h
  | .panic =>
    rw [wpStep_panic, wpWith_panic]; iintro #_ W H
    iapply (postBM_apply_fupd SimRtValTy.panic' trivial) $$ W H
  | .ub =>
    rw [wpStep_ub, wpWith_ub]; iintro #_ _ H; iexact H
  | .unop op hs =>
    cases hwt with
    | unop ha hop =>
      rw [wpStep_unop, wpWith_unop]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ ha hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, _⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        obtain ⟨w₁, hop₁, hw₁⟩ := UnOpHasType.eval_sound hop hT
        obtain ⟨w₂, hop₂, hw⟩ := evalUnOp_sim hv hop₁
        simp only [bindVal_val, hop₁, hop₂]
        iapply (postBM_apply_fupd (SimRtValTy.val' hw hw₁) (evalUnOp_magicRetValid hop₁)) $$ W H₂
  | .binop op hs₀ hs₁ =>
    cases hwt with
    | binop h₀ h₁ hop =>
      rw [wpStep_binop, wpWith_binop]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₀ hs₀ hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, _⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv₀ =>
        simp only [bindVal_val]
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hs₁ hm.2) $$ Hk [W] H₂
        iintro %r₁' %r₂' %hR' H₃
        obtain ⟨⟨hR', hT'⟩, _⟩ := hR'
        cases hR' with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₃
        | val hv₁ =>
          obtain ⟨w₁, hop₁, hw₁⟩ := BinOpHasType.eval_sound hop hT hT'
          obtain ⟨w₂, hop₂, hw⟩ := evalBinOp_sim hv₀ hv₁ hop₁
          simp only [bindVal_val, hop₁, hop₂]
          iapply (postBM_apply_fupd (SimRtValTy.val' hw hw₁)
            (evalBinOp_magicRetValid hop₁)) $$ W H₃
  | .pair hs₀ hs₁ =>
    cases hwt with
    | pair h₀ h₁ =>
      rw [wpStep_pair, wpWith_pair]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₀ hs₀ hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv₀ =>
        simp only [bindVal_val]
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hs₁ hm.2) $$ Hk [W] H₂
        iintro %r₁' %r₂' %hR' H₃
        obtain ⟨⟨hR', hT'⟩, hm₁⟩ := hR'
        cases hR' with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₃
        | val hv₁ =>
          simp only [bindVal_val]
          iapply (postBM_apply_fupd (SimRtValTy.val' (.pair hv₀ hv₁) (.pair hT hT'))
            ⟨hm₀, hm₁⟩) $$ W H₃
  | .fst hs =>
    cases hwt with
    | fst h =>
      rw [wpStep_fst, wpWith_fst]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        obtain ⟨a, b, rfl, ha, _⟩ := ValHasType.canonical_pair hT
        cases hv with
        | pair hva _ =>
          simp only [bindVal_val]
          iapply (postBM_apply_fupd (SimRtValTy.val' hva ha) hm₀.1) $$ W H₂
  | .snd hs =>
    cases hwt with
    | snd h =>
      rw [wpStep_snd, wpWith_snd]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        obtain ⟨a, b, rfl, _, hb⟩ := ValHasType.canonical_pair hT
        cases hv with
        | pair _ hvb =>
          simp only [bindVal_val]
          iapply (postBM_apply_fupd (SimRtValTy.val' hvb hb) hm₀.2) $$ W H₂
  | .inl hs =>
    cases hwt with
    | inl h =>
      rw [wpStep_inl, wpWith_inl]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (postBM_apply_fupd (SimRtValTy.val' (.inl hv) (.inl hT)) hm₀) $$ W H₂
  | .inr hs =>
    cases hwt with
    | inr h =>
      rw [wpStep_inr, wpWith_inr]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (postBM_apply_fupd (SimRtValTy.val' (.inr hv) (.inr hT)) hm₀) $$ W H₂
  | .matchSum (x₀ := x₀) (x₁ := x₁) hs hs₀ hs₁ =>
    cases hwt with
    | matchSum h h₀ h₁ =>
      rw [wpStep_matchSum, wpWith_matchSum]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        rcases ValHasType.canonical_sum hT with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
        · cases hv with
          | inl hva =>
            iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₀ ha)
              (SimExpr.subst_top x₀ hs₀ hva) (Expr.magicRetValid_subst hm.2.1 hm₀)) $$ Hk W H₂
        · cases hv with
          | inr hva =>
            iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₁ ha)
              (SimExpr.subst_top x₁ hs₁ hva) (Expr.magicRetValid_subst hm.2.2 hm₀)) $$ Hk W H₂
  | .ite hsc hst hse =>
    cases hwt with
    | ite hc ht he =>
      rw [wpStep_ite, wpWith_ite]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hc hsc hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, _⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        obtain ⟨b, rfl⟩ := ValHasType.canonical_bool hT
        cases hv
        cases b
        · iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ he hse hm.2.2) $$ Hk W H₂
        · iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ ht hst hm.2.1) $$ Hk W H₂
  | .letIn x hs₀ hs₁ =>
    cases hwt with
    | letIn h₁ h₂ =>
      rw [wpStep_letIn, wpWith_letIn]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hs₀ hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₂ hT)
          (SimExpr.subst_top x hs₁ hv) (Expr.magicRetValid_subst hm.2 hm₀)) $$ Hk W H₂
  | .lam x hb =>
    cases hwt with
    | lam hbody =>
      rw [wpStep_lam, wpWith_lam]
      iintro #_ W H
      iapply (postBM_apply_fupd (SimRtValTy.val' (.lam x hb) (.lam hbody)) hm) $$ W H
  | .app hsf hsa =>
    cases hwt with
    | app hef hea =>
      rw [wpStep_app, wpWith_app]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hef hsf hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        obtain ⟨x, body, rfl, hbody⟩ := ValHasType.canonical_fn hT
        cases hv with
        | lam _ hb =>
          iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hea hsa hm.2) $$ Hk [W] H₂
          iintro %r₁' %r₂' %hR' H₃
          obtain ⟨⟨hR', hT'⟩, hm₁⟩ := hR'
          cases hR' with
          | panic =>
            simp only [bindVal_panic]
            iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₃
          | val hva =>
            simp only [bindVal_val]
            iapply (contB_apply_fupd (HasType.subst hbody hT') (SimExpr.subst_top x hb hva)
              (Expr.magicRetValid_subst hm₀ hm₁)) $$ Hk W H₃
  | .call fn has =>
    cases hwt with
    | @call _ _ _ fd₁ hfind hargs =>
      rw [wpStep_call, wpWith_call]
      iintro #Hk W H
      iapply (wpStepArgs_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ _ _ hargs has hm) $$ Hk [W] H
      iintro %o₁ %o₂ %hO H₂
      obtain ⟨hO, hm_vs⟩ := hO
      rcases o₁ with _ | vs₁ <;> rcases o₂ with _ | vs₂ <;> simp only [SimArgsOut] at hO
      · iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      · obtain ⟨hvs, hts⟩ := hO
        obtain ⟨fd₂, hfind₂, hfd⟩ := hprog.findFun?_some hfind
        have hlen₁ : fd₁.params.length = vs₁.length := by
          have h1 := hts.length_eq
          simp only [List.length_map] at h1
          omega
        have hlen₂ : fd₂.params.length = vs₂.length := by
          rw [← hfd.params_eq, hlen₁, hvs.length_eq]
        have hbody_ty : HasType prog₁ []
            (fd₁.body.substMany ((fd₁.params.map Prod.fst).zip vs₁)) fd₁.retTy := by
          have hfd_wt : HasType prog₁ (fd₁.params ++ []) fd₁.body fd₁.retTy := by
            rw [List.append_nil]; exact hprog_wt fd₁ (Prog.findFun?_mem hfind)
          exact HasType.substMany hfd_wt hts
        have hbody_sim : SimExpr [] (fd₁.body.substMany ((fd₁.params.map Prod.fst).zip vs₁))
            (fd₂.body.substMany ((fd₂.params.map Prod.fst).zip vs₂)) := by
          have hlen_par : (fd₁.params.map Prod.fst).length = vs₁.length := by
            rw [List.length_map, hlen₁]
          have hsub := SimExpr.substMany hvs hlen_par hfd.body_sim
          rw [hfd.params_eq] at hsub ⊢
          exact hsub
        have hbody_hm : Expr.MagicRetValid hmagic.validRet
            (fd₁.body.substMany ((fd₁.params.map Prod.fst).zip vs₁)) :=
          Expr.magicRetValid_substMany (hmagic_prog fd₁ (Prog.findFun?_mem hfind))
            (fun p hp => hm_vs p.2 (List.of_mem_zip hp).2)
        dsimp only [argsPost]
        simp only [hfind, hfind₂, hlen₁, hlen₂, ↓reduceIte]
        iapply (contB_apply_fupd hbody_ty hbody_sim hbody_hm) $$ Hk W H₂
  | .magic op _ has =>
    cases hwt with
    | @magic _ _ τs _ _ hargs =>
      rw [wpStep_magic, wpWith_magic]
      iintro #Hk W H
      iapply (wpStepArgs_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ _ _ hargs has hm.2) $$ Hk [W] H
      iintro %o₁ %o₂ %hO H₂
      obtain ⟨hO, _⟩ := hO
      rcases o₁ with _ | vs₁ <;> rcases o₂ with _ | vs₂ <;> simp only [SimArgsOut] at hO
      · dsimp only [argsPost]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      · dsimp only [argsPost]
        imod H₂
        iapply (hmagic.bwd op E τs τ hm.1 hO Ψ₁ Ψ₂) $$ W H₂
  | .loop x hsi hsb =>
    cases hwt with
    | loop hinit hbody =>
      rw [wpStep_loop, wpWith_loop]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hinit hsi hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst hbody hT)
          (SimExpr.subst_top x hsb hv) (Expr.magicRetValid_subst hm.2 hm₀)) $$ Hk [W] H₂
        iintro %r₁' %r₂' %hR' H₃
        obtain ⟨⟨hR', hT'⟩, hm'⟩ := hR'
        cases hR' with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₃
        | val hv' =>
          simp only [bindVal_val]
          rcases ValHasType.canonical_sum hT' with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
          · cases hv' with
            | inl hva =>
              iapply (contB_apply_fupd (HasType.loop (.val ha) hbody)
                (SimExpr.loop x (.val hva) hsb) ⟨hm', hm.2⟩) $$ Hk W H₃
          · cases hv' with
            | inr hva => iapply (postBM_apply_fupd (SimRtValTy.val' hva ha) hm') $$ W H₃
  | .redLetSimple x hc hs₂ hcan hb =>
    cases hwt with
    | letIn h₁ h₂ =>
      obtain ⟨v₁, hev, hT, hval⟩ := evalSimple_of_congr_simple hc hs₂ h₁
      have hmv₁ := Val.magicRetValid_of_evalSimple hm.1 hev
      rw [wpStep_letIn, wpStep_of_evalSimple MSpecs _ hev, bindVal_val, fupd_wpStep]
      exact wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₂ hT)
        (hb.of_congrExpr_subst_substSimpleExpr hcan (by intro _ hu; cases hu) (fun hf => hval hf))
        (Expr.magicRetValid_subst hm.2 hmv₁)
  | .redAppSimple x hb hc hs₂ hcan =>
    cases hwt with
    | app hef hea =>
      cases hef with
      | lam hbody =>
        obtain ⟨v₁, hev, hT, hval⟩ := evalSimple_of_congr_simple hc hs₂ hea
        have hmv₁ := Val.magicRetValid_of_evalSimple hm.2 hev
        rw [wpStep_app, wpStep_lam, bindVal_val, fupd_wpStep, wpStep_of_evalSimple MSpecs _ hev,
          bindVal_val, fupd_idem_eq]
        iintro #Hk W H
        iapply (contB_apply_fupd (HasType.subst hbody hT)
          (hb.of_congrExpr_subst_substSimpleExpr hcan (by intro _ hu; cases hu)
            (fun hf => hval hf))
          (Expr.magicRetValid_subst hm.1 hmv₁)) $$ Hk W H
  | .redAppToLet x hb ha =>
    cases hwt with
    | app hef hea =>
      cases hef with
      | lam hbody =>
        rw [wpStep_app, wpStep_lam, bindVal_val, fupd_wpStep, wpWith_letIn]
        iintro #Hk W H
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hea ha hm.2) $$ Hk [W] H
        iintro %r₁ %r₂ %hR H₂
        obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
        cases hR with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
        | val hv =>
          simp only [bindVal_val]
          iapply (contB_apply_fupd (HasType.subst hbody hT) (hb.subst x hv).toSimExpr
            (Expr.magicRetValid_subst hm.1 hm₀)) $$ Hk W H₂
  | .redAppId x ha =>
    cases hwt with
    | app hef hea =>
      cases hef with
      | lam hbody =>
        cases hbody with
        | var hlook =>
          simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
          subst hlook
          rw [wpStep_app, wpStep_lam, bindVal_val, fupd_wpStep]
          iintro #Hk W H
          iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hea ha hm.2) $$ Hk [W] H
          iintro %r₁ %r₂ %hR H₂
          obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
          cases hR with
          | panic =>
            simp only [bindVal_panic]
            iapply (postBM_apply SimRtValTy.panic' trivial) $$ W H₂
          | val hv =>
            simp only [bindVal_val, subst_var_same]
            iapply (contB_apply_fupd (.val hT) (.val hv) hm₀) $$ Hk W [H₂]
            rw [wpWith_val]
            iapply fupd_intro_wand $$ H₂
  | .redLetId x ha =>
    cases hwt with
    | letIn h₁ h₂ =>
      cases h₂ with
      | var hlook =>
        simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
        subst hlook
        rw [wpStep_letIn]
        simp only [subst_var_same, wpStep_val]
        iintro #Hk W H
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ ha hm.1) $$ Hk [W] H
        iintro %r₁ %r₂ %hR H₂
        cases r₁ with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply hR.1 hR.2) $$ W H₂
        | val v₁ =>
          simp only [bindVal_val]
          iapply fupd_intro_wand
          iapply (postBM_apply hR.1 hR.2) $$ W H₂
  | .redFstPair hc₀ hc₁ hs₁ =>
    cases hwt with
    | fst h =>
      cases h with
      | pair h₀ h₁ =>
        obtain ⟨w, hev, _, _⟩ := evalSimple_of_congr_simple hc₁ hs₁ h₁
        rw [wpStep_fst, wpStep_pair]
        simp only [wpStep_of_evalSimple MSpecs _ hev, bindVal_val, fupd_idem_eq]
        iintro #Hk W H
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₀ hc₀.toSimExpr
          hm.1) $$ Hk [W] H
        iintro %r₁ %r₂ %hR H₂
        cases r₁ with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply hR.1 hR.2) $$ W H₂
        | val v₀ =>
          simp only [bindVal_val]
          iapply fupd_intro_wand
          iapply (postBM_apply hR.1 hR.2) $$ W H₂
  | .redSndPair hc₀ hc₁ hs₀ =>
    cases hwt with
    | snd h =>
      cases h with
      | pair h₀ h₁ =>
        obtain ⟨w, hev, _, _⟩ := evalSimple_of_congr_simple hc₀ hs₀ h₀
        rw [wpStep_snd, wpStep_pair, wpStep_of_evalSimple MSpecs _ hev, bindVal_val, fupd_wpStep]
        simp only [bindVal_val, fupd_idem_eq]
        iintro #Hk W H
        iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hc₁.toSimExpr
          hm.2) $$ Hk [W] H
        iintro %r₁ %r₂ %hR H₂
        cases r₁ with
        | panic =>
          simp only [bindVal_panic]
          iapply (postBM_apply hR.1 hR.2) $$ W H₂
        | val v₁ =>
          simp only [bindVal_val]
          iapply fupd_intro_wand
          iapply (postBM_apply hR.1 hR.2) $$ W H₂
  | .redFstValPair hv₀ hv₁ =>
    cases hwt with
    | fst h =>
      cases h with
      | val hv =>
        cases hv with
        | pair ht₀ ht₁ =>
          rw [wpStep_fst, wpStep_val, bindVal_val, fupd_idem_eq, wpWith_val]
          iintro #_ W H
          iapply (postBM_apply_fupd (SimRtValTy.val' hv₀ ht₀) hm.1) $$ W H
  | .redSndValPair hv₀ hv₁ =>
    cases hwt with
    | snd h =>
      cases h with
      | val hv =>
        cases hv with
        | pair ht₀ ht₁ =>
          rw [wpStep_snd, wpStep_val, bindVal_val, fupd_idem_eq, wpWith_val]
          iintro #_ W H
          iapply (postBM_apply_fupd (SimRtValTy.val' hv₁ ht₁) hm.2) $$ W H
termination_by 2 * e₁.numNodes
decreasing_by
  all_goals
    simp_wf
    (try simp only [Expr.numNodes_subst])
    simp only [Expr.numNodes] at *
    omega

/-- **Backward one-step structural simulation of argument lists.** -/
theorem wpStepArgs_bwd {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁) {k₁ : Cont GF}
    (as₁ as₂ : List Expr) (τs : List Ty) (Ψ₁ Ψ₂ : Post GF) (K₁ K₂ : List Val → IProp GF)
    (hwt : ArgsHaveType prog₁ [] as₁ τs) (hsim : SimArgs [] as₁ as₂)
    (hm : Expr.MagicRetValidList hmagic.validRet as₁) :
    ⊢ □ ContB MSpecs E prog₁ prog₂ hmagic.validRet k₁ -∗
        ArgsPostB prog₁ hmagic.validRet τs Ψ₂ Ψ₁ K₂ K₁ -∗ wpArgsWith MSpecs E prog₂ as₂ Ψ₂ K₂ -∗
      wpStepArgs MSpecs E prog₁ k₁ as₁ Ψ₁ K₁ := by
  match hsim with
  | .nil =>
    cases hwt with
    | nil =>
      rw [wpArgsWith_nil, wpStepArgs_nil]
      iintro #_ W H
      iapply (argsPostB_apply_fupd (o₁ := some []) (o₂ := some []) ⟨.nil, .nil⟩
        (by simp [OptValsMagicRetValid])) $$ W H
  | .cons (e₁ := e) hs hss =>
    cases hwt with
    | cons h hs' =>
      have hpos := e.numNodes_pos
      rw [wpArgsWith_cons, wpStepArgs_cons]
      iintro #Hk W H
      iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (argsPostB_apply (o₁ := none) (o₂ := none) trivial trivial) $$ W H₂
      | @val v₁ v₂ hv =>
        simp only [bindVal_val]
        iapply (wpStepArgs_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ _ _ hs' hss
          hm.2) $$ Hk [W] H₂
        iintro %o₁ %o₂ %hO H₃
        obtain ⟨hO, hm_tl⟩ := hO
        rcases o₁ with _ | vs₁ <;> rcases o₂ with _ | vs₂ <;> simp only [SimArgsOut] at hO
        · iapply (argsPostB_apply (o₁ := none) (o₂ := none) trivial trivial) $$ W H₃
        · have hm_cons : OptValsMagicRetValid hmagic.validRet (some (v₁ :: vs₁)) := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hm₀
            · exact hm_tl w hw'
          iapply (argsPostB_apply (o₁ := some (v₁ :: vs₁)) (o₂ := some (v₂ :: vs₂))
            ⟨.cons hv hO.1, .cons hT hO.2⟩ hm_cons) $$ W H₃
termination_by 2 * Expr.numNodesList as₁ + 1
decreasing_by
  all_goals
    simp_wf
    simp only [Expr.numNodesList] at *
    omega
end

end Backward

/-! ### Forward Simulation (`wp` of the source implies `wp` of the simplified term) -/

section Forward

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

/-- Forward result transfer with magic-return-type validity tracking. -/
abbrev PostFM (prog₁ : Prog) (P : MagicName → Ty → Prop) (τ : Ty)
    (Ψ₁ Ψ₂ : Post GF) : IProp GF :=
  iprop(∀ (r₁ r₂ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂ ∧ RtVal.MagicRetValid P r₁),
    Ψ₁ r₁ -∗ Ψ₂ r₂)

/-- Forward continuation hypothesis: the right continuation `k₂` simulates `wpWith MSpecs E prog₁`. -/
abbrev ContF (MSpecs : MagicSpecs GF) (E : CoPset) (prog₁ : Prog)
    (P : MagicName → Ty → Prop) (k₂ : Cont GF) : IProp GF :=
  iprop(∀ (e₁ e₂ : Expr) (τ : Ty)
      (_ : HasType prog₁ [] e₁ τ ∧ SimExpr [] e₁ e₂ ∧ Expr.MagicRetValid P e₁)
      (Ψ₁ Ψ₂ : Post GF), PostFM prog₁ P τ Ψ₁ Ψ₂ -∗ wpWith MSpecs E prog₁ e₁ Ψ₁ -∗ k₂ e₂ Ψ₂)

/-- Forward argument-list result transfer. -/
abbrev ArgsPostF (prog₁ : Prog) (P : MagicName → Ty → Prop) (τs : List Ty) (Ψ₁ Ψ₂ : Post GF)
    (K₁ K₂ : List Val → IProp GF) : IProp GF :=
  iprop(∀ (o₁ o₂ : Option (List Val)) (_ : SimArgsOut prog₁ τs o₁ o₂ ∧ OptValsMagicRetValid P o₁),
    argsPost Ψ₁ K₁ o₁ -∗ argsPost Ψ₂ K₂ o₂)

theorem postFM_apply {prog₁ : Prog} {P : MagicName → Ty → Prop} {τ : Ty} {r₁ r₂ : RtVal}
    {Ψ₁ Ψ₂ : Post GF} (hR : SimRtValTy prog₁ τ r₁ r₂) (hm : RtVal.MagicRetValid P r₁) :
    ⊢ PostFM prog₁ P τ Ψ₁ Ψ₂ -∗ Ψ₁ r₁ -∗ Ψ₂ r₂ := by
  iintro W H
  iapply W $$ %r₁ %r₂ %⟨hR, hm⟩ H

theorem postFM_apply_fupd {prog₁ : Prog} {P : MagicName → Ty → Prop} {τ : Ty} {r₁ r₂ : RtVal}
    {Ψ₁ Ψ₂ : Post GF} (hR : SimRtValTy prog₁ τ r₁ r₂) (hm : RtVal.MagicRetValid P r₁) :
    ⊢ PostFM prog₁ P τ Ψ₁ Ψ₂ -∗ (|={E}=> Ψ₁ r₁) ={E}=∗ Ψ₂ r₂ := by
  iintro W H
  iapply fupd_wand_wand $$ [W] H
  iapply (postFM_apply hR hm) $$ W

theorem contF_apply {MSpecs : MagicSpecs GF} {prog₁ : Prog} {P : MagicName → Ty → Prop}
    {k₂ : Cont GF} {e₁ e₂ : Expr} {τ : Ty} {Ψ₁ Ψ₂ : Post GF}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂) (hm : Expr.MagicRetValid P e₁) :
    ⊢ ContF MSpecs E prog₁ P k₂ -∗ PostFM prog₁ P τ Ψ₁ Ψ₂ -∗
        wpWith MSpecs E prog₁ e₁ Ψ₁ -∗ k₂ e₂ Ψ₂ := by
  iintro Hk W H
  iapply Hk $$ %e₁ %e₂ %τ %⟨hwt, hsim, hm⟩ %Ψ₁ %Ψ₂ W H

theorem contF_apply_fupd {MSpecs : MagicSpecs GF} {prog₁ : Prog} {P : MagicName → Ty → Prop}
    {k₂ : Cont GF} {e₁ e₂ : Expr} {τ : Ty} {Ψ₁ Ψ₂ : Post GF}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂) (hm : Expr.MagicRetValid P e₁) :
    ⊢ ContF MSpecs E prog₁ P k₂ -∗ PostFM prog₁ P τ Ψ₁ Ψ₂ -∗
        wpWith MSpecs E prog₁ e₁ Ψ₁ ={E}=∗ k₂ e₂ Ψ₂ := by
  iintro Hk W H
  iapply fupd_intro_wand
  iapply (contF_apply hwt hsim hm) $$ Hk W H

theorem argsPostF_apply {prog₁ : Prog} {P : MagicName → Ty → Prop} {τs : List Ty}
    {o₁ o₂ : Option (List Val)} {Ψ₁ Ψ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hO : SimArgsOut prog₁ τs o₁ o₂) (hm : OptValsMagicRetValid P o₁) :
    ⊢ ArgsPostF prog₁ P τs Ψ₁ Ψ₂ K₁ K₂ -∗ argsPost Ψ₁ K₁ o₁ -∗ argsPost Ψ₂ K₂ o₂ := by
  iintro W H
  iapply W $$ %o₁ %o₂ %⟨hO, hm⟩ H

theorem argsPostF_apply_fupd {prog₁ : Prog} {P : MagicName → Ty → Prop} {τs : List Ty}
    {o₁ o₂ : Option (List Val)} {Ψ₁ Ψ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hO : SimArgsOut prog₁ τs o₁ o₂) (hm : OptValsMagicRetValid P o₁) :
    ⊢ ArgsPostF prog₁ P τs Ψ₁ Ψ₂ K₁ K₂ -∗ (|={E}=> argsPost Ψ₁ K₁ o₁) ={E}=∗
        argsPost Ψ₂ K₂ o₂ := by
  iintro W H
  iapply fupd_wand_wand $$ [W] H
  iapply (argsPostF_apply hO hm) $$ W

theorem fwd_val {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog} {P : MagicName → Ty → Prop}
    {k₂ : Cont GF} {v₁ : Val} {e₂ : Expr} {τ : Ty} {Ψ₁ Ψ₂ : Post GF}
    (hsim : SimExpr [] (.val v₁) e₂) (hwt : HasType prog₁ [] (.val v₁) τ)
    (hm : Val.MagicRetValid P v₁) :
    ⊢ PostFM prog₁ P τ Ψ₁ Ψ₂ -∗ (|={E}=> Ψ₁ (.val v₁)) -∗ wpStep MSpecs E prog₂ k₂ e₂ Ψ₂ := by
  obtain ⟨v₂, he, hsv⟩ := evalSimple_of_simExpr_val hsim
  have hv : ValHasType prog₁ v₁ τ := by cases hwt with | val h => exact h
  rw [wpStep_of_evalSimple MSpecs _ he]
  exact postFM_apply_fupd (SimRtValTy.val' hsv hv) hm

mutual
/-- **Forward one-step structural simulation.** -/
theorem wpStep_fwd {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁) {k₂ : Cont GF}
    (e₁ e₂ : Expr) (τ : Ty) (Ψ₁ Ψ₂ : Post GF)
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂)
    (hm : Expr.MagicRetValid hmagic.validRet e₁) :
    ⊢ □ ContF MSpecs E prog₁ hmagic.validRet k₂ -∗
        PostFM prog₁ hmagic.validRet τ Ψ₁ Ψ₂ -∗ wpWith MSpecs E prog₁ e₁ Ψ₁ -∗
      wpStep MSpecs E prog₂ k₂ e₂ Ψ₂ := by
  match hsim with
  | .val hv =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.val hv) hwt hm) $$ W H
  | .valLam x hfree hb =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.valLam x hfree hb) hwt hm) $$ W H
  | .valPair h₀ h₁ =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.valPair h₀ h₁) hwt hm) $$ W H
  | .valInl h =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.valInl h) hwt hm) $$ W H
  | .valInr h =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.valInr h) hwt hm) $$ W H
  | .valFst h =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.valFst h) hwt hm) $$ W H
  | .valSnd h =>
    rw [wpWith_val]; iintro #_ W H; iapply (fwd_val (.valSnd h) hwt hm) $$ W H
  | .var x => cases hwt with | var h => simp at h
  | .panic =>
    rw [wpStep_panic, wpWith_panic]; iintro #_ W H
    iapply (postFM_apply_fupd SimRtValTy.panic' trivial) $$ W H
  | .ub =>
    rw [wpStep_ub, wpWith_ub]; iintro #_ _ H; iexact H
  | .unop op hs =>
    cases hwt with
    | unop ha hop =>
      rw [wpStep_unop, wpWith_unop]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ ha hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, _⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        obtain ⟨w₁, hop₁, hw₁⟩ := UnOpHasType.eval_sound hop hT
        obtain ⟨w₂, hop₂, hw⟩ := evalUnOp_sim hv hop₁
        simp only [bindVal_val, hop₁, hop₂]
        iapply (postFM_apply_fupd (SimRtValTy.val' hw hw₁) (evalUnOp_magicRetValid hop₁)) $$ W H₂
  | .binop op hs₀ hs₁ =>
    cases hwt with
    | binop h₀ h₁ hop =>
      rw [wpStep_binop, wpWith_binop]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₀ hs₀ hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, _⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv₀ =>
        simp only [bindVal_val]
        iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hs₁ hm.2) $$ Hk [W] H₂
        iintro %r₁' %r₂' %hR' H₃
        obtain ⟨⟨hR', hT'⟩, _⟩ := hR'
        cases hR' with
        | panic =>
          simp only [bindVal_panic]
          iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₃
        | val hv₁ =>
          obtain ⟨w₁, hop₁, hw₁⟩ := BinOpHasType.eval_sound hop hT hT'
          obtain ⟨w₂, hop₂, hw⟩ := evalBinOp_sim hv₀ hv₁ hop₁
          simp only [bindVal_val, hop₁, hop₂]
          iapply (postFM_apply_fupd (SimRtValTy.val' hw hw₁)
            (evalBinOp_magicRetValid hop₁)) $$ W H₃
  | .pair hs₀ hs₁ =>
    cases hwt with
    | pair h₀ h₁ =>
      rw [wpStep_pair, wpWith_pair]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₀ hs₀ hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv₀ =>
        simp only [bindVal_val]
        iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hs₁ hm.2) $$ Hk [W] H₂
        iintro %r₁' %r₂' %hR' H₃
        obtain ⟨⟨hR', hT'⟩, hm₁⟩ := hR'
        cases hR' with
        | panic =>
          simp only [bindVal_panic]
          iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₃
        | val hv₁ =>
          simp only [bindVal_val]
          iapply (postFM_apply_fupd (SimRtValTy.val' (.pair hv₀ hv₁) (.pair hT hT'))
            ⟨hm₀, hm₁⟩) $$ W H₃
  | .fst hs =>
    cases hwt with
    | fst h =>
      rw [wpStep_fst, wpWith_fst]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        obtain ⟨a, b, rfl, ha, _⟩ := ValHasType.canonical_pair hT
        cases hv with
        | pair hva _ =>
          simp only [bindVal_val]
          iapply (postFM_apply_fupd (SimRtValTy.val' hva ha) hm₀.1) $$ W H₂
  | .snd hs =>
    cases hwt with
    | snd h =>
      rw [wpStep_snd, wpWith_snd]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        obtain ⟨a, b, rfl, _, hb⟩ := ValHasType.canonical_pair hT
        cases hv with
        | pair _ hvb =>
          simp only [bindVal_val]
          iapply (postFM_apply_fupd (SimRtValTy.val' hvb hb) hm₀.2) $$ W H₂
  | .inl hs =>
    cases hwt with
    | inl h =>
      rw [wpStep_inl, wpWith_inl]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (postFM_apply_fupd (SimRtValTy.val' (.inl hv) (.inl hT)) hm₀) $$ W H₂
  | .inr hs =>
    cases hwt with
    | inr h =>
      rw [wpStep_inr, wpWith_inr]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (postFM_apply_fupd (SimRtValTy.val' (.inr hv) (.inr hT)) hm₀) $$ W H₂
  | .matchSum (x₀ := x₀) (x₁ := x₁) hs hs₀ hs₁ =>
    cases hwt with
    | matchSum h h₀ h₁ =>
      rw [wpStep_matchSum, wpWith_matchSum]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        rcases ValHasType.canonical_sum hT with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
        · cases hv with
          | inl hva =>
            iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₀ ha)
              (SimExpr.subst_top x₀ hs₀ hva) (Expr.magicRetValid_subst hm.2.1 hm₀)) $$ Hk W H₂
        · cases hv with
          | inr hva =>
            iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₁ ha)
              (SimExpr.subst_top x₁ hs₁ hva) (Expr.magicRetValid_subst hm.2.2 hm₀)) $$ Hk W H₂
  | .ite hsc hst hse =>
    cases hwt with
    | ite hc ht he =>
      rw [wpStep_ite, wpWith_ite]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hc hsc hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, _⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        obtain ⟨b, rfl⟩ := ValHasType.canonical_bool hT
        cases hv
        cases b
        · iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ he hse hm.2.2) $$ Hk W H₂
        · iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ ht hst hm.2.1) $$ Hk W H₂
  | .letIn x hs₀ hs₁ =>
    cases hwt with
    | letIn h₁ h₂ =>
      rw [wpStep_letIn, wpWith_letIn]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hs₀ hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₂ hT)
          (SimExpr.subst_top x hs₁ hv) (Expr.magicRetValid_subst hm.2 hm₀)) $$ Hk W H₂
  | .lam x hb =>
    cases hwt with
    | lam hbody =>
      rw [wpStep_lam, wpWith_lam]
      iintro #_ W H
      iapply (postFM_apply_fupd (SimRtValTy.val' (.lam x hb) (.lam hbody)) hm) $$ W H
  | .app hsf hsa =>
    cases hwt with
    | app hef hea =>
      rw [wpStep_app, wpWith_app]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hef hsf hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        obtain ⟨x, body, rfl, hbody⟩ := ValHasType.canonical_fn hT
        cases hv with
        | lam _ hb =>
          iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hea hsa hm.2) $$ Hk [W] H₂
          iintro %r₁' %r₂' %hR' H₃
          obtain ⟨⟨hR', hT'⟩, hm₁⟩ := hR'
          cases hR' with
          | panic =>
            simp only [bindVal_panic]
            iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₃
          | val hva =>
            simp only [bindVal_val]
            iapply (contF_apply_fupd (HasType.subst hbody hT') (SimExpr.subst_top x hb hva)
              (Expr.magicRetValid_subst hm₀ hm₁)) $$ Hk W H₃
  | .call fn has =>
    cases hwt with
    | @call _ _ _ fd₁ hfind hargs =>
      rw [wpStep_call, wpWith_call]
      iintro #Hk W H
      iapply (wpStepArgs_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ _ _ hargs has hm) $$ Hk [W] H
      iintro %o₁ %o₂ %hO H₂
      obtain ⟨hO, hm_vs⟩ := hO
      rcases o₁ with _ | vs₁ <;> rcases o₂ with _ | vs₂ <;> simp only [SimArgsOut] at hO
      · iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      · obtain ⟨hvs, hts⟩ := hO
        obtain ⟨fd₂, hfind₂, hfd⟩ := hprog.findFun?_some hfind
        have hlen₁ : fd₁.params.length = vs₁.length := by
          have h1 := hts.length_eq
          simp only [List.length_map] at h1
          omega
        have hlen₂ : fd₂.params.length = vs₂.length := by
          rw [← hfd.params_eq, hlen₁, hvs.length_eq]
        have hbody_ty : HasType prog₁ []
            (fd₁.body.substMany ((fd₁.params.map Prod.fst).zip vs₁)) fd₁.retTy := by
          have hfd_wt : HasType prog₁ (fd₁.params ++ []) fd₁.body fd₁.retTy := by
            rw [List.append_nil]; exact hprog_wt fd₁ (Prog.findFun?_mem hfind)
          exact HasType.substMany hfd_wt hts
        have hbody_sim : SimExpr [] (fd₁.body.substMany ((fd₁.params.map Prod.fst).zip vs₁))
            (fd₂.body.substMany ((fd₂.params.map Prod.fst).zip vs₂)) := by
          have hlen_par : (fd₁.params.map Prod.fst).length = vs₁.length := by
            rw [List.length_map, hlen₁]
          have hsub := SimExpr.substMany hvs hlen_par hfd.body_sim
          rw [hfd.params_eq] at hsub ⊢
          exact hsub
        have hbody_hm : Expr.MagicRetValid hmagic.validRet
            (fd₁.body.substMany ((fd₁.params.map Prod.fst).zip vs₁)) :=
          Expr.magicRetValid_substMany (hmagic_prog fd₁ (Prog.findFun?_mem hfind))
            (fun p hp => hm_vs p.2 (List.of_mem_zip hp).2)
        dsimp only [argsPost]
        simp only [hfind, hfind₂, hlen₁, hlen₂, ↓reduceIte]
        iapply (contF_apply_fupd hbody_ty hbody_sim hbody_hm) $$ Hk W H₂
  | .magic op _ has =>
    cases hwt with
    | @magic _ _ τs _ _ hargs =>
      rw [wpStep_magic, wpWith_magic]
      iintro #Hk W H
      iapply (wpStepArgs_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ _ _ hargs has hm.2) $$ Hk [W] H
      iintro %o₁ %o₂ %hO H₂
      obtain ⟨hO, _⟩ := hO
      rcases o₁ with _ | vs₁ <;> rcases o₂ with _ | vs₂ <;> simp only [SimArgsOut] at hO
      · dsimp only [argsPost]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      · dsimp only [argsPost]
        imod H₂
        iapply (hmagic.fwd op E τs τ hm.1 hO Ψ₁ Ψ₂) $$ W H₂
  | .loop x hsi hsb =>
    cases hwt with
    | loop hinit hbody =>
      rw [wpStep_loop, wpWith_loop]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hinit hsi hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
      | val hv =>
        simp only [bindVal_val]
        iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst hbody hT)
          (SimExpr.subst_top x hsb hv) (Expr.magicRetValid_subst hm.2 hm₀)) $$ Hk [W] H₂
        iintro %r₁' %r₂' %hR' H₃
        obtain ⟨⟨hR', hT'⟩, hm'⟩ := hR'
        cases hR' with
        | panic =>
          simp only [bindVal_panic]
          iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₃
        | val hv' =>
          simp only [bindVal_val]
          rcases ValHasType.canonical_sum hT' with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
          · cases hv' with
            | inl hva =>
              iapply (contF_apply_fupd (HasType.loop (.val ha) hbody)
                (SimExpr.loop x (.val hva) hsb) ⟨hm', hm.2⟩) $$ Hk W H₃
          · cases hv' with
            | inr hva => iapply (postFM_apply_fupd (SimRtValTy.val' hva ha) hm') $$ W H₃
  | .redLetSimple x hc hs₂ hcan hb =>
    cases hwt with
    | letIn h₁ h₂ =>
      obtain ⟨v₁, hev, hT, hval⟩ := evalSimple_of_congr_simple hc hs₂ h₁
      have hmv₁ := Val.magicRetValid_of_evalSimple hm.1 hev
      rw [wpWith_letIn, wpWith_of_evalSimple MSpecs hev, bindVal_val, fupd_wpWith]
      exact wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst h₂ hT)
        (hb.of_congrExpr_subst_substSimpleExpr hcan (by intro _ hu; cases hu) (fun hf => hval hf))
        (Expr.magicRetValid_subst hm.2 hmv₁)
  | .redAppSimple x hb hc hs₂ hcan =>
    cases hwt with
    | app hef hea =>
      cases hef with
      | lam hbody =>
        obtain ⟨v₁, hev, hT, hval⟩ := evalSimple_of_congr_simple hc hs₂ hea
        have hmv₁ := Val.magicRetValid_of_evalSimple hm.2 hev
        rw [wpWith_app, wpWith_lam, bindVal_val, fupd_wpWith, wpWith_of_evalSimple MSpecs hev,
          bindVal_val, fupd_wpWith]
        exact wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst hbody hT)
          (hb.of_congrExpr_subst_substSimpleExpr hcan (by intro _ hu; cases hu)
            (fun hf => hval hf))
          (Expr.magicRetValid_subst hm.1 hmv₁)
  | .redAppToLet x hb ha =>
    cases hwt with
    | app hef hea =>
      cases hef with
      | lam hbody =>
        rw [wpWith_app, wpWith_lam, bindVal_val, fupd_wpWith, wpStep_letIn]
        iintro #Hk W H
        iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hea ha hm.2) $$ Hk [W] H
        iintro %r₁ %r₂ %hR H₂
        obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
        cases hR with
        | panic =>
          simp only [bindVal_panic]
          iapply (postFM_apply SimRtValTy.panic' trivial) $$ W H₂
        | val hv =>
          simp only [bindVal_val]
          iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ (HasType.subst hbody hT)
            (hb.subst x hv).toSimExpr (Expr.magicRetValid_subst hm.1 hm₀)) $$ Hk W H₂
  | .redAppId x ha =>
    cases hwt with
    | app hef hea =>
      cases hef with
      | lam hbody =>
        cases hbody with
        | var hlook =>
          simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
          subst hlook
          rw [wpWith_app, wpWith_lam, bindVal_val, fupd_wpWith]
          simp only [subst_var_same, wpWith_val, wpWith_bindVal_fupd_eta]
          exact wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hea ha hm.2
  | .redLetId x ha =>
    cases hwt with
    | letIn h₁ h₂ =>
      cases h₂ with
      | var hlook =>
        simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
        subst hlook
        rw [wpWith_letIn]
        simp only [subst_var_same, wpWith_val, wpWith_bindVal_fupd_eta]
        exact wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ ha hm.1
  | .redFstPair hc₀ hc₁ hs₁ =>
    cases hwt with
    | fst h =>
      cases h with
      | pair h₀ h₁ =>
        obtain ⟨w, hev, _, _⟩ := evalSimple_of_congr_simple hc₁ hs₁ h₁
        rw [wpWith_fst, wpWith_pair]
        simp only [wpWith_of_evalSimple MSpecs hev, bindVal_val, fupd_idem_eq,
          wpWith_bindVal_bindVal_fupd_eta]
        exact wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₀ hc₀.toSimExpr hm.1
  | .redSndPair hc₀ hc₁ hs₀ =>
    cases hwt with
    | snd h =>
      cases h with
      | pair h₀ h₁ =>
        obtain ⟨w, hev, _, _⟩ := evalSimple_of_congr_simple hc₀ hs₀ h₀
        rw [wpWith_snd, wpWith_pair, wpWith_of_evalSimple MSpecs hev, bindVal_val, fupd_wpWith]
        simp only [bindVal_val, fupd_idem_eq, wpWith_bindVal_bindVal_fupd_eta]
        exact wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h₁ hc₁.toSimExpr hm.2
  | .redFstValPair hv₀ hv₁ =>
    cases hwt with
    | fst h =>
      cases h with
      | val hv =>
        cases hv with
        | pair ht₀ ht₁ =>
          rw [wpWith_fst_val, wpStep_val]
          iintro #_ W H
          iapply (postFM_apply_fupd (SimRtValTy.val' hv₀ ht₀) hm.1) $$ W H
  | .redSndValPair hv₀ hv₁ =>
    cases hwt with
    | snd h =>
      cases h with
      | val hv =>
        cases hv with
        | pair ht₀ ht₁ =>
          rw [wpWith_snd_val, wpStep_val]
          iintro #_ W H
          iapply (postFM_apply_fupd (SimRtValTy.val' hv₁ ht₁) hm.2) $$ W H
termination_by 2 * e₁.numNodes
decreasing_by
  all_goals
    simp_wf
    (try simp only [Expr.numNodes_subst])
    simp only [Expr.numNodes] at *
    omega

/-- **Forward one-step structural simulation of argument lists.** -/
theorem wpStepArgs_fwd {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁) {k₂ : Cont GF}
    (as₁ as₂ : List Expr) (τs : List Ty) (Ψ₁ Ψ₂ : Post GF) (K₁ K₂ : List Val → IProp GF)
    (hwt : ArgsHaveType prog₁ [] as₁ τs) (hsim : SimArgs [] as₁ as₂)
    (hm : Expr.MagicRetValidList hmagic.validRet as₁) :
    ⊢ □ ContF MSpecs E prog₁ hmagic.validRet k₂ -∗
        ArgsPostF prog₁ hmagic.validRet τs Ψ₁ Ψ₂ K₁ K₂ -∗ wpArgsWith MSpecs E prog₁ as₁ Ψ₁ K₁ -∗
      wpStepArgs MSpecs E prog₂ k₂ as₂ Ψ₂ K₂ := by
  match hsim with
  | .nil =>
    cases hwt with
    | nil =>
      rw [wpArgsWith_nil, wpStepArgs_nil]
      iintro #_ W H
      iapply (argsPostF_apply_fupd (o₁ := some []) (o₂ := some []) ⟨.nil, .nil⟩
        (by simp [OptValsMagicRetValid])) $$ W H
  | .cons (e₁ := e) hs hss =>
    cases hwt with
    | cons h hs' =>
      have hpos := e.numNodes_pos
      rw [wpArgsWith_cons, wpStepArgs_cons]
      iintro #Hk W H
      iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ h hs hm.1) $$ Hk [W] H
      iintro %r₁ %r₂ %hR H₂
      obtain ⟨⟨hR, hT⟩, hm₀⟩ := hR
      cases hR with
      | panic =>
        simp only [bindVal_panic]
        iapply (argsPostF_apply (o₁ := none) (o₂ := none) trivial trivial) $$ W H₂
      | @val v₁ v₂ hv =>
        simp only [bindVal_val]
        iapply (wpStepArgs_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ _ _ hs' hss
          hm.2) $$ Hk [W] H₂
        iintro %o₁ %o₂ %hO H₃
        obtain ⟨hO, hm_tl⟩ := hO
        rcases o₁ with _ | vs₁ <;> rcases o₂ with _ | vs₂ <;> simp only [SimArgsOut] at hO
        · iapply (argsPostF_apply (o₁ := none) (o₂ := none) trivial trivial) $$ W H₃
        · have hm_cons : OptValsMagicRetValid hmagic.validRet (some (v₁ :: vs₁)) := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hm₀
            · exact hm_tl w hw'
          iapply (argsPostF_apply (o₁ := some (v₁ :: vs₁)) (o₂ := some (v₂ :: vs₂))
            ⟨.cons hv hO.1, .cons hT hO.2⟩ hm_cons) $$ W H₃
termination_by 2 * Expr.numNodesList as₁ + 1
decreasing_by
  all_goals
    simp_wf
    simp only [Expr.numNodesList] at *
    omega
end

end Forward

/-! ### One-Step `wp` Simulation (Coinduction) -/

section OneStep

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

/-- **Forward one-step `wpWith` simulation**: `wpWith` of the source, with a postcondition that
    holds for all simulated results, implies `wpWith` of the simulated term. -/
theorem wpWith_of_simExpr {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁ := by simp)
    {e₁ e₂ : Expr} {τ : Ty}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e₁ := by simp) (Φ : Post GF) :
    wpWith MSpecs E prog₁ e₁
        (fun r₁ => iprop(∀ (r₂ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂), Φ r₂)) ⊢
      wpWith MSpecs E prog₂ e₂ Φ := by
  let ι := { a : Expr × Expr × Ty × Post GF //
    HasType prog₁ [] a.1 a.2.2.1 ∧ SimExpr [] a.1 a.2.1 ∧
      Expr.MagicRetValid hmagic.validRet a.1 }
  iintro H
  ihave Hcoind : (∀ i : ι,
      wpWith MSpecs E prog₁ i.1.1 (fun r₁ =>
        iprop(∀ (r₂ : RtVal) (_ : SimRtValTy prog₁ i.1.2.2.1 r₁ r₂ ∧
          RtVal.MagicRetValid hmagic.validRet r₁), i.1.2.2.2 r₂)) -∗
        wpWith MSpecs E prog₂ i.1.2.1 i.1.2.2.2) $$ []
  · iapply wpWith_coind_indexed (MSpecs := MSpecs) (E := E) (prog := prog₂) (ι := ι)
      (target := fun i => i.1.2.1)
      (Pre := fun i => wpWith MSpecs E prog₁ i.1.1 (fun r₁ =>
        iprop(∀ (r₂ : RtVal) (_ : SimRtValTy prog₁ i.1.2.2.1 r₁ r₂ ∧
          RtVal.MagicRetValid hmagic.validRet r₁), i.1.2.2.2 r₂)))
      (PostSpec := fun i => i.1.2.2.2)
    iintro !> %rec_k %_ #_ #Hrec %i HPre
    rcases i with ⟨⟨a₁, a₂, σ, Φ'⟩, hwt', hsim', hm'⟩
    iapply (wpStep_fwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hwt' hsim' hm') $$ [] [] HPre
    · iintro !> %b₁ %b₂ %σ' %h %Ψ₁ %Ψ₂ W Hwp
      iapply Hrec $$ %(⟨(b₁, b₂, σ', Ψ₂), h⟩ : ι) %Ψ₂ [W Hwp] []
      · iapply wpWith_wand $$ [W] Hwp
        iintro %r₁ H₁ %r₂ %hR
        iapply W $$ %r₁ %r₂ %hR H₁
      · iintro %_
        iapply fupd_intro_wand
    · iintro %r₁ %r₂ %hR H₁
      iapply H₁ $$ %r₂ %hR
  iapply Hcoind $$ %(⟨(e₁, e₂, τ, Φ), hwt, hsim, hmagic_e⟩ : ι) [H]
  iapply wpWith_wand $$ [] H
  iintro %r₁ H %r₂ %hR
  iapply H $$ %r₂ %hR.1

theorem wp_of_simExpr {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂) {e₁ e₂ : Expr} {τ : Ty}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂) (Φ : Post GF) :
    wp E prog₁ e₁ (fun r₁ => iprop(∀ (r₂ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂), Φ r₂)) ⊢
      wp E prog₂ e₂ Φ :=
  wpWith_of_simExpr hprog_wt hprog (MagicSpecs.SimCompatible.empty prog₁)
    (fun fd _ => fd.body.magicRetValid_top) hwt hsim e₁.magicRetValid_top Φ

/-- **Backward one-step `wpWith` simulation**: `wpWith` of the simulated term, with a
    postcondition that transfers to all simulated typed source results, implies `wpWith` of the
    source. -/
theorem wpWith_of_simExpr_symm {MSpecs : MagicSpecs GF} {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁ := by simp)
    {e₁ e₂ : Expr} {τ : Ty}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e₁ := by simp) (Φ : Post GF) :
    wpWith MSpecs E prog₂ e₂
        (fun r₂ => iprop(∀ (r₁ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂), Φ r₁)) ⊢
      wpWith MSpecs E prog₁ e₁ Φ := by
  let ι := { a : Expr × Expr × Ty × Post GF //
    HasType prog₁ [] a.1 a.2.2.1 ∧ SimExpr [] a.1 a.2.1 ∧
      Expr.MagicRetValid hmagic.validRet a.1 }
  iintro H
  ihave Hcoind : (∀ i : ι,
      wpWith MSpecs E prog₂ i.1.2.1 (fun r₂ =>
        iprop(∀ (r₁ : RtVal) (_ : SimRtValTy prog₁ i.1.2.2.1 r₁ r₂ ∧
          RtVal.MagicRetValid hmagic.validRet r₁), i.1.2.2.2 r₁)) -∗
        wpWith MSpecs E prog₁ i.1.1 i.1.2.2.2) $$ []
  · iapply wpWith_coind_indexed (MSpecs := MSpecs) (E := E) (prog := prog₁) (ι := ι)
      (target := fun i => i.1.1)
      (Pre := fun i => wpWith MSpecs E prog₂ i.1.2.1 (fun r₂ =>
        iprop(∀ (r₁ : RtVal) (_ : SimRtValTy prog₁ i.1.2.2.1 r₁ r₂ ∧
          RtVal.MagicRetValid hmagic.validRet r₁), i.1.2.2.2 r₁)))
      (PostSpec := fun i => i.1.2.2.2)
    iintro !> %rec_k %_ #_ #Hrec %i HPre
    rcases i with ⟨⟨a₁, a₂, σ, Φ'⟩, hwt', hsim', hm'⟩
    iapply (wpStep_bwd hprog_wt hprog hmagic hmagic_prog _ _ _ _ _ hwt' hsim' hm') $$ [] [] HPre
    · iintro !> %b₁ %b₂ %σ' %h %Ψ₁ %Ψ₂ W Hwp
      iapply Hrec $$ %(⟨(b₁, b₂, σ', Ψ₁), h⟩ : ι) %Ψ₁ [W Hwp] []
      · iapply wpWith_wand $$ [W] Hwp
        iintro %r₂ H₂ %r₁ %hR
        iapply W $$ %r₁ %r₂ %hR H₂
      · iintro %_
        iapply fupd_intro_wand
    · iintro %r₁ %r₂ %hR H₂
      iapply H₂ $$ %r₁ %hR
  iapply Hcoind $$ %(⟨(e₁, e₂, τ, Φ), hwt, hsim, hmagic_e⟩ : ι) [H]
  iapply wpWith_wand $$ [] H
  iintro %r₂ H %r₁ %hR
  iapply H $$ %r₁ %hR.1

theorem wp_of_simExpr_symm {prog₁ prog₂ : Prog}
    (hprog_wt : ProgWellTyped prog₁) (hprog : SimProg prog₁ prog₂) {e₁ e₂ : Expr} {τ : Ty}
    (hwt : HasType prog₁ [] e₁ τ) (hsim : SimExpr [] e₁ e₂) (Φ : Post GF) :
    wp E prog₂ e₂ (fun r₂ => iprop(∀ (r₁ : RtVal) (_ : SimRtValTy prog₁ τ r₁ r₂), Φ r₁)) ⊢
      wp E prog₁ e₁ Φ :=
  wpWith_of_simExpr_symm hprog_wt hprog (MagicSpecs.SimCompatible.empty prog₁)
    (fun fd _ => fd.body.magicRetValid_top) hwt hsim e₁.magicRetValid_top Φ

end OneStep

/-! ### Multi-Step `wp` Simulation and Top-Level Simplifier Correctness -/

section MultiStep

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

/-- Forward `k`-step `wpWith` simulation along a simplification chain. -/
theorem wpWith_of_simExprN {MSpecs : MagicSpecs GF} {k : Nat} {prog₁ prog₂ : Prog}
    {e₁ e₂ : Expr} {τ : Ty}
    (hprog : SimFunDeclListN k prog₁ prog₂) (hsim : SimExprN [] k e₁ e₂)
    (hprog_wt : ProgWellTyped prog₁) (hwt : HasType prog₁ [] e₁ τ)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁ := by simp)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e₁ := by simp) (Φ : Post GF) :
    wpWith MSpecs E prog₁ e₁ (fun r₁ => iprop(∀ (r₂ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₂)) ⊢
      wpWith MSpecs E prog₂ e₂ Φ := by
  induction k generalizing prog₁ e₁ with
  | zero =>
    cases hprog; cases hsim
    refine wpWith_mono fun r => ?_
    iintro H
    iapply H $$ %r %(SimRtValStar.refl r)
  | succ k ih =>
    cases hprog with
    | step hp hp' =>
      cases hsim with
      | step hs ht hm hs' =>
        have hsp := simProg_of_forall₂ hp
        refine .trans ?_ (ih hp' hs' (progWellTyped_of_forall₂ hp hprog_wt)
          ((ht _ _ _ hwt).of_simProg hsp) (hmagic.of_simProg hsp)
          (Prog.magicRetValid_of_forall₂ hp hmagic_prog) (hm hmagic.validRet hmagic_e))
        refine .trans (wpWith_mono fun r₁ => ?_)
          (wpWith_of_simExpr hprog_wt hsp hmagic hmagic_prog hwt hs hmagic_e _)
        iintro H %r_mid %hR %r₂ %hR'
        iapply H $$ %r₂ %(SimRtValStar.step hR.1 hR')

theorem wp_of_simExprN {k : Nat} {prog₁ prog₂ : Prog}
    {e₁ e₂ : Expr} {τ : Ty}
    (hprog : SimFunDeclListN k prog₁ prog₂) (hsim : SimExprN [] k e₁ e₂)
    (hprog_wt : ProgWellTyped prog₁) (hwt : HasType prog₁ [] e₁ τ) (Φ : Post GF) :
    wp E prog₁ e₁ (fun r₁ => iprop(∀ (r₂ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₂)) ⊢
      wp E prog₂ e₂ Φ :=
  wpWith_of_simExprN hprog hsim hprog_wt hwt (MagicSpecs.SimCompatible.empty prog₁)
    (fun fd _ => fd.body.magicRetValid_top) e₁.magicRetValid_top Φ

/-- Backward `k`-step `wpWith` simulation along a simplification chain. -/
theorem wpWith_of_simExprN_symm {MSpecs : MagicSpecs GF} {k : Nat} {prog₁ prog₂ : Prog}
    {e₁ e₂ : Expr} {τ : Ty}
    (hprog : SimFunDeclListN k prog₁ prog₂) (hsim : SimExprN [] k e₁ e₂)
    (hprog_wt : ProgWellTyped prog₁) (hwt : HasType prog₁ [] e₁ τ)
    (hmagic : MSpecs.SimCompatible prog₁)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog₁ := by simp)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e₁ := by simp) (Φ : Post GF) :
    wpWith MSpecs E prog₂ e₂ (fun r₂ => iprop(∀ (r₁ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₁)) ⊢
      wpWith MSpecs E prog₁ e₁ Φ := by
  induction k generalizing prog₁ e₁ Φ with
  | zero =>
    cases hprog; cases hsim
    refine wpWith_mono fun r => ?_
    iintro H
    iapply H $$ %r %(SimRtValStar.refl r)
  | succ k ih =>
    cases hprog with
    | step hp hp' =>
      cases hsim with
      | step hs ht hm hs' =>
        have hsp := simProg_of_forall₂ hp
        refine .trans ?_ (wpWith_of_simExpr_symm hprog_wt hsp hmagic hmagic_prog hwt hs hmagic_e Φ)
        refine .trans (wpWith_mono fun r₃ => ?_)
          (ih hp' hs' (progWellTyped_of_forall₂ hp hprog_wt)
            ((ht _ _ _ hwt).of_simProg hsp) (hmagic.of_simProg hsp)
            (Prog.magicRetValid_of_forall₂ hp hmagic_prog) (hm hmagic.validRet hmagic_e) _)
        iintro H %r_mid %hR' %r₁ %hR
        iapply H $$ %r₁ %(SimRtValStar.step hR.1 hR')

theorem wp_of_simExprN_symm {k : Nat} {prog₁ prog₂ : Prog}
    {e₁ e₂ : Expr} {τ : Ty}
    (hprog : SimFunDeclListN k prog₁ prog₂) (hsim : SimExprN [] k e₁ e₂)
    (hprog_wt : ProgWellTyped prog₁) (hwt : HasType prog₁ [] e₁ τ) (Φ : Post GF) :
    wp E prog₂ e₂ (fun r₂ => iprop(∀ (r₁ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₁)) ⊢
      wp E prog₁ e₁ Φ :=
  wpWith_of_simExprN_symm hprog hsim hprog_wt hwt (MagicSpecs.SimCompatible.empty prog₁)
    (fun fd _ => fd.body.magicRetValid_top) e₁.magicRetValid_top Φ

/-- **Simplifier completeness w.r.t. `wpWith`**: for a well-typed program, compatible
    `MagicSpecs`, and a closed well-typed expression, `wpWith` of the source implies `wpWith` of
    the simplified expression in the simplified program. -/
theorem wpWith_simplify {MSpecs : MagicSpecs GF} {prog : Prog} (hprog : ProgWellTyped prog)
    {e : Expr} {τ : Ty} (hwt : HasType prog [] e τ)
    (hmagic : MSpecs.SimCompatible prog)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog := by simp)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e := by simp) (Φ : Post GF) :
    wpWith MSpecs E prog e (fun r₁ => iprop(∀ (r₂ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₂)) ⊢
      wpWith MSpecs E (simplifyProg prog) (simplify e) Φ := by
  obtain ⟨kp, hkp⟩ := simFunDeclListN_simplifyProg prog
  obtain ⟨ke, hke⟩ := simExprN_simplify (bound := []) e
  exact wpWith_of_simExprN (hkp.mono (Nat.le_max_left kp ke))
    (hke.mono (Nat.le_max_right kp ke)) hprog hwt hmagic hmagic_prog hmagic_e Φ

/-- **Simplifier completeness w.r.t. `wp`**: for a well-typed program and a closed well-typed
    expression, `wp` of the source (with a postcondition holding for all simulated results)
    implies `wp` of the simplified expression in the simplified program. -/
theorem wp_simplify {prog : Prog} (hprog : ProgWellTyped prog)
    {e : Expr} {τ : Ty} (hwt : HasType prog [] e τ) (Φ : Post GF) :
    wp E prog e (fun r₁ => iprop(∀ (r₂ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₂)) ⊢
      wp E (simplifyProg prog) (simplify e) Φ :=
  wpWith_simplify hprog hwt (MagicSpecs.SimCompatible.empty prog)
    (fun fd _ => fd.body.magicRetValid_top) e.magicRetValid_top Φ

/-- **Simplifier soundness w.r.t. `wpWith`**: for a well-typed program, compatible `MagicSpecs`,
    and a closed well-typed expression, `wpWith` of the simplified expression in the simplified
    program implies `wpWith` of the source. -/
theorem wpWith_simplify_symm {MSpecs : MagicSpecs GF} {prog : Prog}
    (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (hwt : HasType prog [] e τ) (hmagic : MSpecs.SimCompatible prog)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog := by simp)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e := by simp) (Φ : Post GF) :
    wpWith MSpecs E (simplifyProg prog) (simplify e)
        (fun r₂ => iprop(∀ (r₁ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₁)) ⊢
      wpWith MSpecs E prog e Φ := by
  obtain ⟨kp, hkp⟩ := simFunDeclListN_simplifyProg prog
  obtain ⟨ke, hke⟩ := simExprN_simplify (bound := []) e
  exact wpWith_of_simExprN_symm (hkp.mono (Nat.le_max_left kp ke))
    (hke.mono (Nat.le_max_right kp ke)) hprog hwt hmagic hmagic_prog hmagic_e Φ

/-- **Simplifier soundness w.r.t. `wp`**: for a well-typed program and a closed well-typed
    expression, `wp` of the simplified expression in the simplified program (with a
    postcondition transferring to all simulated source results) implies `wp` of the source. -/
theorem wp_simplify_symm {prog : Prog}
    (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (hwt : HasType prog [] e τ) (Φ : Post GF) :
    wp E (simplifyProg prog) (simplify e)
        (fun r₂ => iprop(∀ (r₁ : RtVal) (_ : SimRtValStar r₁ r₂), Φ r₁)) ⊢
      wp E prog e Φ :=
  wpWith_simplify_symm hprog hwt (MagicSpecs.SimCompatible.empty prog)
    (fun fd _ => fd.body.magicRetValid_top) e.magicRetValid_top Φ

/-- For postconditions invariant under simulated results (e.g. pure predicates on panics or on
    first-order values), simplification preserves `wpWith` under compatible `MagicSpecs`. -/
theorem wpWith_simplify_bientails {MSpecs : MagicSpecs GF} {prog : Prog}
    (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (hwt : HasType prog [] e τ) (hmagic : MSpecs.SimCompatible prog)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog := by simp)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e := by simp) (Φ : Post GF)
    (hΦ : ∀ r₁ r₂, SimRtValStar r₁ r₂ → Φ r₁ = Φ r₂) :
    wpWith MSpecs E prog e Φ ⊣⊢ wpWith MSpecs E (simplifyProg prog) (simplify e) Φ := by
  constructor
  · refine .trans (wpWith_mono fun r₁ => ?_)
      (wpWith_simplify hprog hwt hmagic hmagic_prog hmagic_e Φ)
    iintro H %r₂ %h
    rw [← hΦ r₁ r₂ h]
    iexact H
  · refine .trans (wpWith_mono fun r₂ => ?_)
      (wpWith_simplify_symm hprog hwt hmagic hmagic_prog hmagic_e Φ)
    iintro H %r₁ %h
    rw [hΦ r₁ r₂ h]
    iexact H

/-- For postconditions invariant under simulated results (e.g. pure predicates on panics or on
    first-order values), simplification preserves `wp` exactly. -/
theorem wp_simplify_bientails {prog : Prog}
    (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (hwt : HasType prog [] e τ) (Φ : Post GF)
    (hΦ : ∀ r₁ r₂, SimRtValStar r₁ r₂ → Φ r₁ = Φ r₂) :
    wp E prog e Φ ⊣⊢ wp E (simplifyProg prog) (simplify e) Φ :=
  wpWith_simplify_bientails hprog hwt (MagicSpecs.SimCompatible.empty prog)
    (fun fd _ => fd.body.magicRetValid_top) e.magicRetValid_top Φ hΦ

/-- Pure-postcondition soundness for `wpWith`: a specification with pure postcondition `φ` of the
    simplified expression yields one of the source, with `φ` transported along simulation. -/
theorem wpWith_simplify_symm_pure {MSpecs : MagicSpecs GF} {prog : Prog}
    (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (hwt : HasType prog [] e τ) (hmagic : MSpecs.SimCompatible prog)
    (hmagic_prog : Prog.MagicRetValid hmagic.validRet prog := by simp)
    (hmagic_e : Expr.MagicRetValid hmagic.validRet e := by simp) (φ : RtVal → Prop) :
    wpWith MSpecs (GF := GF) E (simplifyProg prog) (simplify e) (fun r => iprop(⌜φ r⌝)) ⊢
      wpWith MSpecs E prog e (fun r₁ => iprop(⌜∃ r₂, SimRtValStar r₁ r₂ ∧ φ r₂⌝)) := by
  refine .trans (wpWith_mono fun r₂ => ?_)
    (wpWith_simplify_symm hprog hwt hmagic hmagic_prog hmagic_e _)
  iintro %h %r₁ %hs
  ipureintro
  exact ⟨r₂, hs, h⟩

/-- Pure-postcondition soundness: a `wp` specification with pure postcondition `φ` of the
    simplified expression yields one of the source, with `φ` transported along simulation. -/
theorem wp_simplify_symm_pure {prog : Prog}
    (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (hwt : HasType prog [] e τ) (φ : RtVal → Prop) :
    wp (GF := GF) E (simplifyProg prog) (simplify e) (fun r => iprop(⌜φ r⌝)) ⊢
      wp E prog e (fun r₁ => iprop(⌜∃ r₂, SimRtValStar r₁ r₂ ∧ φ r₂⌝)) :=
  wpWith_simplify_symm_pure hprog hwt (MagicSpecs.SimCompatible.empty prog)
    (fun fd _ => fd.body.magicRetValid_top) e.magicRetValid_top φ

end MultiStep

end WpSimulation

end LeanDev.HLLC
