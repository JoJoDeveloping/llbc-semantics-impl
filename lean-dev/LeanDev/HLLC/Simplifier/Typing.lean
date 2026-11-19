import LeanDev.HLLC.Simplifier
import LeanDev.HLLC.Typing

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName)

/-! ## Unused-Variable Helpers for `substSimpleExpr` and `HasType` -/

mutual
theorem Expr.substSimpleExpr_of_hasVar_false {x : Var} {s e : Expr}
    (h : e.hasVar x = false) :
    e.substSimpleExpr x s = e := by
  match e with
  | .val _ => simp [substSimpleExpr]
  | .var z =>
    simp only [hasVar] at h
    simp [substSimpleExpr, h]
  | .unop op e =>
    simp only [hasVar] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h]
  | .binop op e₀ e₁ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h.1, substSimpleExpr_of_hasVar_false h.2]
  | .pair e₀ e₁ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h.1, substSimpleExpr_of_hasVar_false h.2]
  | .fst e =>
    simp only [hasVar] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h]
  | .snd e =>
    simp only [hasVar] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h]
  | .inl e =>
    simp only [hasVar] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h]
  | .inr e =>
    simp only [hasVar] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h]
  | .matchSum e x₀ e₀ x₁ e₁ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨he, h₀⟩, h₁⟩ := h
    simp only [substSimpleExpr, substSimpleExpr_of_hasVar_false he]
    congr 1
    · split
      · rfl
      · rename_i hx₀
        have hx₀' : (x₀ != x) = true := by simpa [bne] using hx₀
        simp only [hx₀', Bool.true_and] at h₀
        exact substSimpleExpr_of_hasVar_false h₀
    · split
      · rfl
      · rename_i hx₁
        have hx₁' : (x₁ != x) = true := by simpa [bne] using hx₁
        simp only [hx₁', Bool.true_and] at h₁
        exact substSimpleExpr_of_hasVar_false h₁
  | .ite ec et ee =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false hc,
      substSimpleExpr_of_hasVar_false ht, substSimpleExpr_of_hasVar_false he]
  | .letIn z e₁ e₂ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    simp only [substSimpleExpr, substSimpleExpr_of_hasVar_false h₁]
    congr 1
    split
    · rfl
    · rename_i hz
      have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h₂
      exact substSimpleExpr_of_hasVar_false h₂
  | .lam z body =>
    simp only [hasVar] at h
    simp only [substSimpleExpr]
    congr 1
    split
    · rfl
    · rename_i hz
      have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h
      exact substSimpleExpr_of_hasVar_false h
  | .app ef ea =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [substSimpleExpr, substSimpleExpr_of_hasVar_false h.1, substSimpleExpr_of_hasVar_false h.2]
  | .call fn args =>
    simp only [hasVar] at h
    simp only [substSimpleExpr, substSimpleExprList_of_hasVarList_false h]
  | .magic op retTy args =>
    simp only [hasVar] at h
    simp only [substSimpleExpr, substSimpleExprList_of_hasVarList_false h]
  | .loop e_init x_acc e_body =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨hi, hb⟩ := h
    simp only [substSimpleExpr, substSimpleExpr_of_hasVar_false hi]
    congr 1
    split
    · rfl
    · rename_i hx
      have hx' : (x_acc != x) = true := by simpa [bne] using hx
      simp only [hx', Bool.true_and] at hb
      exact substSimpleExpr_of_hasVar_false hb
  | .panic | .ub => simp [substSimpleExpr]

theorem Expr.substSimpleExprList_of_hasVarList_false {x : Var} {s : Expr} {es : List Expr}
    (h : Expr.hasVarList x es = false) :
    Expr.substSimpleExprList es x s = es := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [hasVarList, Bool.or_eq_false_iff] at h
    simp only [substSimpleExprList, substSimpleExpr_of_hasVar_false h.1,
      substSimpleExprList_of_hasVarList_false h.2]
end

theorem HasType.weaken_shadow {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ' τ_x : Ty}
    {e : Expr} {τ : Ty}
    (he : HasType prog ((x, τ') :: (Γ₁ ++ Γ₂)) e τ) :
    HasType prog ((x, τ') :: (Γ₁ ++ (x, τ_x) :: Γ₂)) e τ :=
  HasType.congr_ctx he (fun z => (TyEnv.lookup?_shadow x τ' τ_x z).symm)

mutual
theorem HasType.strengthen_hasVar_false {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty}
    {e : Expr} {τ : Ty}
    (he : HasType prog (Γ₁ ++ (x, τ_x) :: Γ₂) e τ)
    (h : e.hasVar x = false) :
    HasType prog (Γ₁ ++ Γ₂) e τ := by
  match he with
  | .val hv => exact .val hv
  | .var (x := z) hlook =>
    simp only [Expr.hasVar] at h
    have hne : z ≠ x := by rintro rfl; simp at h
    apply HasType.var
    rw [← TyEnv.lookup?_middle_ne hne]
    exact hlook
  | .unop he hop =>
    simp only [Expr.hasVar] at h
    exact .unop (HasType.strengthen_hasVar_false he h) hop
  | .binop he₀ he₁ hop =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    exact .binop (HasType.strengthen_hasVar_false he₀ h.1) (HasType.strengthen_hasVar_false he₁ h.2) hop
  | .pair he₀ he₁ =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    exact .pair (HasType.strengthen_hasVar_false he₀ h.1) (HasType.strengthen_hasVar_false he₁ h.2)
  | .fst he =>
    simp only [Expr.hasVar] at h
    exact .fst (HasType.strengthen_hasVar_false he h)
  | .snd he =>
    simp only [Expr.hasVar] at h
    exact .snd (HasType.strengthen_hasVar_false he h)
  | .inl he =>
    simp only [Expr.hasVar] at h
    exact .inl (HasType.strengthen_hasVar_false he h)
  | .inr he =>
    simp only [Expr.hasVar] at h
    exact .inr (HasType.strengthen_hasVar_false he h)
  | .matchSum (x₀ := x₀) (x₁ := x₁) (τ₀ := τ₀) (τ₁ := τ₁) he he₀ he₁ =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨h_e, h₀⟩, h₁⟩ := h
    apply HasType.matchSum (HasType.strengthen_hasVar_false he h_e)
    · by_cases hx₀ : x₀ == x
      · have heq := eq_of_beq hx₀; subst heq; exact HasType.subst_shadow he₀
      · have hx₀' : (x₀ != x) = true := by simpa [bne] using hx₀
        simp only [hx₀', Bool.true_and] at h₀
        exact HasType.strengthen_hasVar_false (Γ₁ := (x₀, τ₀) :: Γ₁) he₀ h₀
    · by_cases hx₁ : x₁ == x
      · have heq := eq_of_beq hx₁; subst heq; exact HasType.subst_shadow he₁
      · have hx₁' : (x₁ != x) = true := by simpa [bne] using hx₁
        simp only [hx₁', Bool.true_and] at h₁
        exact HasType.strengthen_hasVar_false (Γ₁ := (x₁, τ₁) :: Γ₁) he₁ h₁
  | .ite hc ht he =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨h_c, h_t⟩, h_e⟩ := h
    exact .ite (HasType.strengthen_hasVar_false hc h_c)
      (HasType.strengthen_hasVar_false ht h_t) (HasType.strengthen_hasVar_false he h_e)
  | .letIn (x := z) (τ₁ := τ₁) he₁ he₂ =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    apply HasType.letIn (HasType.strengthen_hasVar_false he₁ h₁)
    by_cases hz : z == x
    · have heq := eq_of_beq hz; subst heq; exact HasType.subst_shadow he₂
    · have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h₂
      exact HasType.strengthen_hasVar_false (Γ₁ := (z, τ₁) :: Γ₁) he₂ h₂
  | .lam (x := z) (τ_arg := τ_arg) hbody =>
    simp only [Expr.hasVar] at h
    apply HasType.lam
    by_cases hz : z == x
    · have heq := eq_of_beq hz; subst heq; exact HasType.subst_shadow hbody
    · have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h
      exact HasType.strengthen_hasVar_false (Γ₁ := (z, τ_arg) :: Γ₁) hbody h
  | .app hef hea =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    exact .app (HasType.strengthen_hasVar_false hef h.1) (HasType.strengthen_hasVar_false hea h.2)
  | .call hfind hargs =>
    simp only [Expr.hasVar] at h
    exact .call hfind (ArgsHaveType.strengthen_hasVar_false hargs h)
  | .magic hargs =>
    simp only [Expr.hasVar] at h
    exact .magic (ArgsHaveType.strengthen_hasVar_false hargs h)
  | .loop (x_acc := z) (τ_acc := τ_acc) hinit hbody =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨hi, hb⟩ := h
    apply HasType.loop (HasType.strengthen_hasVar_false hinit hi)
    by_cases hz : z == x
    · have heq := eq_of_beq hz; subst heq; exact HasType.subst_shadow hbody
    · have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at hb
      exact HasType.strengthen_hasVar_false (Γ₁ := (z, τ_acc) :: Γ₁) hbody hb
  | .panic => exact .panic
  | .ub => exact .ub

theorem ArgsHaveType.strengthen_hasVar_false {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty}
    {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog (Γ₁ ++ (x, τ_x) :: Γ₂) es τs)
    (h : Expr.hasVarList x es = false) :
    ArgsHaveType prog (Γ₁ ++ Γ₂) es τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    simp only [Expr.hasVarList, Bool.or_eq_false_iff] at h
    exact .cons (HasType.strengthen_hasVar_false he h.1) (ArgsHaveType.strengthen_hasVar_false hes h.2)
end

mutual
theorem HasType.weaken_hasVar_false {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty}
    {e : Expr} {τ : Ty}
    (he : HasType prog (Γ₁ ++ Γ₂) e τ)
    (h : e.hasVar x = false) :
    HasType prog (Γ₁ ++ (x, τ_x) :: Γ₂) e τ := by
  match he with
  | .val hv => exact .val hv
  | .var (x := z) hlook =>
    simp only [Expr.hasVar] at h
    have hne : z ≠ x := by rintro rfl; simp at h
    apply HasType.var
    rw [TyEnv.lookup?_middle_ne hne]
    exact hlook
  | .unop he hop =>
    simp only [Expr.hasVar] at h
    exact .unop (HasType.weaken_hasVar_false he h) hop
  | .binop he₀ he₁ hop =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    exact .binop (HasType.weaken_hasVar_false he₀ h.1) (HasType.weaken_hasVar_false he₁ h.2) hop
  | .pair he₀ he₁ =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    exact .pair (HasType.weaken_hasVar_false he₀ h.1) (HasType.weaken_hasVar_false he₁ h.2)
  | .fst he =>
    simp only [Expr.hasVar] at h
    exact .fst (HasType.weaken_hasVar_false he h)
  | .snd he =>
    simp only [Expr.hasVar] at h
    exact .snd (HasType.weaken_hasVar_false he h)
  | .inl he =>
    simp only [Expr.hasVar] at h
    exact .inl (HasType.weaken_hasVar_false he h)
  | .inr he =>
    simp only [Expr.hasVar] at h
    exact .inr (HasType.weaken_hasVar_false he h)
  | .matchSum (x₀ := x₀) (x₁ := x₁) (τ₀ := τ₀) (τ₁ := τ₁) he he₀ he₁ =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨h_e, h₀⟩, h₁⟩ := h
    apply HasType.matchSum (HasType.weaken_hasVar_false he h_e)
    · by_cases hx₀ : x₀ == x
      · have heq := eq_of_beq hx₀; subst heq; exact HasType.weaken_shadow he₀
      · have hx₀' : (x₀ != x) = true := by simpa [bne] using hx₀
        simp only [hx₀', Bool.true_and] at h₀
        exact HasType.weaken_hasVar_false (Γ₁ := (x₀, τ₀) :: Γ₁) he₀ h₀
    · by_cases hx₁ : x₁ == x
      · have heq := eq_of_beq hx₁; subst heq; exact HasType.weaken_shadow he₁
      · have hx₁' : (x₁ != x) = true := by simpa [bne] using hx₁
        simp only [hx₁', Bool.true_and] at h₁
        exact HasType.weaken_hasVar_false (Γ₁ := (x₁, τ₁) :: Γ₁) he₁ h₁
  | .ite hc ht he =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨h_c, h_t⟩, h_e⟩ := h
    exact .ite (HasType.weaken_hasVar_false hc h_c)
      (HasType.weaken_hasVar_false ht h_t) (HasType.weaken_hasVar_false he h_e)
  | .letIn (x := z) (τ₁ := τ₁) he₁ he₂ =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    apply HasType.letIn (HasType.weaken_hasVar_false he₁ h₁)
    by_cases hz : z == x
    · have heq := eq_of_beq hz; subst heq; exact HasType.weaken_shadow he₂
    · have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h₂
      exact HasType.weaken_hasVar_false (Γ₁ := (z, τ₁) :: Γ₁) he₂ h₂
  | .lam (x := z) (τ_arg := τ_arg) hbody =>
    simp only [Expr.hasVar] at h
    apply HasType.lam
    by_cases hz : z == x
    · have heq := eq_of_beq hz; subst heq; exact HasType.weaken_shadow hbody
    · have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h
      exact HasType.weaken_hasVar_false (Γ₁ := (z, τ_arg) :: Γ₁) hbody h
  | .app hef hea =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    exact .app (HasType.weaken_hasVar_false hef h.1) (HasType.weaken_hasVar_false hea h.2)
  | .call hfind hargs =>
    simp only [Expr.hasVar] at h
    exact .call hfind (ArgsHaveType.weaken_hasVar_false hargs h)
  | .magic hargs =>
    simp only [Expr.hasVar] at h
    exact .magic (ArgsHaveType.weaken_hasVar_false hargs h)
  | .loop (x_acc := z) (τ_acc := τ_acc) hinit hbody =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨hi, hb⟩ := h
    apply HasType.loop (HasType.weaken_hasVar_false hinit hi)
    by_cases hz : z == x
    · have heq := eq_of_beq hz; subst heq; exact HasType.weaken_shadow hbody
    · have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at hb
      exact HasType.weaken_hasVar_false (Γ₁ := (z, τ_acc) :: Γ₁) hbody hb
  | .panic => exact .panic
  | .ub => exact .ub

theorem ArgsHaveType.weaken_hasVar_false {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty}
    {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog (Γ₁ ++ Γ₂) es τs)
    (h : Expr.hasVarList x es = false) :
    ArgsHaveType prog (Γ₁ ++ (x, τ_x) :: Γ₂) es τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    simp only [Expr.hasVarList, Bool.or_eq_false_iff] at h
    exact .cons (HasType.weaken_hasVar_false he h.1) (ArgsHaveType.weaken_hasVar_false hes h.2)
end

theorem HasType.weaken_cons_of_hasVar_false {prog : Prog} {Γ : TyEnv} {z : Var} {τ_z : Ty}
    {s : Expr} {τ : Ty}
    (hs : HasType prog Γ s τ)
    (h : s.hasVar z = false) :
    HasType prog ((z, τ_z) :: Γ) s τ :=
  HasType.weaken_hasVar_false (Γ₁ := []) hs h

theorem TyEnv.lookup?_append_of_some {Δ Γ : TyEnv} {x : Var} {τ : Ty}
    (h : TyEnv.lookup? Δ x = some τ) :
    TyEnv.lookup? (Δ ++ Γ) x = some τ := by
  induction Δ with
  | nil => simp at h
  | cons head tail ih =>
    obtain ⟨z, τz⟩ := head
    simp only [List.cons_append, TyEnv.lookup?] at h ⊢
    split
    · rename_i hz; simp only [hz, ↓reduceIte] at h; exact h
    · rename_i hz; simp only [hz, Bool.false_eq_true, ↓reduceIte] at h; exact ih h

mutual
/-- Weakening by appending an arbitrary environment on the right. -/
theorem HasType.weaken_right {prog : Prog} {Δ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Δ e τ) (Γ : TyEnv) :
    HasType prog (Δ ++ Γ) e τ := by
  match he with
  | .val hv => exact .val hv
  | .var hlook => exact .var (TyEnv.lookup?_append_of_some hlook)
  | .unop he hop => exact .unop (HasType.weaken_right he Γ) hop
  | .binop he₀ he₁ hop =>
    exact .binop (HasType.weaken_right he₀ Γ) (HasType.weaken_right he₁ Γ) hop
  | .pair he₀ he₁ => exact .pair (HasType.weaken_right he₀ Γ) (HasType.weaken_right he₁ Γ)
  | .fst he => exact .fst (HasType.weaken_right he Γ)
  | .snd he => exact .snd (HasType.weaken_right he Γ)
  | .inl he => exact .inl (HasType.weaken_right he Γ)
  | .inr he => exact .inr (HasType.weaken_right he Γ)
  | .matchSum he he₀ he₁ =>
    exact .matchSum (HasType.weaken_right he Γ)
      (HasType.weaken_right he₀ Γ) (HasType.weaken_right he₁ Γ)
  | .ite hc ht he =>
    exact .ite (HasType.weaken_right hc Γ) (HasType.weaken_right ht Γ) (HasType.weaken_right he Γ)
  | .letIn he₁ he₂ => exact .letIn (HasType.weaken_right he₁ Γ) (HasType.weaken_right he₂ Γ)
  | .lam hbody => exact .lam (HasType.weaken_right hbody Γ)
  | .app hef hea => exact .app (HasType.weaken_right hef Γ) (HasType.weaken_right hea Γ)
  | .call hfind hargs => exact .call hfind (ArgsHaveType.weaken_right hargs Γ)
  | .magic hargs => exact .magic (ArgsHaveType.weaken_right hargs Γ)
  | .loop hinit hbody =>
    exact .loop (HasType.weaken_right hinit Γ) (HasType.weaken_right hbody Γ)
  | .panic => exact .panic
  | .ub => exact .ub

theorem ArgsHaveType.weaken_right {prog : Prog} {Δ : TyEnv} {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog Δ es τs) (Γ : TyEnv) :
    ArgsHaveType prog (Δ ++ Γ) es τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes => exact .cons (HasType.weaken_right he Γ) (ArgsHaveType.weaken_right hes Γ)
end

/-- A closure value can be typed as the corresponding syntactic lambda in any environment. -/
theorem HasType.lam_of_valLam {prog : Prog} {Γ : TyEnv} {x : Var} {body : Expr} {τ : Ty}
    (he : HasType prog Γ (.val (.lam x body)) τ) :
    HasType prog Γ (.lam x body) τ := by
  cases he with
  | val hv =>
    cases hv with
    | lam hbody => exact .lam (HasType.weaken_right hbody Γ)

/-! ## Head Simplification Typing Preservation -/

private theorem substSimpleExpr_binder_step {prog : Prog} {Γ₁ Γ₂ : TyEnv}
    {x z : Var} {s b : Expr} {τ_x τ_z τ : Ty}
    (hb : HasType prog ((z, τ_z) :: Γ₁ ++ (x, τ_x) :: Γ₂) b τ)
    (hsafe : (if z == x then true else if s.hasVar z then !b.hasVar x else b.canSubstSimpleExpr x s) = true)
    (ih : z ≠ x → s.hasVar z = false → b.canSubstSimpleExpr x s = true →
      HasType prog ((z, τ_z) :: Γ₁ ++ Γ₂) (b.substSimpleExpr x s) τ) :
    HasType prog ((z, τ_z) :: Γ₁ ++ Γ₂) (if z == x then b else b.substSimpleExpr x s) τ := by
  split
  · rename_i hzx; have heq := eq_of_beq hzx; subst heq; exact HasType.subst_shadow hb
  · rename_i hzx
    have hzx_f : (z == x) = false := Bool.eq_false_iff.mpr hzx
    simp only [hzx_f, Bool.false_eq_true, ↓reduceIte] at hsafe
    cases hsz : s.hasVar z
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hsafe
      exact ih (by rintro rfl; simp at hzx) hsz hsafe
    · simp only [hsz, ↓reduceIte, Bool.not_eq_true'] at hsafe
      rw [Expr.substSimpleExpr_of_hasVar_false hsafe]
      exact HasType.strengthen_hasVar_false (Γ₁ := (z, τ_z) :: Γ₁) hb hsafe

mutual
theorem substSimpleExpr_hasType_aux {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {s e : Expr} {τ_x τ : Ty}
    (hnone_x : TyEnv.lookup? Γ₁ x = none)
    (hs_ty : HasType prog (Γ₁ ++ Γ₂) s τ_x)
    (he : HasType prog (Γ₁ ++ (x, τ_x) :: Γ₂) e τ)
    (hsafe : e.canSubstSimpleExpr x s = true) :
    HasType prog (Γ₁ ++ Γ₂) (e.substSimpleExpr x s) τ := by
  match he with
  | .val hv => simp only [Expr.substSimpleExpr]; exact .val hv
  | .var (x := z) hlook =>
    simp only [Expr.substSimpleExpr]
    split
    · rename_i hzx; have heq := eq_of_beq hzx; subst heq
      rw [TyEnv.lookup?_middle_eq hnone_x] at hlook; cases hlook; exact hs_ty
    · rename_i hzx; have hne : z ≠ x := by rintro rfl; simp at hzx
      apply HasType.var; rw [← TyEnv.lookup?_middle_ne hne]; exact hlook
  | .unop he hop =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .unop (substSimpleExpr_hasType_aux hnone_x hs_ty he hsafe) hop
  | .binop he₀ he₁ hop =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; simp only [Expr.substSimpleExpr]
    exact .binop (substSimpleExpr_hasType_aux hnone_x hs_ty he₀ hsafe.1)
      (substSimpleExpr_hasType_aux hnone_x hs_ty he₁ hsafe.2) hop
  | .pair he₀ he₁ =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; simp only [Expr.substSimpleExpr]
    exact .pair (substSimpleExpr_hasType_aux hnone_x hs_ty he₀ hsafe.1)
      (substSimpleExpr_hasType_aux hnone_x hs_ty he₁ hsafe.2)
  | .fst he =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .fst (substSimpleExpr_hasType_aux hnone_x hs_ty he hsafe)
  | .snd he =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .snd (substSimpleExpr_hasType_aux hnone_x hs_ty he hsafe)
  | .inl he =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .inl (substSimpleExpr_hasType_aux hnone_x hs_ty he hsafe)
  | .inr he =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .inr (substSimpleExpr_hasType_aux hnone_x hs_ty he hsafe)
  | .matchSum (x₀ := x₀) (x₁ := x₁) (τ₀ := τ₀) (τ₁ := τ₁) he he₀ he₁ =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; obtain ⟨⟨hs_e, hs₀⟩, hs₁⟩ := hsafe
    simp only [Expr.substSimpleExpr]
    refine .matchSum (substSimpleExpr_hasType_aux hnone_x hs_ty he hs_e)
      (substSimpleExpr_binder_step (Γ₁ := Γ₁) he₀ hs₀ fun hzx hsz hs =>
        substSimpleExpr_hasType_aux (Γ₁ := (x₀, τ₀) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (HasType.weaken_cons_of_hasVar_false hs_ty hsz) he₀ hs)
      (substSimpleExpr_binder_step (Γ₁ := Γ₁) he₁ hs₁ fun hzx hsz hs =>
        substSimpleExpr_hasType_aux (Γ₁ := (x₁, τ₁) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (HasType.weaken_cons_of_hasVar_false hs_ty hsz) he₁ hs)
  | .ite hc ht he =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; obtain ⟨⟨hsc, hst⟩, hse⟩ := hsafe
    simp only [Expr.substSimpleExpr]
    exact .ite (substSimpleExpr_hasType_aux hnone_x hs_ty hc hsc)
      (substSimpleExpr_hasType_aux hnone_x hs_ty ht hst)
      (substSimpleExpr_hasType_aux hnone_x hs_ty he hse)
  | .letIn (x := z) (τ₁ := τ₁) he₁ he₂ =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; simp only [Expr.substSimpleExpr]
    exact .letIn (substSimpleExpr_hasType_aux hnone_x hs_ty he₁ hsafe.1)
      (substSimpleExpr_binder_step (Γ₁ := Γ₁) he₂ hsafe.2 fun hzx hsz hs =>
        substSimpleExpr_hasType_aux (Γ₁ := (z, τ₁) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (HasType.weaken_cons_of_hasVar_false hs_ty hsz) he₂ hs)
  | .lam (x := z) (τ_arg := τ_arg) hbody =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .lam (substSimpleExpr_binder_step (Γ₁ := Γ₁) hbody hsafe fun hzx hsz hs =>
      substSimpleExpr_hasType_aux (Γ₁ := (z, τ_arg) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
        (HasType.weaken_cons_of_hasVar_false hs_ty hsz) hbody hs)
  | .app hef hea =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; simp only [Expr.substSimpleExpr]
    exact .app (substSimpleExpr_hasType_aux hnone_x hs_ty hef hsafe.1)
      (substSimpleExpr_hasType_aux hnone_x hs_ty hea hsafe.2)
  | .call hfind hargs =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .call hfind (ArgsHaveType.substSimpleExpr_aux hnone_x hs_ty hargs hsafe)
  | .magic hargs =>
    simp only [Expr.canSubstSimpleExpr] at hsafe; simp only [Expr.substSimpleExpr]
    exact .magic (ArgsHaveType.substSimpleExpr_aux hnone_x hs_ty hargs hsafe)
  | .loop (x_acc := z) (τ_acc := τ_acc) hinit hbody =>
    simp only [Expr.canSubstSimpleExpr, Bool.and_eq_true] at hsafe; simp only [Expr.substSimpleExpr]
    exact .loop (substSimpleExpr_hasType_aux hnone_x hs_ty hinit hsafe.1)
      (substSimpleExpr_binder_step (Γ₁ := Γ₁) hbody hsafe.2 fun hzx hsz hs =>
        substSimpleExpr_hasType_aux (Γ₁ := (z, τ_acc) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (HasType.weaken_cons_of_hasVar_false hs_ty hsz) hbody hs)
  | .panic => simp only [Expr.substSimpleExpr]; exact .panic
  | .ub => simp only [Expr.substSimpleExpr]; exact .ub

theorem ArgsHaveType.substSimpleExpr_aux {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {s : Expr}
    {es : List Expr} {τ_x : Ty} {τs : List Ty}
    (hnone_x : TyEnv.lookup? Γ₁ x = none)
    (hs_ty : HasType prog (Γ₁ ++ Γ₂) s τ_x)
    (hes : ArgsHaveType prog (Γ₁ ++ (x, τ_x) :: Γ₂) es τs)
    (hsafe : Expr.canSubstSimpleExprList es x s = true) :
    ArgsHaveType prog (Γ₁ ++ Γ₂) (Expr.substSimpleExprList es x s) τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    simp only [Expr.canSubstSimpleExprList, Bool.and_eq_true] at hsafe
    exact .cons (substSimpleExpr_hasType_aux hnone_x hs_ty he hsafe.1)
      (ArgsHaveType.substSimpleExpr_aux hnone_x hs_ty hes hsafe.2)
end

theorem substSimpleExpr_hasType {prog : Prog} {Γ : TyEnv} {x : Var} {s e : Expr} {τ_x τ : Ty}
    (hs_ty : HasType prog Γ s τ_x)
    (he : HasType prog ((x, τ_x) :: Γ) e τ)
    (hsafe : e.canSubstSimpleExpr x s = true) :
    HasType prog Γ (e.substSimpleExpr x s) τ :=
  substSimpleExpr_hasType_aux (Γ₁ := []) rfl hs_ty he hsafe

theorem substSimple_hasType {prog : Prog} {Γ : TyEnv} {x : Var} {e₁ e₂ e' : Expr} {τ₁ τ₂ : Ty}
    (he₁ : HasType prog Γ e₁ τ₁)
    (he₂ : HasType prog ((x, τ₁) :: Γ) e₂ τ₂)
    (hsubst : Expr.substSimple x e₁ e₂ = some e') :
    HasType prog Γ e' τ₂ := by
  obtain ⟨⟨_, _, hcan⟩, rfl⟩ := Expr.substSimple_some_iff.mp hsubst
  exact substSimpleExpr_hasType he₁ he₂ hcan

theorem betaStep_hasType {prog : Prog} {Γ : TyEnv} {x : Var} {body ea : Expr} {τ_arg τ : Ty}
    (hbody : HasType prog ((x, τ_arg) :: Γ) body τ)
    (hea : HasType prog Γ ea τ_arg) :
    HasType prog Γ (betaStep x body ea) τ := by
  unfold betaStep
  split
  · rename_i hid
    have heq := Expr.eq_var_of_isVarOf hid
    subst heq
    cases hbody with
    | var hlook =>
      simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
      subst hlook; exact hea
  · split
    · split
      · rename_i e_sub hsub
        exact substSimple_hasType hea hbody hsub
      · exact .letIn hea hbody
    · exact .letIn hea hbody

theorem simplifyHeadRecStep?_hasType {prog : Prog} {Γ : TyEnv} {e e' : Expr} {τ : Ty}
    (he : HasType prog Γ e τ)
    (hstep : simplifyHeadRecStep? e = some e') :
    HasType prog Γ e' τ := by
  match e with
  | .val v =>
    cases v with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; subst hstep
        exact HasType.lam_of_valLam he
      · contradiction
    | pair v₀ v₁ =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · contradiction
      · simp only [Option.some.injEq] at hstep; subst hstep
        cases he with
        | val hv => cases hv with
          | pair hv₀ hv₁ => exact .pair (.val hv₀) (.val hv₁)
    | inl v =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · contradiction
      · simp only [Option.some.injEq] at hstep; subst hstep
        cases he with
        | val hv => cases hv with
          | inl hv => exact .inl (.val hv)
    | inr v =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · contradiction
      · simp only [Option.some.injEq] at hstep; subst hstep
        cases he with
        | val hv => cases hv with
          | inr hv => exact .inr (.val hv)
    | lit _ | rawPtr _ _ => simp [simplifyHeadRecStep?] at hstep
  | .letIn x e₁ e₂ =>
    cases he with
    | letIn he₁ he₂ =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · rename_i hid
        simp only [Option.some.injEq] at hstep; subst hstep
        have heq := Expr.eq_var_of_isVarOf hid
        subst heq
        cases he₂ with
        | var hlook =>
          simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
          subst hlook; exact he₁
      · exact substSimple_hasType he₁ he₂ hstep
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?, Option.some.injEq] at hstep
      subst hstep
      cases he with
      | app hef hea =>
        cases hef with
        | lam hbody => exact betaStep_hasType hbody hea
    | val v =>
      cases v with
      | lam x body =>
        simp only [simplifyHeadRecStep?] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep
          cases he with
          | app hef hea => exact .app (HasType.lam_of_valLam hef) hea
        · contradiction
      | _ => simp [simplifyHeadRecStep?] at hstep
    | _ => simp [simplifyHeadRecStep?] at hstep
  | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    simp [simplifyHeadRecStep?] at hstep

theorem simplifyHeadProj_hasType {prog : Prog} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ e τ) :
    HasType prog Γ (simplifyHeadProj e) τ := by
  match e with
  | .fst inner =>
    cases he with
    | fst hinner =>
      cases inner with
      | pair e₀ e₁ =>
        cases hinner with
        | pair he₀ he₁ =>
          simp only [simplifyHeadProj]
          split
          · exact he₀
          · exact .fst (.pair he₀ he₁)
      | val v =>
        cases v with
        | pair v₀ v₁ =>
          cases hinner with
          | val hv =>
            cases hv with
            | pair hv₀ _ => exact .val hv₀
        | _ => exact .fst hinner
      | _ => exact .fst hinner
  | .snd inner =>
    cases he with
    | snd hinner =>
      cases inner with
      | pair e₀ e₁ =>
        cases hinner with
        | pair he₀ he₁ =>
          simp only [simplifyHeadProj]
          split
          · exact he₁
          · exact .snd (.pair he₀ he₁)
      | val v =>
        cases v with
        | pair v₀ v₁ =>
          cases hinner with
          | val hv =>
            cases hv with
            | pair _ hv₁ => exact .val hv₁
        | _ => exact .snd hinner
      | _ => exact .snd hinner
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    exact he

/-! ## Mutual Recursive Simplifier Typing Preservation -/

mutual
theorem simplifyHead_hasType {prog : Prog} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ e τ) :
    HasType prog Γ (simplifyHead e) τ := by
  rw [simplifyHead_eq_step]
  cases h : simplifyHeadRecStep? e with
  | none => exact simplifyHeadProj_hasType he
  | some e_red =>
    have hlt : e_red.redexWeight < e.redexWeight := simplifyHeadRecStep?_redexWeight_lt h
    exact simplify_hasType (simplifyHeadRecStep?_hasType he h)
termination_by (e.redexWeight, 0, 0)
decreasing_by
  exact lex3_of_lt₁ hlt

theorem simplify_hasType {prog : Prog} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ e τ) :
    HasType prog Γ (simplify e) τ := by
  match e with
  | .val v =>
    have hle : (Expr.val v).redexWeight ≤ (Expr.val v).redexWeight := Nat.le_refl _
    simp only [simplify_val]
    exact simplifyHead_hasType he
  | .var _ =>
    cases he with
    | var hlook => simp only [simplify_var]; exact .var hlook
  | .unop op e₁ =>
    cases he with
    | unop he₁ hop =>
      have hle : (Expr.unop op (simplify e₁)).redexWeight ≤ (Expr.unop op e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_unop]
      exact simplifyHead_hasType (.unop (simplify_hasType he₁) hop)
  | .binop op e₀ e₁ =>
    cases he with
    | binop he₀ he₁ hop =>
      have hle : (Expr.binop op (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.binop op e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      simp only [simplify_binop]
      exact simplifyHead_hasType (.binop (simplify_hasType he₀) (simplify_hasType he₁) hop)
  | .pair e₀ e₁ =>
    cases he with
    | pair he₀ he₁ =>
      have hle : (Expr.pair (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.pair e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      simp only [simplify_pair]
      exact simplifyHead_hasType (.pair (simplify_hasType he₀) (simplify_hasType he₁))
  | .fst e₁ =>
    cases he with
    | fst he₁ =>
      have hle : (Expr.fst (simplify e₁)).redexWeight ≤ (Expr.fst e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_fst]
      exact simplifyHead_hasType (.fst (simplify_hasType he₁))
  | .snd e₁ =>
    cases he with
    | snd he₁ =>
      have hle : (Expr.snd (simplify e₁)).redexWeight ≤ (Expr.snd e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_snd]
      exact simplifyHead_hasType (.snd (simplify_hasType he₁))
  | .inl e₁ =>
    cases he with
    | inl he₁ =>
      have hle : (Expr.inl (simplify e₁)).redexWeight ≤ (Expr.inl e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_inl]
      exact simplifyHead_hasType (.inl (simplify_hasType he₁))
  | .inr e₁ =>
    cases he with
    | inr he₁ =>
      have hle : (Expr.inr (simplify e₁)).redexWeight ≤ (Expr.inr e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_inr]
      exact simplifyHead_hasType (.inr (simplify_hasType he₁))
  | .matchSum e_s x₀ e₀ x₁ e₁ =>
    cases he with
    | matchSum hes he₀ he₁ =>
      have hle : (Expr.matchSum (simplify e_s) x₀ (simplify e₀) x₁ (simplify e₁)).redexWeight ≤
          (Expr.matchSum e_s x₀ e₀ x₁ e₁).redexWeight := by
        have := simplify_redexWeight_le e_s
        have := simplify_redexWeight_le e₀
        have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      simp only [simplify_matchSum]
      exact simplifyHead_hasType
        (.matchSum (simplify_hasType hes) (simplify_hasType he₀) (simplify_hasType he₁))
  | .ite ec et ee =>
    cases he with
    | ite hc ht he_e =>
      have hle : (Expr.ite (simplify ec) (simplify et) (simplify ee)).redexWeight ≤
          (Expr.ite ec et ee).redexWeight := by
        have := simplify_redexWeight_le ec
        have := simplify_redexWeight_le et
        have := simplify_redexWeight_le ee
        simp only [Expr.redexWeight]; omega
      simp only [simplify_ite]
      exact simplifyHead_hasType
        (.ite (simplify_hasType hc) (simplify_hasType ht) (simplify_hasType he_e))
  | .letIn x e₁ e₂ =>
    cases he with
    | letIn he₁ he₂ =>
      have hle : (Expr.letIn x (simplify e₁) (simplify e₂)).redexWeight ≤
          (Expr.letIn x e₁ e₂).redexWeight := by
        have := simplify_redexWeight_le e₁; have := simplify_redexWeight_le e₂
        simp only [Expr.redexWeight]; omega
      simp only [simplify_letIn]
      exact simplifyHead_hasType (.letIn (simplify_hasType he₁) (simplify_hasType he₂))
  | .lam x body =>
    cases he with
    | lam hbody =>
      have hle : (Expr.lam x (simplify body)).redexWeight ≤ (Expr.lam x body).redexWeight :=
        simplify_redexWeight_le body
      simp only [simplify_lam]
      exact simplifyHead_hasType (.lam (simplify_hasType hbody))
  | .app ef ea =>
    cases he with
    | app hef hea =>
      have hle : (Expr.app (simplify ef) (simplify ea)).redexWeight ≤
          (Expr.app ef ea).redexWeight := by
        have := simplify_redexWeight_le ef; have := simplify_redexWeight_le ea
        simp only [Expr.redexWeight]; omega
      simp only [simplify_app]
      exact simplifyHead_hasType (.app (simplify_hasType hef) (simplify_hasType hea))
  | .call fn args =>
    cases he with
    | call hfind hargs =>
      have hle : (Expr.call fn (args.map simplify)).redexWeight ≤ (Expr.call fn args).redexWeight :=
        simplify_redexWeightList_le args
      simp only [simplify_call]
      exact simplifyHead_hasType (.call hfind (ArgsHaveType.simplify_args hargs))
  | .magic op retTy args =>
    have hle : (Expr.magic op retTy (args.map simplify)).redexWeight ≤
        (Expr.magic op retTy args).redexWeight :=
      simplify_redexWeightList_le args
    cases he with
    | magic hargs =>
      simp only [simplify_magic]
      exact simplifyHead_hasType (.magic (ArgsHaveType.simplify_args hargs))
  | .loop e_init x_acc e_body =>
    cases he with
    | loop hinit hbody =>
      have hle : (Expr.loop (simplify e_init) x_acc (simplify e_body)).redexWeight ≤
          (Expr.loop e_init x_acc e_body).redexWeight := by
        have := simplify_redexWeight_le e_init; have := simplify_redexWeight_le e_body
        simp only [Expr.redexWeight]; omega
      simp only [simplify_loop]
      exact simplifyHead_hasType (.loop (simplify_hasType hinit) (simplify_hasType hbody))
  | .panic =>
    cases he with
    | panic => simp only [simplify_panic]; exact .panic
  | .ub =>
    cases he with
    | ub => simp only [simplify_ub]; exact .ub
termination_by (e.redexWeight, 1, 2 * e.numNodes)
decreasing_by
  all_goals
    first
    | exact lex3_of_le₁_lt₂ hle (by omega)
    | exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeight]; omega)
        (by simp only [Expr.numNodes]; omega)

theorem ArgsHaveType.simplify_args {prog : Prog} {Γ : TyEnv} {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog Γ es τs) :
    ArgsHaveType prog Γ (es.map simplify) τs := by
  match es with
  | [] =>
    cases hes with
    | nil => exact .nil
  | e :: es' =>
    cases hes with
    | cons he hes' =>
      have hpos : 0 < e.numNodes := e.numNodes_pos
      exact .cons (simplify_hasType he) (ArgsHaveType.simplify_args hes')
termination_by (Expr.redexWeightList es, 1, 2 * Expr.numNodesList es + 1)
decreasing_by
  · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
      (by simp only [Expr.numNodesList]; omega)
  · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
      (by simp only [Expr.numNodesList]; omega)
end

theorem simplifyFunDecl_wellTyped {prog : Prog} {fd : FunDecl}
    (h : FunWellTyped prog fd) :
    FunWellTyped prog (simplifyFunDecl fd) :=
  simplify_hasType h

theorem Prog.findFun?_simplifyProg {prog : Prog} {fn : FunName} {fd : FunDecl}
    (h : prog.findFun? fn = some fd) :
    (simplifyProg prog).findFun? fn = some (simplifyFunDecl fd) := by
  induction prog with
  | nil => simp [Prog.findFun?] at h
  | cons d ds ih =>
    simp only [Prog.findFun?, simplifyProg, List.map_cons, List.find?_cons] at h ⊢
    dsimp [simplifyFunDecl]
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · exact ih h

mutual
theorem HasType.to_simplifyProg {prog : Prog} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ e τ) :
    HasType (simplifyProg prog) Γ e τ := by
  match he with
  | .val hv => exact .val (ValHasType.to_simplifyProg hv)
  | .var hlook => exact .var hlook
  | .unop he hop => exact .unop (HasType.to_simplifyProg he) hop
  | .binop he₀ he₁ hop =>
    exact .binop (HasType.to_simplifyProg he₀) (HasType.to_simplifyProg he₁) hop
  | .pair he₀ he₁ => exact .pair (HasType.to_simplifyProg he₀) (HasType.to_simplifyProg he₁)
  | .fst he => exact .fst (HasType.to_simplifyProg he)
  | .snd he => exact .snd (HasType.to_simplifyProg he)
  | .inl he => exact .inl (HasType.to_simplifyProg he)
  | .inr he => exact .inr (HasType.to_simplifyProg he)
  | .matchSum he he₀ he₁ =>
    exact .matchSum (HasType.to_simplifyProg he)
      (HasType.to_simplifyProg he₀) (HasType.to_simplifyProg he₁)
  | .ite hc ht he =>
    exact .ite (HasType.to_simplifyProg hc)
      (HasType.to_simplifyProg ht) (HasType.to_simplifyProg he)
  | .letIn he₁ he₂ => exact .letIn (HasType.to_simplifyProg he₁) (HasType.to_simplifyProg he₂)
  | .lam hbody => exact .lam (HasType.to_simplifyProg hbody)
  | .app hef hea => exact .app (HasType.to_simplifyProg hef) (HasType.to_simplifyProg hea)
  | .call (fd := fd) hfind hargs =>
    exact HasType.call (fd := simplifyFunDecl fd)
      (Prog.findFun?_simplifyProg hfind) (ArgsHaveType.to_simplifyProg hargs)
  | .magic hargs => exact .magic (ArgsHaveType.to_simplifyProg hargs)
  | .loop hinit hbody =>
    exact .loop (HasType.to_simplifyProg hinit) (HasType.to_simplifyProg hbody)
  | .panic => exact .panic
  | .ub => exact .ub

theorem ValHasType.to_simplifyProg {prog : Prog} {v : Val} {τ : Ty}
    (hv : ValHasType prog v τ) :
    ValHasType (simplifyProg prog) v τ := by
  match hv with
  | .litBool b => exact .litBool b
  | .litInt n => exact .litInt n
  | .litUnit => exact .litUnit
  | .pair hv₀ hv₁ => exact .pair (ValHasType.to_simplifyProg hv₀) (ValHasType.to_simplifyProg hv₁)
  | .inl hv => exact .inl (ValHasType.to_simplifyProg hv)
  | .inr hv => exact .inr (ValHasType.to_simplifyProg hv)
  | .lam hbody => exact .lam (HasType.to_simplifyProg hbody)
  | .rawPtr bi off => exact .rawPtr bi off

theorem ArgsHaveType.to_simplifyProg {prog : Prog} {Γ : TyEnv} {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog Γ es τs) :
    ArgsHaveType (simplifyProg prog) Γ es τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes => exact .cons (HasType.to_simplifyProg he) (ArgsHaveType.to_simplifyProg hes)
end

theorem simplifyProg_wellTyped {prog : Prog}
    (h : ProgWellTyped prog) :
    ProgWellTyped (simplifyProg prog) := by
  intro fd' hmem
  simp only [simplifyProg, List.mem_map] at hmem
  obtain ⟨fd, hfd, rfl⟩ := hmem
  exact (simplifyFunDecl_wellTyped (h fd hfd)).to_simplifyProg

/-! ## Preservation of `hasNoMagic` under Simplification -/

mutual
  theorem Expr.hasNoMagic_substSimpleExpr {x : Var} {s e : Expr}
      (he : e.hasNoMagic = true) (hs : s.hasNoMagic = true) :
      (e.substSimpleExpr x s).hasNoMagic = true := by
    match e with
    | .val _ => simp only [substSimpleExpr, hasNoMagic] at he ⊢; exact he
    | .panic => simp [substSimpleExpr]
    | .var z =>
      dsimp only [substSimpleExpr]
      split
      · exact hs
      · rfl
    | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
      simp only [hasNoMagic] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagic_substSimpleExpr he hs]
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
      simp only [hasNoMagic, Bool.and_eq_true] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagic_substSimpleExpr he.1 hs,
        Expr.hasNoMagic_substSimpleExpr he.2 hs, Bool.and_self]
    | .ite ec et ee =>
      simp only [hasNoMagic, Bool.and_eq_true] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagic_substSimpleExpr he.1.1 hs,
        Expr.hasNoMagic_substSimpleExpr he.1.2 hs, Expr.hasNoMagic_substSimpleExpr he.2 hs,
        Bool.and_self]
    | .matchSum e x₀ e₀ x₁ e₁ =>
      simp only [hasNoMagic, Bool.and_eq_true] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagic_substSimpleExpr he.1.1 hs, Bool.true_and]
      have h₀ : (if x₀ == x then e₀ else e₀.substSimpleExpr x s).hasNoMagic = true := by
        split
        · exact he.1.2
        · exact Expr.hasNoMagic_substSimpleExpr he.1.2 hs
      have h₁ : (if x₁ == x then e₁ else e₁.substSimpleExpr x s).hasNoMagic = true := by
        split
        · exact he.2
        · exact Expr.hasNoMagic_substSimpleExpr he.2 hs
      rw [h₀, h₁]
      rfl
    | .letIn z e₁ e₂ =>
      simp only [hasNoMagic, Bool.and_eq_true] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagic_substSimpleExpr he.1 hs, Bool.true_and]
      split
      · exact he.2
      · exact Expr.hasNoMagic_substSimpleExpr he.2 hs
    | .lam z body =>
      simp only [hasNoMagic] at he
      simp only [substSimpleExpr, hasNoMagic]
      split
      · exact he
      · exact Expr.hasNoMagic_substSimpleExpr he hs
    | .call _ args =>
      simp only [hasNoMagic] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagicList_substSimpleExprList he hs]
    | .magic _ _ _ | .ub => simp at he
    | .loop e_init x_acc e_body =>
      simp only [hasNoMagic, Bool.and_eq_true] at he
      simp only [substSimpleExpr, hasNoMagic, Expr.hasNoMagic_substSimpleExpr he.1 hs, Bool.true_and]
      split
      · exact he.2
      · exact Expr.hasNoMagic_substSimpleExpr he.2 hs

  theorem Expr.hasNoMagicList_substSimpleExprList {x : Var} {s : Expr} {es : List Expr}
      (hes : Expr.hasNoMagicList es = true) (hs : s.hasNoMagic = true) :
      Expr.hasNoMagicList (Expr.substSimpleExprList es x s) = true := by
    match es with
    | [] => rfl
    | e :: es =>
      simp only [hasNoMagicList, Bool.and_eq_true] at hes
      simp only [substSimpleExprList, hasNoMagicList,
        Expr.hasNoMagic_substSimpleExpr hes.1 hs,
        Expr.hasNoMagicList_substSimpleExprList hes.2 hs, Bool.and_self]
end

theorem Expr.hasNoMagic_substSimple {x : Var} {e₁ e₂ e' : Expr}
    (h1 : e₁.hasNoMagic = true) (h2 : e₂.hasNoMagic = true)
    (hsub : Expr.substSimple x e₁ e₂ = some e') :
    e'.hasNoMagic = true := by
  obtain ⟨_, rfl⟩ := Expr.substSimple_some_iff.mp hsub
  exact Expr.hasNoMagic_substSimpleExpr h2 h1

theorem hasNoMagic_betaStep {x : Var} {body ea : Expr}
    (hb : body.hasNoMagic = true) (hea : ea.hasNoMagic = true) :
    (betaStep x body ea).hasNoMagic = true := by
  unfold betaStep
  split
  · exact hea
  · split
    · split
      · rename_i hsub
        exact Expr.hasNoMagic_substSimple hea hb hsub
      · simp [hb, hea]
    · simp [hb, hea]

theorem hasNoMagic_simplifyHeadRecStep? {e e' : Expr}
    (he : e.hasNoMagic = true) (hstep : simplifyHeadRecStep? e = some e') :
    e'.hasNoMagic = true := by
  match e with
  | .val v =>
    cases v with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; subst hstep; exact he
      · contradiction
    | pair v₀ v₁ =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · contradiction
      · simp only [Option.some.injEq] at hstep; subst hstep; exact he
    | inl v | inr v =>
      simp only [simplifyHeadRecStep?] at hstep
      split at hstep
      · contradiction
      · simp only [Option.some.injEq] at hstep; subst hstep; exact he
    | lit _ | rawPtr _ _ => simp [simplifyHeadRecStep?] at hstep
  | .letIn x e₁ e₂ =>
    simp only [Expr.hasNoMagic_letIn, Bool.and_eq_true] at he
    simp only [simplifyHeadRecStep?] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep; exact he.1
    · exact Expr.hasNoMagic_substSimple he.1 he.2 hstep
  | .app ef ea =>
    simp only [Expr.hasNoMagic_app, Bool.and_eq_true] at he
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?, Option.some.injEq] at hstep
      subst hstep; exact hasNoMagic_betaStep he.1 he.2
    | val v =>
      cases v with
      | lam x body =>
        simp only [simplifyHeadRecStep?] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep; simpa using he
        · contradiction
      | _ => simp [simplifyHeadRecStep?] at hstep
    | _ => simp [simplifyHeadRecStep?] at hstep
  | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    simp [simplifyHeadRecStep?] at hstep

theorem hasNoMagic_simplifyHeadProj {e : Expr} (he : e.hasNoMagic = true) :
    (simplifyHeadProj e).hasNoMagic = true := by
  match e with
  | .fst inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [Expr.hasNoMagic_fst, Expr.hasNoMagic_pair, Bool.and_eq_true] at he
      simp only [simplifyHeadProj]
      split <;> simp [he.1, he.2]
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [Expr.hasNoMagic_fst, Expr.hasNoMagic_val, Val.hasNoMagic_pair,
          Bool.and_eq_true] at he
        exact he.1
      | _ => exact he
    | _ => exact he
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [Expr.hasNoMagic_snd, Expr.hasNoMagic_pair, Bool.and_eq_true] at he
      simp only [simplifyHeadProj]
      split <;> simp [he.1, he.2]
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [Expr.hasNoMagic_snd, Expr.hasNoMagic_val, Val.hasNoMagic_pair,
          Bool.and_eq_true] at he
        exact he.2
      | _ => exact he
    | _ => exact he
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    exact he

mutual
  theorem hasNoMagic_simplifyHead {e : Expr} (he : e.hasNoMagic = true) :
      (simplifyHead e).hasNoMagic = true := by
    rw [simplifyHead_eq_step]
    cases h : simplifyHeadRecStep? e with
    | none => exact hasNoMagic_simplifyHeadProj he
    | some e_red =>
      have hlt : e_red.redexWeight < e.redexWeight := simplifyHeadRecStep?_redexWeight_lt h
      exact hasNoMagic_simplify (hasNoMagic_simplifyHeadRecStep? he h)
  termination_by (e.redexWeight, 0, 0)
  decreasing_by
    exact lex3_of_lt₁ hlt

  theorem hasNoMagic_simplify {e : Expr} (he : e.hasNoMagic = true) :
      (simplify e).hasNoMagic = true := by
    match e with
    | .val v =>
      have hle : (Expr.val v).redexWeight ≤ (Expr.val v).redexWeight := Nat.le_refl _
      simp only [simplify_val]
      exact hasNoMagic_simplifyHead he
    | .var _ => simp only [simplify_var]; exact he
    | .panic => simp only [simplify_panic]; exact he
    | .unop op e₁ =>
      have hle : (Expr.unop op (simplify e₁)).redexWeight ≤ (Expr.unop op e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_unop]
      exact hasNoMagic_simplifyHead (hasNoMagic_simplify he)
    | .binop op e₀ e₁ =>
      simp only [Expr.hasNoMagic_binop, Bool.and_eq_true] at he
      have hle : (Expr.binop op (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.binop op e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      simp only [simplify_binop]
      exact hasNoMagic_simplifyHead (by simp [hasNoMagic_simplify he.1, hasNoMagic_simplify he.2])
    | .pair e₀ e₁ =>
      simp only [Expr.hasNoMagic_pair, Bool.and_eq_true] at he
      have hle : (Expr.pair (simplify e₀) (simplify e₁)).redexWeight ≤
          (Expr.pair e₀ e₁).redexWeight := by
        have := simplify_redexWeight_le e₀; have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      simp only [simplify_pair]
      exact hasNoMagic_simplifyHead (by simp [hasNoMagic_simplify he.1, hasNoMagic_simplify he.2])
    | .fst e₁ =>
      have hle : (Expr.fst (simplify e₁)).redexWeight ≤ (Expr.fst e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_fst]
      exact hasNoMagic_simplifyHead (hasNoMagic_simplify he)
    | .snd e₁ =>
      have hle : (Expr.snd (simplify e₁)).redexWeight ≤ (Expr.snd e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_snd]
      exact hasNoMagic_simplifyHead (hasNoMagic_simplify he)
    | .inl e₁ =>
      have hle : (Expr.inl (simplify e₁)).redexWeight ≤ (Expr.inl e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_inl]
      exact hasNoMagic_simplifyHead (hasNoMagic_simplify he)
    | .inr e₁ =>
      have hle : (Expr.inr (simplify e₁)).redexWeight ≤ (Expr.inr e₁).redexWeight :=
        simplify_redexWeight_le e₁
      simp only [simplify_inr]
      exact hasNoMagic_simplifyHead (hasNoMagic_simplify he)
    | .matchSum e_s x₀ e₀ x₁ e₁ =>
      simp only [Expr.hasNoMagic_matchSum, Bool.and_eq_true] at he
      have hle : (Expr.matchSum (simplify e_s) x₀ (simplify e₀) x₁ (simplify e₁)).redexWeight ≤
          (Expr.matchSum e_s x₀ e₀ x₁ e₁).redexWeight := by
        have := simplify_redexWeight_le e_s
        have := simplify_redexWeight_le e₀
        have := simplify_redexWeight_le e₁
        simp only [Expr.redexWeight]; omega
      simp only [simplify_matchSum]
      exact hasNoMagic_simplifyHead (by
        simp [hasNoMagic_simplify he.1.1, hasNoMagic_simplify he.1.2, hasNoMagic_simplify he.2])
    | .ite ec et ee =>
      simp only [Expr.hasNoMagic_ite, Bool.and_eq_true] at he
      have hle : (Expr.ite (simplify ec) (simplify et) (simplify ee)).redexWeight ≤
          (Expr.ite ec et ee).redexWeight := by
        have := simplify_redexWeight_le ec
        have := simplify_redexWeight_le et
        have := simplify_redexWeight_le ee
        simp only [Expr.redexWeight]; omega
      simp only [simplify_ite]
      exact hasNoMagic_simplifyHead (by
        simp [hasNoMagic_simplify he.1.1, hasNoMagic_simplify he.1.2, hasNoMagic_simplify he.2])
    | .letIn x e₁ e₂ =>
      simp only [Expr.hasNoMagic_letIn, Bool.and_eq_true] at he
      have hle : (Expr.letIn x (simplify e₁) (simplify e₂)).redexWeight ≤
          (Expr.letIn x e₁ e₂).redexWeight := by
        have := simplify_redexWeight_le e₁; have := simplify_redexWeight_le e₂
        simp only [Expr.redexWeight]; omega
      simp only [simplify_letIn]
      exact hasNoMagic_simplifyHead (by simp [hasNoMagic_simplify he.1, hasNoMagic_simplify he.2])
    | .lam x body =>
      have hle : (Expr.lam x (simplify body)).redexWeight ≤ (Expr.lam x body).redexWeight :=
        simplify_redexWeight_le body
      simp only [simplify_lam]
      exact hasNoMagic_simplifyHead (hasNoMagic_simplify he)
    | .app ef ea =>
      simp only [Expr.hasNoMagic_app, Bool.and_eq_true] at he
      have hle : (Expr.app (simplify ef) (simplify ea)).redexWeight ≤
          (Expr.app ef ea).redexWeight := by
        have := simplify_redexWeight_le ef; have := simplify_redexWeight_le ea
        simp only [Expr.redexWeight]; omega
      simp only [simplify_app]
      exact hasNoMagic_simplifyHead (by simp [hasNoMagic_simplify he.1, hasNoMagic_simplify he.2])
    | .call fn args =>
      have hle : (Expr.call fn (args.map simplify)).redexWeight ≤ (Expr.call fn args).redexWeight :=
        simplify_redexWeightList_le args
      simp only [simplify_call]
      exact hasNoMagic_simplifyHead (hasNoMagicList_map_simplify he)
    | .magic _ _ _ | .ub => simp at he
    | .loop e_init x_acc e_body =>
      simp only [Expr.hasNoMagic_loop, Bool.and_eq_true] at he
      have hle : (Expr.loop (simplify e_init) x_acc (simplify e_body)).redexWeight ≤
          (Expr.loop e_init x_acc e_body).redexWeight := by
        have := simplify_redexWeight_le e_init; have := simplify_redexWeight_le e_body
        simp only [Expr.redexWeight]; omega
      simp only [simplify_loop]
      exact hasNoMagic_simplifyHead (by simp [hasNoMagic_simplify he.1, hasNoMagic_simplify he.2])
  termination_by (e.redexWeight, 1, 2 * e.numNodes)
  decreasing_by
    all_goals
      first
      | exact lex3_of_le₁_lt₂ hle (by omega)
      | exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeight]; omega)
          (by simp only [Expr.numNodes]; omega)

  theorem hasNoMagicList_map_simplify {es : List Expr}
      (hes : Expr.hasNoMagicList es = true) :
      Expr.hasNoMagicList (es.map simplify) = true := by
    match es with
    | [] => rfl
    | e :: es' =>
      have hpos : 0 < e.numNodes := e.numNodes_pos
      simp only [Expr.hasNoMagicList_cons, Bool.and_eq_true] at hes
      simp only [List.map_cons, Expr.hasNoMagicList_cons,
        hasNoMagic_simplify hes.1, hasNoMagicList_map_simplify hes.2, Bool.and_self]
  termination_by (Expr.redexWeightList es, 1, 2 * Expr.numNodesList es + 1)
  decreasing_by
    · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
        (by simp only [Expr.numNodesList]; omega)
    · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
        (by simp only [Expr.numNodesList]; omega)
end

theorem hasNoMagic_simplifyFunDecl {fd : FunDecl} (h : fd.hasNoMagic = true) :
    (simplifyFunDecl fd).hasNoMagic = true :=
  hasNoMagic_simplify h

theorem hasNoMagic_simplifyProg {prog : Prog} (h : prog.hasNoMagic = true) :
    (simplifyProg prog).hasNoMagic = true := by
  simp only [Prog.hasNoMagic, simplifyProg, List.all_map, List.all_eq_true] at h ⊢
  intro fd hmem
  exact hasNoMagic_simplifyFunDecl (h fd hmem)

end LeanDev.HLLC
