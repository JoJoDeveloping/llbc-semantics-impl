import LeanDev.HLLC.Simplifier
import LeanDev.HLLC.Typing

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName)

/-! ## Unused-Variable Helpers for `substVar` and `HasType` -/

mutual
theorem Expr.substVar_of_hasVar_false {x y : Var} {e : Expr}
    (h : e.hasVar x = false) :
    e.substVar x y = e := by
  match e with
  | .val _ => simp [substVar]
  | .var z =>
    simp only [hasVar] at h
    simp [substVar, h]
  | .unop op e =>
    simp only [hasVar] at h
    simp [substVar, substVar_of_hasVar_false h]
  | .binop op e₀ e₁ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [substVar, substVar_of_hasVar_false h.1, substVar_of_hasVar_false h.2]
  | .pair e₀ e₁ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [substVar, substVar_of_hasVar_false h.1, substVar_of_hasVar_false h.2]
  | .fst e =>
    simp only [hasVar] at h
    simp [substVar, substVar_of_hasVar_false h]
  | .snd e =>
    simp only [hasVar] at h
    simp [substVar, substVar_of_hasVar_false h]
  | .inl e =>
    simp only [hasVar] at h
    simp [substVar, substVar_of_hasVar_false h]
  | .inr e =>
    simp only [hasVar] at h
    simp [substVar, substVar_of_hasVar_false h]
  | .matchSum e x₀ e₀ x₁ e₁ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨he, h₀⟩, h₁⟩ := h
    simp only [substVar, substVar_of_hasVar_false he]
    congr 1
    · split
      · rfl
      · rename_i hx₀
        have hx₀' : (x₀ != x) = true := by simpa [bne] using hx₀
        simp only [hx₀', Bool.true_and] at h₀
        exact substVar_of_hasVar_false h₀
    · split
      · rfl
      · rename_i hx₁
        have hx₁' : (x₁ != x) = true := by simpa [bne] using hx₁
        simp only [hx₁', Bool.true_and] at h₁
        exact substVar_of_hasVar_false h₁
  | .ite ec et ee =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    simp [substVar, substVar_of_hasVar_false hc, substVar_of_hasVar_false ht, substVar_of_hasVar_false he]
  | .letIn z e₁ e₂ =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    simp only [substVar, substVar_of_hasVar_false h₁]
    congr 1
    split
    · rfl
    · rename_i hz
      have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h₂
      exact substVar_of_hasVar_false h₂
  | .lam z body =>
    simp only [hasVar] at h
    simp only [substVar]
    congr 1
    split
    · rfl
    · rename_i hz
      have hz' : (z != x) = true := by simpa [bne] using hz
      simp only [hz', Bool.true_and] at h
      exact substVar_of_hasVar_false h
  | .app ef ea =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [substVar, substVar_of_hasVar_false h.1, substVar_of_hasVar_false h.2]
  | .call fn args =>
    simp only [hasVar] at h
    simp only [substVar, substVarList_of_hasVarList_false h]
  | .loop e_init x_acc e_body =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    obtain ⟨hi, hb⟩ := h
    simp only [substVar, substVar_of_hasVar_false hi]
    congr 1
    split
    · rfl
    · rename_i hx
      have hx' : (x_acc != x) = true := by simpa [bne] using hx
      simp only [hx', Bool.true_and] at hb
      exact substVar_of_hasVar_false hb
  | .panic => simp [substVar]

theorem Expr.substVarList_of_hasVarList_false {x y : Var} {es : List Expr}
    (h : Expr.hasVarList x es = false) :
    es.map (·.substVar x y) = es := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [hasVarList, Bool.or_eq_false_iff] at h
    simp [substVar_of_hasVar_false h.1, substVarList_of_hasVarList_false h.2]
end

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
      · subst_vars; have heq := eq_of_beq hx₀; subst heq; exact HasType.subst_shadow he₀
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

/-! ## Stage 1: Head Simplification Typing Preservation -/

private theorem substVar_binder_step {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x y z : Var} {τ_x τ_z τ : Ty} {b : Expr}
    (hb : HasType prog ((z, τ_z) :: Γ₁ ++ (x, τ_x) :: Γ₂) b τ)
    (hsafe : (if z == x then true else if z == y then !b.hasVar x else b.canSubstVar x y) = true)
    (ih : z ≠ x → z ≠ y → b.canSubstVar x y = true →
      HasType prog ((z, τ_z) :: Γ₁ ++ Γ₂) (b.substVar x y) τ) :
    HasType prog ((z, τ_z) :: Γ₁ ++ Γ₂) (if z == x then b else b.substVar x y) τ := by
  split
  · rename_i hzx; have heq := eq_of_beq hzx; subst heq; exact HasType.subst_shadow hb
  · rename_i hzx
    have hzx_f : (z == x) = false := Bool.eq_false_iff.mpr hzx
    simp only [hzx_f, Bool.false_eq_true, ↓reduceIte] at hsafe
    by_cases hzy : z == y
    · simp only [hzy, ↓reduceIte, Bool.not_eq_true'] at hsafe
      rw [Expr.substVar_of_hasVar_false hsafe]
      exact HasType.strengthen_hasVar_false (Γ₁ := (z, τ_z) :: Γ₁) hb hsafe
    · have hzy_f : (z == y) = false := Bool.eq_false_iff.mpr hzy
      simp only [hzy_f, Bool.false_eq_true, ↓reduceIte] at hsafe
      exact ih (by rintro rfl; simp at hzx) (by rintro rfl; simp at hzy) hsafe

mutual
theorem substVar_hasType_aux {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x y : Var} {e : Expr} {τ_x τ : Ty}
    (hnone_x : TyEnv.lookup? Γ₁ x = none)
    (hlook_y : TyEnv.lookup? (Γ₁ ++ Γ₂) y = some τ_x)
    (he : HasType prog (Γ₁ ++ (x, τ_x) :: Γ₂) e τ)
    (hsafe : e.canSubstVar x y = true) :
    HasType prog (Γ₁ ++ Γ₂) (e.substVar x y) τ := by
  match he with
  | .val hv => simp only [Expr.substVar]; exact .val hv
  | .var (x := z) hlook =>
    simp only [Expr.substVar]
    split
    · rename_i hzx; have heq := eq_of_beq hzx; subst heq
      rw [TyEnv.lookup?_middle_eq hnone_x] at hlook; cases hlook; exact .var hlook_y
    · rename_i hzx; have hne : z ≠ x := by rintro rfl; simp at hzx
      apply HasType.var; rw [← TyEnv.lookup?_middle_ne hne]; exact hlook
  | .unop he hop =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .unop (substVar_hasType_aux hnone_x hlook_y he hsafe) hop
  | .binop he₀ he₁ hop =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; simp only [Expr.substVar]
    exact .binop (substVar_hasType_aux hnone_x hlook_y he₀ hsafe.1)
      (substVar_hasType_aux hnone_x hlook_y he₁ hsafe.2) hop
  | .pair he₀ he₁ =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; simp only [Expr.substVar]
    exact .pair (substVar_hasType_aux hnone_x hlook_y he₀ hsafe.1)
      (substVar_hasType_aux hnone_x hlook_y he₁ hsafe.2)
  | .fst he =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .fst (substVar_hasType_aux hnone_x hlook_y he hsafe)
  | .snd he =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .snd (substVar_hasType_aux hnone_x hlook_y he hsafe)
  | .inl he =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .inl (substVar_hasType_aux hnone_x hlook_y he hsafe)
  | .inr he =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .inr (substVar_hasType_aux hnone_x hlook_y he hsafe)
  | .matchSum (x₀ := x₀) (x₁ := x₁) (τ₀ := τ₀) (τ₁ := τ₁) he he₀ he₁ =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; obtain ⟨⟨hs_e, hs₀⟩, hs₁⟩ := hsafe
    simp only [Expr.substVar]
    refine .matchSum (substVar_hasType_aux hnone_x hlook_y he hs_e)
      (substVar_binder_step (Γ₁ := Γ₁) he₀ hs₀ fun hzx hzy hs =>
        substVar_hasType_aux (Γ₁ := (x₀, τ₀) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (by rw [List.cons_append, TyEnv.lookup?_cons_ne hzy]; exact hlook_y) he₀ hs)
      (substVar_binder_step (Γ₁ := Γ₁) he₁ hs₁ fun hzx hzy hs =>
        substVar_hasType_aux (Γ₁ := (x₁, τ₁) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (by rw [List.cons_append, TyEnv.lookup?_cons_ne hzy]; exact hlook_y) he₁ hs)
  | .ite hc ht he =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; obtain ⟨⟨hsc, hst⟩, hse⟩ := hsafe
    simp only [Expr.substVar]
    exact .ite (substVar_hasType_aux hnone_x hlook_y hc hsc)
      (substVar_hasType_aux hnone_x hlook_y ht hst) (substVar_hasType_aux hnone_x hlook_y he hse)
  | .letIn (x := z) (τ₁ := τ₁) he₁ he₂ =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; simp only [Expr.substVar]
    exact .letIn (substVar_hasType_aux hnone_x hlook_y he₁ hsafe.1)
      (substVar_binder_step (Γ₁ := Γ₁) he₂ hsafe.2 fun hzx hzy hs =>
        substVar_hasType_aux (Γ₁ := (z, τ₁) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (by rw [List.cons_append, TyEnv.lookup?_cons_ne hzy]; exact hlook_y) he₂ hs)
  | .lam (x := z) (τ_arg := τ_arg) hbody =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .lam (substVar_binder_step (Γ₁ := Γ₁) hbody hsafe fun hzx hzy hs =>
      substVar_hasType_aux (Γ₁ := (z, τ_arg) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
        (by rw [List.cons_append, TyEnv.lookup?_cons_ne hzy]; exact hlook_y) hbody hs)
  | .app hef hea =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; simp only [Expr.substVar]
    exact .app (substVar_hasType_aux hnone_x hlook_y hef hsafe.1)
      (substVar_hasType_aux hnone_x hlook_y hea hsafe.2)
  | .call hfind hargs =>
    simp only [Expr.canSubstVar] at hsafe; simp only [Expr.substVar]
    exact .call hfind (ArgsHaveType.substVar_aux hnone_x hlook_y hargs hsafe)
  | .loop (x_acc := z) (τ_acc := τ_acc) hinit hbody =>
    simp only [Expr.canSubstVar, Bool.and_eq_true] at hsafe; simp only [Expr.substVar]
    exact .loop (substVar_hasType_aux hnone_x hlook_y hinit hsafe.1)
      (substVar_binder_step (Γ₁ := Γ₁) hbody hsafe.2 fun hzx hzy hs =>
        substVar_hasType_aux (Γ₁ := (z, τ_acc) :: Γ₁) (TyEnv.lookup?_cons_ne_none hzx hnone_x)
          (by rw [List.cons_append, TyEnv.lookup?_cons_ne hzy]; exact hlook_y) hbody hs)
  | .panic => simp only [Expr.substVar]; exact .panic

theorem ArgsHaveType.substVar_aux {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x y : Var} {es : List Expr}
    {τ_x : Ty} {τs : List Ty}
    (hnone_x : TyEnv.lookup? Γ₁ x = none)
    (hlook_y : TyEnv.lookup? (Γ₁ ++ Γ₂) y = some τ_x)
    (hes : ArgsHaveType prog (Γ₁ ++ (x, τ_x) :: Γ₂) es τs)
    (hsafe : (es.map (·.canSubstVar x y)).all id = true) :
    ArgsHaveType prog (Γ₁ ++ Γ₂) (es.map (·.substVar x y)) τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hsafe
    exact .cons (substVar_hasType_aux hnone_x hlook_y he hsafe.1)
      (ArgsHaveType.substVar_aux hnone_x hlook_y hes hsafe.2)
end

theorem substVar_hasType {prog : Prog} {Γ : TyEnv} {x y : Var} {e : Expr} {τ_x τ : Ty}
    (hlook : Γ.lookup? y = some τ_x)
    (he : HasType prog ((x, τ_x) :: Γ) e τ)
    (hsafe : e.canSubstVar x y = true) :
    HasType prog Γ (e.substVar x y) τ :=
  substVar_hasType_aux (Γ₁ := []) rfl hlook he hsafe

theorem substSimple_hasType {prog : Prog} {Γ : TyEnv} {x : Var} {e₁ e₂ e' : Expr} {τ₁ τ₂ : Ty}
    (he₁ : HasType prog Γ e₁ τ₁)
    (he₂ : HasType prog ((x, τ₁) :: Γ) e₂ τ₂)
    (hsubst : Expr.substSimple x e₁ e₂ = some e') :
    HasType prog Γ e' τ₂ := by
  cases e₁ with
  | val v =>
    simp only [Expr.substSimple, Option.some.injEq] at hsubst
    subst hsubst
    cases he₁ with
    | val hv => exact HasType.subst he₂ hv
  | var y =>
    simp only [Expr.substSimple] at hsubst
    split at hsubst
    · rename_i hsafe
      simp only [Option.some.injEq] at hsubst
      subst hsubst
      cases he₁ with
      | var hlook => exact substVar_hasType hlook he₂ hsafe
    · contradiction
  | _ => simp [Expr.substSimple] at hsubst

theorem simplifyHead_hasType {prog : Prog} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ e τ) :
    HasType prog Γ (simplifyHead e) τ := by
  match e with
  | .letIn x e₁ e₂ =>
    cases he with
    | letIn he₁ he₂ =>
      dsimp [simplifyHead]
      split
      · cases hsub : Expr.substSimple x e₁ e₂ with
        | none => exact .letIn he₁ he₂
        | some e' => exact substSimple_hasType he₁ he₂ hsub
      · exact .letIn he₁ he₂
  | .app ef ea =>
    cases ef with
    | lam x body =>
      cases he with
      | app hef hea =>
        cases hef with
        | lam hbody =>
          dsimp [simplifyHead]
          split
          · cases hsub : Expr.substSimple x ea body with
            | none => exact .letIn hea hbody
            | some e' => exact substSimple_hasType hea hbody hsub
          · cases body with
            | var y =>
              dsimp
              split
              · rename_i hyx; have heq := eq_of_beq hyx; subst heq
                cases hbody with
                | var hlook =>
                  simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
                  subst hlook; exact hea
              · exact .app (.lam hbody) hea
            | _ => exact .app (.lam hbody) hea
    | _ => exact he
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .loop _ _ _ | .panic => exact he

/-! ## Stage 2: Recursive Simplifier Typing Preservation -/

mutual
theorem simplify_hasType {prog : Prog} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ e τ) :
    HasType prog Γ (simplify e) τ := by
  match he with
  | .val hv => simp only [simplify]; exact .val hv
  | .var hlook => simp only [simplify]; exact .var hlook
  | .unop he hop =>
    simp only [simplify]; exact simplifyHead_hasType (.unop (simplify_hasType he) hop)
  | .binop he₀ he₁ hop =>
    simp only [simplify]
    exact simplifyHead_hasType (.binop (simplify_hasType he₀) (simplify_hasType he₁) hop)
  | .pair he₀ he₁ =>
    simp only [simplify]
    exact simplifyHead_hasType (.pair (simplify_hasType he₀) (simplify_hasType he₁))
  | .fst he =>
    simp only [simplify]; exact simplifyHead_hasType (.fst (simplify_hasType he))
  | .snd he =>
    simp only [simplify]; exact simplifyHead_hasType (.snd (simplify_hasType he))
  | .inl he =>
    simp only [simplify]; exact simplifyHead_hasType (.inl (simplify_hasType he))
  | .inr he =>
    simp only [simplify]; exact simplifyHead_hasType (.inr (simplify_hasType he))
  | .matchSum he he₀ he₁ =>
    simp only [simplify]
    exact simplifyHead_hasType
      (.matchSum (simplify_hasType he) (simplify_hasType he₀) (simplify_hasType he₁))
  | .ite hc ht he =>
    simp only [simplify]
    exact simplifyHead_hasType
      (.ite (simplify_hasType hc) (simplify_hasType ht) (simplify_hasType he))
  | .letIn he₁ he₂ =>
    simp only [simplify]
    exact simplifyHead_hasType (.letIn (simplify_hasType he₁) (simplify_hasType he₂))
  | .lam hbody =>
    simp only [simplify]; exact simplifyHead_hasType (.lam (simplify_hasType hbody))
  | .app hef hea =>
    simp only [simplify]
    exact simplifyHead_hasType (.app (simplify_hasType hef) (simplify_hasType hea))
  | .call hfind hargs =>
    simp only [simplify]
    exact simplifyHead_hasType (.call hfind (ArgsHaveType.simplify_args hargs))
  | .loop hinit hbody =>
    simp only [simplify]
    exact simplifyHead_hasType (.loop (simplify_hasType hinit) (simplify_hasType hbody))
  | .panic => simp only [simplify]; exact .panic

theorem ArgsHaveType.simplify_args {prog : Prog} {Γ : TyEnv} {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog Γ es τs) :
    ArgsHaveType prog Γ (es.map simplify) τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes => exact .cons (simplify_hasType he) (ArgsHaveType.simplify_args hes)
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
  | .loop hinit hbody =>
    exact .loop (HasType.to_simplifyProg hinit) (HasType.to_simplifyProg hbody)
  | .panic => exact .panic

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

end LeanDev.HLLC
