import LeanDev.HLLC.Typing
import LeanDev.LLBCSharp.SubstAndFrame.IdSubst

namespace LeanDev.LLBCSharp

/-! ## 1. First-Match Binder-Context Lookup (`findLeftIdx?`, `findRightIdx?`, `AlphaVar`) -/

def findLeftIdx? : List (Var × Var) → Var → Option Nat
  | [], _ => none
  | (y₀, _) :: rest, x =>
    if y₀ == x then some 0 else (findLeftIdx? rest x).map Nat.succ

def findRightIdx? : List (Var × Var) → Var → Option Nat
  | [], _ => none
  | (_, y₁) :: rest, x =>
    if y₁ == x then some 0 else (findRightIdx? rest x).map Nat.succ

def AlphaVar (G : List (Var × Var)) (x₀ x₁ : Var) : Prop :=
  ∃ k, findLeftIdx? G x₀ = some k ∧ findRightIdx? G x₁ = some k

@[simp] theorem findLeftIdx?_nil (x : Var) : findLeftIdx? [] x = none := rfl
@[simp] theorem findRightIdx?_nil (x : Var) : findRightIdx? [] x = none := rfl

theorem findRightIdx?_eq_findLeftIdx?_swap (G : List (Var × Var)) (x : Var) :
    findRightIdx? G x = findLeftIdx? (G.map Prod.swap) x := by
  induction G with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y₀, y₁⟩
    simp [findRightIdx?, findLeftIdx?, ih]

theorem findLeftIdx?_eq_findRightIdx?_swap (G : List (Var × Var)) (x : Var) :
    findLeftIdx? G x = findRightIdx? (G.map Prod.swap) x := by
  induction G with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y₀, y₁⟩
    simp [findLeftIdx?, findRightIdx?, ih]

theorem AlphaVar.symm {G : List (Var × Var)} {x₀ x₁ : Var} (h : AlphaVar G x₀ x₁) :
    AlphaVar (G.map Prod.swap) x₁ x₀ := by
  obtain ⟨k, hl, hr⟩ := h
  exact ⟨k, by rwa [← findRightIdx?_eq_findLeftIdx?_swap],
    by rwa [← findLeftIdx?_eq_findRightIdx?_swap]⟩

theorem AlphaVar.not_nil {x₀ x₁ : Var} : ¬ AlphaVar [] x₀ x₁ := by
  rintro ⟨k, hk, _⟩; cases hk

/-! ## 2. Alpha-Equivalence on Values, Expressions, and Results -/

mutual
  inductive AlphaVal : HLLC.Val → HLLC.Val → Prop where
    | lit (l : LeanDev.LLBC.Lit) :
        AlphaVal (.lit l) (.lit l)
    | pair {a₀ b₀ a₁ b₁ : HLLC.Val} :
        AlphaVal a₀ a₁ → AlphaVal b₀ b₁ → AlphaVal (.pair a₀ b₀) (.pair a₁ b₁)
    | inl {v₀ v₁ : HLLC.Val} :
        AlphaVal v₀ v₁ → AlphaVal (.inl v₀) (.inl v₁)
    | inr {v₀ v₁ : HLLC.Val} :
        AlphaVal v₀ v₁ → AlphaVal (.inr v₀) (.inr v₁)
    | lam {x₀ x₁ : Var} {b₀ b₁ : HLLC.Expr} :
        AlphaExpr [(x₀, x₁)] b₀ b₁ → AlphaVal (.lam x₀ b₀) (.lam x₁ b₁)

  inductive AlphaExpr : List (Var × Var) → HLLC.Expr → HLLC.Expr → Prop where
    | val {G : List (Var × Var)} {v₀ v₁ : HLLC.Val} :
        AlphaVal v₀ v₁ → AlphaExpr G (.val v₀) (.val v₁)
    | var {G : List (Var × Var)} {x₀ x₁ : Var} :
        AlphaVar G x₀ x₁ → AlphaExpr G (.var x₀) (.var x₁)
    | unop {G : List (Var × Var)} {op : LeanDev.LLBC.UnOp} {e₀ e₁ : HLLC.Expr} :
        AlphaExpr G e₀ e₁ → AlphaExpr G (.unop op e₀) (.unop op e₁)
    | binop {G : List (Var × Var)} {op : LeanDev.LLBC.BinOp} {a₀ b₀ a₁ b₁ : HLLC.Expr} :
        AlphaExpr G a₀ a₁ → AlphaExpr G b₀ b₁ → AlphaExpr G (.binop op a₀ b₀) (.binop op a₁ b₁)
    | pair {G : List (Var × Var)} {a₀ b₀ a₁ b₁ : HLLC.Expr} :
        AlphaExpr G a₀ a₁ → AlphaExpr G b₀ b₁ → AlphaExpr G (.pair a₀ b₀) (.pair a₁ b₁)
    | fst {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr} :
        AlphaExpr G e₀ e₁ → AlphaExpr G (.fst e₀) (.fst e₁)
    | snd {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr} :
        AlphaExpr G e₀ e₁ → AlphaExpr G (.snd e₀) (.snd e₁)
    | inl {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr} :
        AlphaExpr G e₀ e₁ → AlphaExpr G (.inl e₀) (.inl e₁)
    | inr {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr} :
        AlphaExpr G e₀ e₁ → AlphaExpr G (.inr e₀) (.inr e₁)
    | matchSum {G : List (Var × Var)} {e e' e₀ e₀' e₁ e₁' : HLLC.Expr} {x₀ x₀' x₁ x₁' : Var} :
        AlphaExpr G e e' →
        AlphaExpr ((x₀, x₀') :: G) e₀ e₀' →
        AlphaExpr ((x₁, x₁') :: G) e₁ e₁' →
        AlphaExpr G (.matchSum e x₀ e₀ x₁ e₁) (.matchSum e' x₀' e₀' x₁' e₁')
    | ite {G : List (Var × Var)} {c₀ t₀ e₀ c₁ t₁ e₁ : HLLC.Expr} :
        AlphaExpr G c₀ c₁ → AlphaExpr G t₀ t₁ → AlphaExpr G e₀ e₁ →
        AlphaExpr G (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁)
    | letIn {G : List (Var × Var)} {y₀ y₁ : Var} {a₀ b₀ a₁ b₁ : HLLC.Expr} :
        AlphaExpr G a₀ a₁ → AlphaExpr ((y₀, y₁) :: G) b₀ b₁ →
        AlphaExpr G (.letIn y₀ a₀ b₀) (.letIn y₁ a₁ b₁)
    | lam {G : List (Var × Var)} {y₀ y₁ : Var} {b₀ b₁ : HLLC.Expr} :
        AlphaExpr ((y₀, y₁) :: G) b₀ b₁ → AlphaExpr G (.lam y₀ b₀) (.lam y₁ b₁)
    | app {G : List (Var × Var)} {f₀ a₀ f₁ a₁ : HLLC.Expr} :
        AlphaExpr G f₀ f₁ → AlphaExpr G a₀ a₁ → AlphaExpr G (.app f₀ a₀) (.app f₁ a₁)
    | call {G : List (Var × Var)} {fn : LeanDev.LLBC.FunName} {as₀ as₁ : List HLLC.Expr} :
        AlphaExprList G as₀ as₁ → AlphaExpr G (.call fn as₀) (.call fn as₁)
    | loop {G : List (Var × Var)} {i₀ i₁ : HLLC.Expr} {y₀ y₁ : Var} {b₀ b₁ : HLLC.Expr} :
        AlphaExpr G i₀ i₁ → AlphaExpr ((y₀, y₁) :: G) b₀ b₁ →
        AlphaExpr G (.loop i₀ y₀ b₀) (.loop i₁ y₁ b₁)
    | panic {G : List (Var × Var)} :
        AlphaExpr G .panic .panic

  inductive AlphaExprList : List (Var × Var) → List HLLC.Expr → List HLLC.Expr → Prop where
    | nil {G : List (Var × Var)} :
        AlphaExprList G [] []
    | cons {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr} {es₀ es₁ : List HLLC.Expr} :
        AlphaExpr G e₀ e₁ → AlphaExprList G es₀ es₁ →
        AlphaExprList G (e₀ :: es₀) (e₁ :: es₁)
end

inductive AlphaRes : HLLC.Result → HLLC.Result → Prop where
  | val {v₀ v₁ : HLLC.Val} : AlphaVal v₀ v₁ → AlphaRes (.val v₀) (.val v₁)
  | panic : AlphaRes .panic .panic
  | div : AlphaRes .div .div

inductive AlphaArgsRes : (HLLC.Result ⊕ List HLLC.Val) → (HLLC.Result ⊕ List HLLC.Val) → Prop where
  | inl {r₀ r₁ : HLLC.Result} : AlphaRes r₀ r₁ → AlphaArgsRes (.inl r₀) (.inl r₁)
  | inr {vs₀ vs₁ : List HLLC.Val} : List.Forall₂ AlphaVal vs₀ vs₁ → AlphaArgsRes (.inr vs₀) (.inr vs₁)

/-! ## 3. Symmetry, Reflexivity, and `renameVars` / `applySubst` on Well-Typed Terms -/

mutual
  theorem AlphaVal.symm : ∀ {v₀ v₁ : HLLC.Val}, AlphaVal v₀ v₁ → AlphaVal v₁ v₀
    | _, _, .lit l => .lit l
    | _, _, .pair ha hb => .pair (AlphaVal.symm ha) (AlphaVal.symm hb)
    | _, _, .inl hv => .inl (AlphaVal.symm hv)
    | _, _, .inr hv => .inr (AlphaVal.symm hv)
    | _, _, .lam hb => .lam (AlphaExpr.symm hb)

  theorem AlphaExpr.symm :
      ∀ {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr},
        AlphaExpr G e₀ e₁ → AlphaExpr (G.map Prod.swap) e₁ e₀
    | _, _, _, .val hv => .val (AlphaVal.symm hv)
    | _, _, _, .var hx => .var (AlphaVar.symm hx)
    | _, _, _, .unop he => .unop (AlphaExpr.symm he)
    | _, _, _, .binop ha hb => .binop (AlphaExpr.symm ha) (AlphaExpr.symm hb)
    | _, _, _, .pair ha hb => .pair (AlphaExpr.symm ha) (AlphaExpr.symm hb)
    | _, _, _, .fst he => .fst (AlphaExpr.symm he)
    | _, _, _, .snd he => .snd (AlphaExpr.symm he)
    | _, _, _, .inl he => .inl (AlphaExpr.symm he)
    | _, _, _, .inr he => .inr (AlphaExpr.symm he)
    | _, _, _, .matchSum he he₀ he₁ =>
      .matchSum (AlphaExpr.symm he) (AlphaExpr.symm he₀) (AlphaExpr.symm he₁)
    | _, _, _, .ite hc ht he => .ite (AlphaExpr.symm hc) (AlphaExpr.symm ht) (AlphaExpr.symm he)
    | _, _, _, .letIn ha hb => .letIn (AlphaExpr.symm ha) (AlphaExpr.symm hb)
    | _, _, _, .lam hb => .lam (AlphaExpr.symm hb)
    | _, _, _, .app hf ha => .app (AlphaExpr.symm hf) (AlphaExpr.symm ha)
    | _, _, _, .call has => .call (AlphaExprList.symm has)
    | _, _, _, .loop hi hb => .loop (AlphaExpr.symm hi) (AlphaExpr.symm hb)
    | _, _, _, .panic => .panic

  theorem AlphaExprList.symm :
      ∀ {G : List (Var × Var)} {es₀ es₁ : List HLLC.Expr},
        AlphaExprList G es₀ es₁ → AlphaExprList (G.map Prod.swap) es₁ es₀
    | _, _, _, .nil => .nil
    | _, _, _, .cons he hes => .cons (AlphaExpr.symm he) (AlphaExprList.symm hes)
end

theorem AlphaExpr.symm_nil {e₀ e₁ : HLLC.Expr} (h : AlphaExpr [] e₀ e₁) : AlphaExpr [] e₁ e₀ :=
  AlphaExpr.symm h

theorem AlphaRes.symm {r₀ r₁ : HLLC.Result} (h : AlphaRes r₀ r₁) : AlphaRes r₁ r₀ :=
  match h with
  | .val hv => .val hv.symm
  | .panic => .panic
  | .div => .div

theorem AlphaVar.of_lookup?_renameVars {f : Var → Var} (hf : Function.Injective f)
    {Γ : HLLC.TyEnv} {x : Var} {τ : HLLC.Ty}
    (hlook : HLLC.TyEnv.lookup? Γ x = some τ) :
    AlphaVar (Γ.map (fun (y, _) => (y, f y))) x (f x) := by
  induction Γ with
  | nil => cases hlook
  | cons p rest ih =>
    rcases p with ⟨y, τ'⟩
    by_cases hyx : y = x
    · subst hyx
      exact ⟨0, by simp [findLeftIdx?], by simp [findRightIdx?]⟩
    · have hfy : f y ≠ f x := fun hc => hyx (hf hc)
      simp only [HLLC.TyEnv.lookup?, beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte] at hlook
      obtain ⟨k, hl, hr⟩ := ih hlook
      exact ⟨k + 1,
        by simp [findLeftIdx?, beq_false_of_ne hyx, hl],
        by simp [findRightIdx?, beq_false_of_ne hfy, hr]⟩

mutual
  theorem AlphaExpr.of_hasType_renameVars {prog : HLLC.Prog} {f : Var → Var}
      (hf : Function.Injective f) :
      ∀ {Γ : HLLC.TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty},
        HLLC.HasType prog Γ e τ →
        AlphaExpr (Γ.map (fun (x, _) => (x, f x))) e (e.renameVars f)
    | _, _, _, .val hv => .val (AlphaVal.of_valHasType_renameVars hf hv)
    | _, _, _, .var hlook => .var (AlphaVar.of_lookup?_renameVars hf hlook)
    | _, _, _, .unop he _ => .unop (AlphaExpr.of_hasType_renameVars hf he)
    | _, _, _, .binop he₀ he₁ _ =>
      .binop (AlphaExpr.of_hasType_renameVars hf he₀) (AlphaExpr.of_hasType_renameVars hf he₁)
    | _, _, _, .pair he₀ he₁ =>
      .pair (AlphaExpr.of_hasType_renameVars hf he₀) (AlphaExpr.of_hasType_renameVars hf he₁)
    | _, _, _, .fst he => .fst (AlphaExpr.of_hasType_renameVars hf he)
    | _, _, _, .snd he => .snd (AlphaExpr.of_hasType_renameVars hf he)
    | _, _, _, .inl he => .inl (AlphaExpr.of_hasType_renameVars hf he)
    | _, _, _, .inr he => .inr (AlphaExpr.of_hasType_renameVars hf he)
    | _, _, _, .matchSum he he₀ he₁ =>
      .matchSum (AlphaExpr.of_hasType_renameVars hf he)
        (AlphaExpr.of_hasType_renameVars hf he₀)
        (AlphaExpr.of_hasType_renameVars hf he₁)
    | _, _, _, .ite hc ht he =>
      .ite (AlphaExpr.of_hasType_renameVars hf hc)
        (AlphaExpr.of_hasType_renameVars hf ht)
        (AlphaExpr.of_hasType_renameVars hf he)
    | _, _, _, .letIn he₁ he₂ =>
      .letIn (AlphaExpr.of_hasType_renameVars hf he₁) (AlphaExpr.of_hasType_renameVars hf he₂)
    | _, _, _, .lam hbody => .lam (AlphaExpr.of_hasType_renameVars hf hbody)
    | _, _, _, .app hef hea =>
      .app (AlphaExpr.of_hasType_renameVars hf hef) (AlphaExpr.of_hasType_renameVars hf hea)
    | _, _, _, .call _ hargs => .call (AlphaExprList.of_argsHaveType_renameVars hf hargs)
    | _, _, _, .loop hinit hbody =>
      .loop (AlphaExpr.of_hasType_renameVars hf hinit) (AlphaExpr.of_hasType_renameVars hf hbody)
    | _, _, _, .panic => .panic

  theorem AlphaVal.of_valHasType_renameVars {prog : HLLC.Prog} {f : Var → Var}
      (hf : Function.Injective f) :
      ∀ {v : HLLC.Val} {τ : HLLC.Ty},
        HLLC.ValHasType prog v τ → AlphaVal v (v.renameVars f)
    | _, _, .litBool b => .lit (.bool b)
    | _, _, .litInt n => .lit (.int n)
    | _, _, .litUnit => .lit .unit
    | _, _, .pair hv₀ hv₁ =>
      .pair (AlphaVal.of_valHasType_renameVars hf hv₀) (AlphaVal.of_valHasType_renameVars hf hv₁)
    | _, _, .inl hv => .inl (AlphaVal.of_valHasType_renameVars hf hv)
    | _, _, .inr hv => .inr (AlphaVal.of_valHasType_renameVars hf hv)
    | _, _, .lam hbody => .lam (AlphaExpr.of_hasType_renameVars hf hbody)

  theorem AlphaExprList.of_argsHaveType_renameVars {prog : HLLC.Prog} {f : Var → Var}
      (hf : Function.Injective f) :
      ∀ {Γ : HLLC.TyEnv} {es : List HLLC.Expr} {τs : List HLLC.Ty},
        HLLC.ArgsHaveType prog Γ es τs →
        AlphaExprList (Γ.map (fun (x, _) => (x, f x))) es (HLLC.Expr.renameVarsList f es)
    | _, _, _, .nil => .nil
    | _, _, _, .cons he hes =>
      .cons (AlphaExpr.of_hasType_renameVars hf he)
        (AlphaExprList.of_argsHaveType_renameVars hf hes)
end

theorem AlphaVal.refl_of_valHasType {prog : HLLC.Prog} {v : HLLC.Val} {τ : HLLC.Ty}
    (hv : HLLC.ValHasType prog v τ) : AlphaVal v v := by
  simpa using AlphaVal.of_valHasType_renameVars Function.injective_id hv

theorem AlphaExpr.refl_of_hasType {prog : HLLC.Prog} {Γ : HLLC.TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty}
    (he : HLLC.HasType prog Γ e τ) :
    AlphaExpr (Γ.map (fun (x, _) => (x, x))) e e := by
  simpa using AlphaExpr.of_hasType_renameVars Function.injective_id he

theorem AlphaExpr.of_funWellTyped {prog : HLLC.Prog} {fd : HLLC.FunDecl}
    (hfd : HLLC.FunWellTyped prog fd) :
    AlphaExpr (fd.params.map (fun (x, _) => (x, x))) fd.body fd.body :=
  AlphaExpr.refl_of_hasType hfd

theorem AlphaExpr.of_closed_hasType_renameVars {prog : HLLC.Prog} {f : Var → Var}
    (hf : Function.Injective f) {e : HLLC.Expr} {τ : HLLC.Ty}
    (he : HLLC.HasType prog [] e τ) :
    AlphaExpr [] e (e.renameVars f) :=
  AlphaExpr.of_hasType_renameVars hf he

theorem AlphaExpr.of_closed_hasType_applySubst {prog : HLLC.Prog} {sub : IdSubst}
    (hinj : sub.Injective) {e : HLLC.Expr} {τ : HLLC.Ty}
    (he : HLLC.HasType prog [] e τ) :
    AlphaExpr [] e (e.applySubst sub) :=
  AlphaExpr.of_closed_hasType_renameVars hinj.applyHLLCVar he

theorem AlphaVal.of_valHasType_applySubst {prog : HLLC.Prog} {sub : IdSubst}
    (hinj : sub.Injective) {v : HLLC.Val} {τ : HLLC.Ty}
    (hv : HLLC.ValHasType prog v τ) :
    AlphaVal v (v.applySubst sub) :=
  AlphaVal.of_valHasType_renameVars hinj.applyHLLCVar hv

/-! ## 4. Capture-Free Substitution (`AlphaExpr.subst` & `AlphaExpr.substMany`) -/

private theorem findLeftIdx?_of_mem {G_pre : List (Var × Var)} {z : Var}
    (hmem : z ∈ G_pre.map Prod.fst) :
    ∃ k < G_pre.length, findLeftIdx? G_pre z = some k ∧
      ∀ rest, findLeftIdx? (G_pre ++ rest) z = some k := by
  induction G_pre with
  | nil => nomatch hmem
  | cons p G_pre' ih =>
    rcases p with ⟨y₀, y₁⟩
    by_cases hyz : y₀ = z
    · subst hyz
      exact ⟨0, Nat.zero_lt_succ _, by simp [findLeftIdx?], fun _ => by simp [findLeftIdx?]⟩
    · have hz' : z ∈ G_pre'.map Prod.fst :=
        (List.mem_cons.mp hmem).resolve_left (Ne.symm hyz)
      obtain ⟨k, hk, hl₀, hl_app⟩ := ih hz'
      exact ⟨k + 1, Nat.succ_lt_succ hk,
        by simp [findLeftIdx?, beq_false_of_ne hyz, hl₀],
        fun rest => by simp [findLeftIdx?, beq_false_of_ne hyz, hl_app rest]⟩

private theorem findLeftIdx?_append_of_not_mem {G_pre : List (Var × Var)} {z : Var}
    (hnot : z ∉ G_pre.map Prod.fst) (rest : List (Var × Var)) :
    findLeftIdx? (G_pre ++ rest) z = (findLeftIdx? rest z).map (fun j => G_pre.length + j) := by
  induction G_pre with
  | nil => simp
  | cons p G_pre' ih =>
    rcases p with ⟨y₀, y₁⟩
    have hyz : y₀ ≠ z := fun hc => hnot (List.mem_cons.mpr (.inl hc.symm))
    have hnot' : z ∉ G_pre'.map Prod.fst := fun hc => hnot (List.mem_cons_of_mem _ hc)
    simp only [List.cons_append, findLeftIdx?, beq_false_of_ne hyz, Bool.false_eq_true,
      ↓reduceIte, ih hnot', Option.map_map, List.length_cons]
    congr 1; funext j; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega

private theorem findRightIdx?_of_mem {G_pre : List (Var × Var)} {z : Var}
    (hmem : z ∈ G_pre.map Prod.snd) :
    ∃ k < G_pre.length, findRightIdx? G_pre z = some k ∧
      ∀ rest, findRightIdx? (G_pre ++ rest) z = some k := by
  induction G_pre with
  | nil => nomatch hmem
  | cons p G_pre' ih =>
    rcases p with ⟨y₀, y₁⟩
    by_cases hyz : y₁ = z
    · subst hyz
      exact ⟨0, Nat.zero_lt_succ _, by simp [findRightIdx?], fun _ => by simp [findRightIdx?]⟩
    · have hz' : z ∈ G_pre'.map Prod.snd :=
        (List.mem_cons.mp hmem).resolve_left (Ne.symm hyz)
      obtain ⟨k, hk, hr₀, hr_app⟩ := ih hz'
      exact ⟨k + 1, Nat.succ_lt_succ hk,
        by simp [findRightIdx?, beq_false_of_ne hyz, hr₀],
        fun rest => by simp [findRightIdx?, beq_false_of_ne hyz, hr_app rest]⟩

private theorem findRightIdx?_append_of_not_mem {G_pre : List (Var × Var)} {z : Var}
    (hnot : z ∉ G_pre.map Prod.snd) (rest : List (Var × Var)) :
    findRightIdx? (G_pre ++ rest) z = (findRightIdx? rest z).map (fun j => G_pre.length + j) := by
  induction G_pre with
  | nil => simp
  | cons p G_pre' ih =>
    rcases p with ⟨y₀, y₁⟩
    have hyz : y₁ ≠ z := fun hc => hnot (List.mem_cons.mpr (.inl hc.symm))
    have hnot' : z ∉ G_pre'.map Prod.snd := fun hc => hnot (List.mem_cons_of_mem _ hc)
    simp only [List.cons_append, findRightIdx?, beq_false_of_ne hyz, Bool.false_eq_true,
      ↓reduceIte, ih hnot', Option.map_map, List.length_cons]
    congr 1; funext j; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega

private theorem subst_var_ne {z x : Var} (hne : z ≠ x) (v : HLLC.Val) (P : Prop) [Decidable P] :
    (if P then HLLC.Expr.var z else (HLLC.Expr.var z).subst x v) = .var z := by
  simp [HLLC.Expr.subst, beq_false_of_ne hne]

private theorem subst_var_of_mem {z x : Var} {xs : List Var} (hz : z ∈ xs) (v : HLLC.Val) :
    (if x ∈ xs then HLLC.Expr.var z else (HLLC.Expr.var z).subst x v) = .var z := by
  by_cases hx : x ∈ xs
  · simp [hx]
  · exact subst_var_ne (fun (hc : z = x) => hx (hc ▸ hz)) v _

private theorem AlphaExpr.subst_var (G_pre G : List (Var × Var)) (x₀ x₁ z₀ z₁ : Var)
    {v₀ v₁ : HLLC.Val} (hvar : AlphaVar (G_pre ++ (x₀, x₁) :: G) z₀ z₁)
    (hv : AlphaVal v₀ v₁) :
    AlphaExpr (G_pre ++ G)
      (if x₀ ∈ G_pre.map Prod.fst then .var z₀ else (HLLC.Expr.var z₀).subst x₀ v₀)
      (if x₁ ∈ G_pre.map Prod.snd then .var z₁ else (HLLC.Expr.var z₁).subst x₁ v₁) := by
  obtain ⟨k, hl, hr⟩ := hvar
  by_cases hk : k < G_pre.length
  · have hz₀ : z₀ ∈ G_pre.map Prod.fst := by
      by_cases h : z₀ ∈ G_pre.map Prod.fst
      · exact h
      · exfalso
        rw [findLeftIdx?_append_of_not_mem h] at hl
        cases hrest : findLeftIdx? ((x₀, x₁) :: G) z₀ <;> simp [hrest] at hl
        omega
    have hz₁ : z₁ ∈ G_pre.map Prod.snd := by
      by_cases h : z₁ ∈ G_pre.map Prod.snd
      · exact h
      · exfalso
        rw [findRightIdx?_append_of_not_mem h] at hr
        cases hrest : findRightIdx? ((x₀, x₁) :: G) z₁ <;> simp [hrest] at hr
        omega
    obtain ⟨k₀, _, _, hl_app⟩ := findLeftIdx?_of_mem hz₀
    obtain ⟨k₁, _, _, hr_app⟩ := findRightIdx?_of_mem hz₁
    have hk₀ : k₀ = k := Option.some.inj ((hl_app ((x₀, x₁) :: G)).symm.trans hl)
    have hk₁ : k₁ = k := Option.some.inj ((hr_app ((x₀, x₁) :: G)).symm.trans hr)
    rw [subst_var_of_mem hz₀, subst_var_of_mem hz₁]
    exact .var ⟨k, hk₀ ▸ hl_app G, hk₁ ▸ hr_app G⟩
  · have hnot₀ : z₀ ∉ G_pre.map Prod.fst := by
      intro hz₀
      obtain ⟨k₀, hk₀, _, hl_app⟩ := findLeftIdx?_of_mem hz₀
      rw [hl_app] at hl; cases hl; omega
    have hnot₁ : z₁ ∉ G_pre.map Prod.snd := by
      intro hz₁
      obtain ⟨k₁, hk₁, _, hr_app⟩ := findRightIdx?_of_mem hz₁
      rw [hr_app] at hr; cases hr; omega
    rw [findLeftIdx?_append_of_not_mem hnot₀] at hl
    rw [findRightIdx?_append_of_not_mem hnot₁] at hr
    by_cases hk_eq : k = G_pre.length
    · subst hk_eq
      have hl₀ : findLeftIdx? ((x₀, x₁) :: G) z₀ = some 0 := by
        cases h : findLeftIdx? ((x₀, x₁) :: G) z₀ <;> simp [h] at hl
        exact congrArg some hl
      have hr₀ : findRightIdx? ((x₀, x₁) :: G) z₁ = some 0 := by
        cases h : findRightIdx? ((x₀, x₁) :: G) z₁ <;> simp [h] at hr
        exact congrArg some hr
      have hz₀ : z₀ = x₀ := by
        by_cases hne : z₀ = x₀
        · exact hne
        · exfalso
          simp only [findLeftIdx?, beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte] at hl₀
          cases findLeftIdx? G z₀ <;> simp at hl₀
      have hz₁ : z₁ = x₁ := by
        by_cases hne : z₁ = x₁
        · exact hne
        · exfalso
          simp only [findRightIdx?, beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte] at hr₀
          cases findRightIdx? G z₁ <;> simp at hr₀
      subst hz₀; subst hz₁
      simp only [hnot₀, hnot₁, ↓reduceIte, HLLC.Expr.subst, beq_self_eq_true]
      exact .val hv
    · have hl_succ : findLeftIdx? ((x₀, x₁) :: G) z₀ = some (k - G_pre.length) := by
        cases h : findLeftIdx? ((x₀, x₁) :: G) z₀ <;> simp [h] at hl
        exact congrArg some (by omega)
      have hr_succ : findRightIdx? ((x₀, x₁) :: G) z₁ = some (k - G_pre.length) := by
        cases h : findRightIdx? ((x₀, x₁) :: G) z₁ <;> simp [h] at hr
        exact congrArg some (by omega)
      obtain ⟨m, hm⟩ : ∃ m, k - G_pre.length = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hm] at hl_succ hr_succ
      have hne₀ : z₀ ≠ x₀ := by
        rintro rfl; simp [findLeftIdx?] at hl_succ
      have hne₁ : z₁ ≠ x₁ := by
        rintro rfl; simp [findRightIdx?] at hr_succ
      simp only [findLeftIdx?, beq_false_of_ne (Ne.symm hne₀), Bool.false_eq_true,
        ↓reduceIte] at hl_succ
      simp only [findRightIdx?, beq_false_of_ne (Ne.symm hne₁), Bool.false_eq_true,
        ↓reduceIte] at hr_succ
      have hlG : findLeftIdx? G z₀ = some m := by
        cases h : findLeftIdx? G z₀ <;> simp [h] at hl_succ; exact congrArg some hl_succ
      have hrG : findRightIdx? G z₁ = some m := by
        cases h : findRightIdx? G z₁ <;> simp [h] at hr_succ; exact congrArg some hr_succ
      rw [subst_var_ne hne₀, subst_var_ne hne₁]
      exact .var ⟨G_pre.length + m,
        by simp [findLeftIdx?_append_of_not_mem hnot₀, hlG],
        by simp [findRightIdx?_append_of_not_mem hnot₁, hrG]⟩

private theorem subst_binder_body (x y : Var) (xs : List Var) (b : HLLC.Expr) (v : HLLC.Val) :
    (if x ∈ y :: xs then b else b.subst x v) =
      (if x ∈ xs then b else if y == x then b else b.subst x v) := by
  by_cases hx : x ∈ xs
  · simp [hx]
  · by_cases hyx : y = x
    · subst hyx; simp
    · simp [hx, Ne.symm hyx, beq_false_of_ne hyx]

mutual
  private theorem AlphaExpr.subst_aux :
      ∀ {G_full : List (Var × Var)} {b₀ b₁ : HLLC.Expr},
        AlphaExpr G_full b₀ b₁ →
        ∀ (G_pre G : List (Var × Var)) (x₀ x₁ : Var) {v₀ v₁ : HLLC.Val},
          G_full = G_pre ++ (x₀, x₁) :: G →
          AlphaVal v₀ v₁ →
          AlphaExpr (G_pre ++ G)
            (if x₀ ∈ G_pre.map Prod.fst then b₀ else b₀.subst x₀ v₀)
            (if x₁ ∈ G_pre.map Prod.snd then b₁ else b₁.subst x₁ v₁)
    | _, _, _, .val hw, G_pre, _, x₀, x₁, _, _, _, _ => by
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.val hw
    | _, _, _, .var hvar, G_pre, G, x₀, x₁, _, _, hG, hv => by
      subst hG
      exact AlphaExpr.subst_var G_pre G x₀ x₁ _ _ hvar hv
    | _, _, _, .unop he, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ih := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.unop ih
    | _, _, _, .binop ha hb, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have iha := AlphaExpr.subst_aux ha G_pre G x₀ x₁ hG hv
      have ihb := AlphaExpr.subst_aux hb G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.binop iha ihb
    | _, _, _, .pair ha hb, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have iha := AlphaExpr.subst_aux ha G_pre G x₀ x₁ hG hv
      have ihb := AlphaExpr.subst_aux hb G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.pair iha ihb
    | _, _, _, .fst he, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ih := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.fst ih
    | _, _, _, .snd he, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ih := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.snd ih
    | _, _, _, .inl he, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ih := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.inl ih
    | _, _, _, .inr he, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ih := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.inr ih
    | _, _, _, .matchSum he he₀ he₁, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihe := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      have ih₀ := AlphaExpr.subst_aux he₀ ((_, _) :: G_pre) G x₀ x₁ (congrArg (_ :: ·) hG) hv
      have ih₁ := AlphaExpr.subst_aux he₁ ((_, _) :: G_pre) G x₀ x₁ (congrArg (_ :: ·) hG) hv
      simp only [List.map_cons, subst_binder_body, List.cons_append] at ih₀ ih₁
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.matchSum ihe ih₀ ih₁
    | _, _, _, .ite hc ht he, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihc := AlphaExpr.subst_aux hc G_pre G x₀ x₁ hG hv
      have iht := AlphaExpr.subst_aux ht G_pre G x₀ x₁ hG hv
      have ihe := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.ite ihc iht ihe
    | _, _, _, .letIn ha hb, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have iha := AlphaExpr.subst_aux ha G_pre G x₀ x₁ hG hv
      have ihb := AlphaExpr.subst_aux hb ((_, _) :: G_pre) G x₀ x₁ (congrArg (_ :: ·) hG) hv
      simp only [List.map_cons, subst_binder_body, List.cons_append] at ihb
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.letIn iha ihb
    | _, _, _, .lam hb, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihb := AlphaExpr.subst_aux hb ((_, _) :: G_pre) G x₀ x₁ (congrArg (_ :: ·) hG) hv
      simp only [List.map_cons, subst_binder_body, List.cons_append] at ihb
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.lam ihb
    | _, _, _, .app hf ha, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihf := AlphaExpr.subst_aux hf G_pre G x₀ x₁ hG hv
      have iha := AlphaExpr.subst_aux ha G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.app ihf iha
    | _, _, _, .call has, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihas := AlphaExprList.subst_aux has G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.call ihas
    | _, _, _, .loop hi hb, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihi := AlphaExpr.subst_aux hi G_pre G x₀ x₁ hG hv
      have ihb := AlphaExpr.subst_aux hb ((_, _) :: G_pre) G x₀ x₁ (congrArg (_ :: ·) hG) hv
      simp only [List.map_cons, subst_binder_body, List.cons_append] at ihb
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.loop ihi ihb
    | _, _, _, .panic, G_pre, _, x₀, x₁, _, _, _, _ => by
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.subst] using AlphaExpr.panic

  private theorem AlphaExprList.subst_aux :
      ∀ {G_full : List (Var × Var)} {es₀ es₁ : List HLLC.Expr},
        AlphaExprList G_full es₀ es₁ →
        ∀ (G_pre G : List (Var × Var)) (x₀ x₁ : Var) {v₀ v₁ : HLLC.Val},
          G_full = G_pre ++ (x₀, x₁) :: G →
          AlphaVal v₀ v₁ →
          AlphaExprList (G_pre ++ G)
            (if x₀ ∈ G_pre.map Prod.fst then es₀ else HLLC.Expr.substList x₀ v₀ es₀)
            (if x₁ ∈ G_pre.map Prod.snd then es₁ else HLLC.Expr.substList x₁ v₁ es₁)
    | _, _, _, .nil, G_pre, _, x₀, x₁, _, _, _, _ => by
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.substList] using AlphaExprList.nil
    | _, _, _, .cons he hes, G_pre, G, x₀, x₁, _, _, hG, hv => by
      have ihe := AlphaExpr.subst_aux he G_pre G x₀ x₁ hG hv
      have ihes := AlphaExprList.subst_aux hes G_pre G x₀ x₁ hG hv
      by_cases hx₀ : x₀ ∈ G_pre.map Prod.fst <;> by_cases hx₁ : x₁ ∈ G_pre.map Prod.snd <;>
        simpa [hx₀, hx₁, HLLC.Expr.substList] using AlphaExprList.cons ihe ihes
end

theorem AlphaExpr.subst_prefix {G_pre G : List (Var × Var)} {x₀ x₁ : Var}
    {b₀ b₁ : HLLC.Expr} {v₀ v₁ : HLLC.Val}
    (hα : AlphaExpr (G_pre ++ (x₀, x₁) :: G) b₀ b₁) (hv : AlphaVal v₀ v₁) :
    AlphaExpr (G_pre ++ G)
      (if x₀ ∈ G_pre.map Prod.fst then b₀ else b₀.subst x₀ v₀)
      (if x₁ ∈ G_pre.map Prod.snd then b₁ else b₁.subst x₁ v₁) :=
  AlphaExpr.subst_aux hα G_pre G x₀ x₁ rfl hv

theorem AlphaExpr.subst {G : List (Var × Var)} {x₀ x₁ : Var}
    {b₀ b₁ : HLLC.Expr} {v₀ v₁ : HLLC.Val}
    (hα : AlphaExpr ((x₀, x₁) :: G) b₀ b₁) (hv : AlphaVal v₀ v₁) :
    AlphaExpr G (b₀.subst x₀ v₀) (b₁.subst x₁ v₁) := by
  simpa using AlphaExpr.subst_prefix (G_pre := []) hα hv

theorem AlphaExpr.substMany {G : List (Var × Var)} {xs₀ xs₁ : List Var}
    {vs₀ vs₁ : List HLLC.Val} {b₀ b₁ : HLLC.Expr}
    (hα : AlphaExpr (xs₀.zip xs₁ ++ G) b₀ b₁)
    (hlen₀ : xs₀.length = vs₀.length)
    (hlen₁ : xs₁.length = vs₁.length)
    (hvs : List.Forall₂ AlphaVal vs₀ vs₁) :
    AlphaExpr G (b₀.substMany (xs₀.zip vs₀)) (b₁.substMany (xs₁.zip vs₁)) := by
  induction hvs generalizing xs₀ xs₁ b₀ b₁ with
  | nil =>
    cases xs₀ with
    | nil =>
      cases xs₁ with
      | nil => simpa [HLLC.Expr.substMany] using hα
      | cons _ _ => cases hlen₁
    | cons _ _ => cases hlen₀
  | cons hv hvs' ih =>
    cases xs₀ with
    | nil => cases hlen₀
    | cons x₀ xs₀' =>
      cases xs₁ with
      | nil => cases hlen₁
      | cons x₁ xs₁' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen₀ hlen₁
        simp only [List.zip_cons_cons, List.cons_append] at hα
        simp only [List.zip_cons_cons, HLLC.Expr.substMany, List.foldl_cons]
        exact ih (AlphaExpr.subst hα hv) hlen₀ hlen₁

/-! ## 5. Typing Preservation (`AlphaVal.preserves_valHasType`) & Big-Step Simulation (`AlphaExpr.stepEval`) -/

inductive AlphaCtx : List (Var × Var) → HLLC.TyEnv → HLLC.TyEnv → Prop where
  | nil : AlphaCtx [] [] []
  | cons {x₀ x₁ : Var} {τ : HLLC.Ty} {G : List (Var × Var)} {Γ₀ Γ₁ : HLLC.TyEnv} :
      AlphaCtx G Γ₀ Γ₁ →
      AlphaCtx ((x₀, x₁) :: G) ((x₀, τ) :: Γ₀) ((x₁, τ) :: Γ₁)

theorem AlphaCtx.lookup? {G : List (Var × Var)} {Γ₀ Γ₁ : HLLC.TyEnv}
    (hctx : AlphaCtx G Γ₀ Γ₁) {x₀ x₁ : Var} {τ : HLLC.Ty}
    (hvar : AlphaVar G x₀ x₁) (hlook₀ : HLLC.TyEnv.lookup? Γ₀ x₀ = some τ) :
    HLLC.TyEnv.lookup? Γ₁ x₁ = some τ := by
  obtain ⟨k, hl, hr⟩ := hvar
  induction hctx generalizing k with
  | nil => cases hl
  | @cons y₀ y₁ τ_h G' Γ₀' Γ₁' _ ih =>
    cases k with
    | zero =>
      have hy₀ : (y₀ == x₀) = true := by
        cases h : y₀ == x₀
        · simp only [findLeftIdx?, h, Bool.false_eq_true, ↓reduceIte] at hl
          cases findLeftIdx? G' x₀ <;> simp at hl
        · rfl
      have hy₁ : (y₁ == x₁) = true := by
        cases h : y₁ == x₁
        · simp only [findRightIdx?, h, Bool.false_eq_true, ↓reduceIte] at hr
          cases findRightIdx? G' x₁ <;> simp at hr
        · rfl
      simp only [HLLC.TyEnv.lookup?, hy₀, ↓reduceIte] at hlook₀
      simp only [HLLC.TyEnv.lookup?, hy₁, ↓reduceIte, hlook₀]
    | succ k' =>
      have hy₀ : (y₀ == x₀) = false := by
        cases h : y₀ == x₀
        · rfl
        · simp [findLeftIdx?, h] at hl
      have hy₁ : (y₁ == x₁) = false := by
        cases h : y₁ == x₁
        · rfl
        · simp [findRightIdx?, h] at hr
      simp only [findLeftIdx?, hy₀, Bool.false_eq_true, ↓reduceIte] at hl
      simp only [findRightIdx?, hy₁, Bool.false_eq_true, ↓reduceIte] at hr
      have hl' : findLeftIdx? G' x₀ = some k' := by
        cases h : findLeftIdx? G' x₀ <;> simp [h] at hl; exact congrArg some hl
      have hr' : findRightIdx? G' x₁ = some k' := by
        cases h : findRightIdx? G' x₁ <;> simp [h] at hr; exact congrArg some hr
      simp only [HLLC.TyEnv.lookup?, hy₀, hy₁, Bool.false_eq_true, ↓reduceIte] at hlook₀ ⊢
      exact ih hlook₀ k' hl' hr'

mutual
  theorem AlphaVal.preserves_valHasType {prog : HLLC.Prog} :
      ∀ {v₀ v₁ : HLLC.Val} {τ : HLLC.Ty},
        AlphaVal v₀ v₁ → HLLC.ValHasType prog v₀ τ → HLLC.ValHasType prog v₁ τ
    | _, _, _, .lit _, hty => hty
    | _, _, _, .pair ha hb, .pair hta htb =>
      .pair (AlphaVal.preserves_valHasType ha hta) (AlphaVal.preserves_valHasType hb htb)
    | _, _, _, .inl hv, .inl htv => .inl (AlphaVal.preserves_valHasType hv htv)
    | _, _, _, .inr hv, .inr htv => .inr (AlphaVal.preserves_valHasType hv htv)
    | _, _, _, .lam hb, .lam htb =>
      .lam (AlphaExpr.preserves_hasType hb (.cons .nil) htb)

  theorem AlphaExpr.preserves_hasType {prog : HLLC.Prog} :
      ∀ {G : List (Var × Var)} {e₀ e₁ : HLLC.Expr} {Γ₀ Γ₁ : HLLC.TyEnv} {τ : HLLC.Ty},
        AlphaExpr G e₀ e₁ → AlphaCtx G Γ₀ Γ₁ →
        HLLC.HasType prog Γ₀ e₀ τ → HLLC.HasType prog Γ₁ e₁ τ
    | _, _, _, _, _, _, .val hv, _, .val htv =>
      .val (AlphaVal.preserves_valHasType hv htv)
    | _, _, _, _, _, _, .var hx, hctx, .var hlook =>
      .var (hctx.lookup? hx hlook)
    | _, _, _, _, _, _, .unop he, hctx, .unop hte hop =>
      .unop (AlphaExpr.preserves_hasType he hctx hte) hop
    | _, _, _, _, _, _, .binop ha hb, hctx, .binop hta htb hop =>
      .binop (AlphaExpr.preserves_hasType ha hctx hta) (AlphaExpr.preserves_hasType hb hctx htb) hop
    | _, _, _, _, _, _, .pair ha hb, hctx, .pair hta htb =>
      .pair (AlphaExpr.preserves_hasType ha hctx hta) (AlphaExpr.preserves_hasType hb hctx htb)
    | _, _, _, _, _, _, .fst he, hctx, .fst hte =>
      .fst (AlphaExpr.preserves_hasType he hctx hte)
    | _, _, _, _, _, _, .snd he, hctx, .snd hte =>
      .snd (AlphaExpr.preserves_hasType he hctx hte)
    | _, _, _, _, _, _, .inl he, hctx, .inl hte =>
      .inl (AlphaExpr.preserves_hasType he hctx hte)
    | _, _, _, _, _, _, .inr he, hctx, .inr hte =>
      .inr (AlphaExpr.preserves_hasType he hctx hte)
    | _, _, _, _, _, _, .matchSum he he₀ he₁, hctx, .matchSum hte hte₀ hte₁ =>
      .matchSum (AlphaExpr.preserves_hasType he hctx hte)
        (AlphaExpr.preserves_hasType he₀ (.cons hctx) hte₀)
        (AlphaExpr.preserves_hasType he₁ (.cons hctx) hte₁)
    | _, _, _, _, _, _, .ite hc ht he, hctx, .ite htc htt hte =>
      .ite (AlphaExpr.preserves_hasType hc hctx htc)
        (AlphaExpr.preserves_hasType ht hctx htt)
        (AlphaExpr.preserves_hasType he hctx hte)
    | _, _, _, _, _, _, .letIn ha hb, hctx, .letIn hta htb =>
      .letIn (AlphaExpr.preserves_hasType ha hctx hta)
        (AlphaExpr.preserves_hasType hb (.cons hctx) htb)
    | _, _, _, _, _, _, .lam hb, hctx, .lam htb =>
      .lam (AlphaExpr.preserves_hasType hb (.cons hctx) htb)
    | _, _, _, _, _, _, .app hf ha, hctx, .app htf hta =>
      .app (AlphaExpr.preserves_hasType hf hctx htf) (AlphaExpr.preserves_hasType ha hctx hta)
    | _, _, _, _, _, _, .call has, hctx, .call hfind htas =>
      .call hfind (AlphaExprList.preserves_argsHaveType has hctx htas)
    | _, _, _, _, _, _, .loop hi hb, hctx, .loop hti htb =>
      .loop (AlphaExpr.preserves_hasType hi hctx hti)
        (AlphaExpr.preserves_hasType hb (.cons hctx) htb)
    | _, _, _, _, _, _, .panic, _, .panic => .panic

  theorem AlphaExprList.preserves_argsHaveType {prog : HLLC.Prog} :
      ∀ {G : List (Var × Var)} {es₀ es₁ : List HLLC.Expr}
        {Γ₀ Γ₁ : HLLC.TyEnv} {τs : List HLLC.Ty},
        AlphaExprList G es₀ es₁ → AlphaCtx G Γ₀ Γ₁ →
        HLLC.ArgsHaveType prog Γ₀ es₀ τs → HLLC.ArgsHaveType prog Γ₁ es₁ τs
    | _, _, _, _, _, _, .nil, _, .nil => .nil
    | _, _, _, _, _, _, .cons he hes, hctx, .cons hte htes =>
      .cons (AlphaExpr.preserves_hasType he hctx hte)
        (AlphaExprList.preserves_argsHaveType hes hctx htes)
end

theorem AlphaExpr.preserves_closed_hasType {prog : HLLC.Prog} {e₀ e₁ : HLLC.Expr} {τ : HLLC.Ty}
    (hα : AlphaExpr [] e₀ e₁) (hty : HLLC.HasType prog [] e₀ τ) :
    HLLC.HasType prog [] e₁ τ :=
  AlphaExpr.preserves_hasType hα .nil hty

theorem AlphaVal.lit_left_eq {l : LeanDev.LLBC.Lit} {v₁ : HLLC.Val}
    (h : AlphaVal (.lit l) v₁) : v₁ = .lit l := by
  cases h; rfl

theorem AlphaVal.lit_right_eq {v₀ : HLLC.Val} {l : LeanDev.LLBC.Lit}
    (h : AlphaVal v₀ (.lit l)) : v₀ = .lit l := by
  cases h; rfl

theorem AlphaVal.evalUnOp {op : LeanDev.LLBC.UnOp} {v₀ v₁ v' : HLLC.Val}
    (hv : AlphaVal v₀ v₁) (hop : HLLC.evalUnOp op v₀ = some v') :
    HLLC.evalUnOp op v₁ = some v' ∧ AlphaVal v' v' := by
  cases hv with
  | lit l =>
    refine ⟨hop, ?_⟩
    cases op <;> cases l <;> simp [HLLC.evalUnOp] at hop
    all_goals subst hop; exact .lit _
  | pair _ _ | inl _ | inr _ | lam _ => cases op <;> cases hop

theorem AlphaVal.evalBinOp {op : LeanDev.LLBC.BinOp} {a₀ b₀ a₁ b₁ v' : HLLC.Val}
    (ha : AlphaVal a₀ a₁) (hb : AlphaVal b₀ b₁)
    (hop : HLLC.evalBinOp op a₀ b₀ = some v') :
    HLLC.evalBinOp op a₁ b₁ = some v' ∧ AlphaVal v' v' := by
  cases ha with
  | lit l₀ =>
    cases hb with
    | lit l₁ =>
      refine ⟨hop, ?_⟩
      cases op <;> cases l₀ <;> cases l₁ <;> simp [HLLC.evalBinOp] at hop
      all_goals subst hop; exact .lit _
    | pair _ _ | inl _ | inr _ | lam _ => cases op <;> cases l₀ <;> cases hop
  | pair _ _ | inl _ | inr _ | lam _ => cases op <;> cases hop

theorem AlphaRes.isAbort {r₀ r₁ : HLLC.Result} (h : AlphaRes r₀ r₁)
    (hab : r₀.isAbort) : r₁.isAbort := by
  cases h with
  | val _ => cases hab
  | panic | div => trivial

private theorem zip_self_fst_eq_map {β : Type} (ps : List (Var × β)) :
    (ps.map Prod.fst).zip (ps.map Prod.fst) = ps.map (fun (x, _) => (x, x)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨x, _⟩; simp [ih]

private theorem forall₂_length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

mutual
  private theorem AlphaExpr.stepEval_aux {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog) :
      ∀ {n : Nat} {e₀ : HLLC.Expr} {res₀ : HLLC.Result},
        HLLC.StepEval prog n e₀ res₀ →
        ∀ {e₁ : HLLC.Expr}, AlphaExpr [] e₀ e₁ →
          ∃ res₁, HLLC.StepEval prog n e₁ res₁ ∧ AlphaRes res₀ res₁
    | _, _, _, .zero _, e₁, _ => ⟨.div, .zero e₁, .div⟩
    | _, _, _, .val n _, _, .val hv => ⟨.val _, .val n _, .val hv⟩
    | _, _, _, .lam n _ _, _, .lam hb => ⟨.val (.lam _ _), .lam n _ _, .val (.lam hb)⟩
    | _, _, _, .panic n, _, .panic => ⟨.panic, .panic n, .panic⟩
    | _, _, _, .unopVal he₀ hop, _, .unop he_α => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hv =>
      obtain ⟨hop₁, hv'⟩ := hv.evalUnOp hop
      exact ⟨.val _, .unopVal he₁ hop₁, .val hv'⟩
    | _, _, _, .unopAbort he₀ hab, _, .unop he_α => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .unopAbort he₁ (hres.isAbort hab), hres⟩
    | _, _, _, .binopVal ha₀ hb₀ hop, _, .binop ha_α hb_α => by
      obtain ⟨_, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      obtain ⟨_, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ hb_α
      cases hra with | val hva =>
      cases hrb with | val hvb =>
      obtain ⟨hop₁, hv'⟩ := hva.evalBinOp hvb hop
      exact ⟨.val _, .binopVal ha₁ hb₁ hop₁, .val hv'⟩
    | _, _, _, .binopAbortLeft ha₀ hab, _, .binop ha_α _ => by
      obtain ⟨res₁, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      exact ⟨res₁, .binopAbortLeft ha₁ (hra.isAbort hab), hra⟩
    | _, _, _, .binopAbortRight ha₀ hb₀ hab, _, .binop ha_α hb_α => by
      obtain ⟨_, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      obtain ⟨res₁, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ hb_α
      cases hra with | val _ =>
      exact ⟨res₁, .binopAbortRight ha₁ hb₁ (hrb.isAbort hab), hrb⟩
    | _, _, _, .pairVal ha₀ hb₀, _, .pair ha_α hb_α => by
      obtain ⟨_, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      obtain ⟨_, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ hb_α
      cases hra with | val hva =>
      cases hrb with | val hvb =>
      exact ⟨.val (.pair _ _), .pairVal ha₁ hb₁, .val (.pair hva hvb)⟩
    | _, _, _, .pairAbortLeft ha₀ hab, _, .pair ha_α _ => by
      obtain ⟨res₁, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      exact ⟨res₁, .pairAbortLeft ha₁ (hra.isAbort hab), hra⟩
    | _, _, _, .pairAbortRight ha₀ hb₀ hab, _, .pair ha_α hb_α => by
      obtain ⟨_, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      obtain ⟨res₁, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ hb_α
      cases hra with | val _ =>
      exact ⟨res₁, .pairAbortRight ha₁ hb₁ (hrb.isAbort hab), hrb⟩
    | _, _, _, .fstVal he₀, _, .fst he_α => by
      obtain ⟨_, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hvp =>
      cases hvp with | pair hva _ =>
      exact ⟨.val _, .fstVal he₁, .val hva⟩
    | _, _, _, .fstAbort he₀ hab, _, .fst he_α => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .fstAbort he₁ (hres.isAbort hab), hres⟩
    | _, _, _, .sndVal he₀, _, .snd he_α => by
      obtain ⟨_, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hvp =>
      cases hvp with | pair _ hvb =>
      exact ⟨.val _, .sndVal he₁, .val hvb⟩
    | _, _, _, .sndAbort he₀ hab, _, .snd he_α => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .sndAbort he₁ (hres.isAbort hab), hres⟩
    | _, _, _, .inlVal he₀, _, .inl he_α => by
      obtain ⟨_, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hv =>
      exact ⟨.val (.inl _), .inlVal he₁, .val (.inl hv)⟩
    | _, _, _, .inlAbort he₀ hab, _, .inl he_α => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .inlAbort he₁ (hres.isAbort hab), hres⟩
    | _, _, _, .inrVal he₀, _, .inr he_α => by
      obtain ⟨_, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hv =>
      exact ⟨.val (.inr _), .inrVal he₁, .val (.inr hv)⟩
    | _, _, _, .inrAbort he₀ hab, _, .inr he_α => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .inrAbort he₁ (hres.isAbort hab), hres⟩
    | _, _, _, .matchInl he₀ hbr₀, _, .matchSum he_α hl_α _ => by
      obtain ⟨_, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hvs =>
      cases hvs with | inl hv =>
      obtain ⟨res₁, hbr₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hbr₀ (AlphaExpr.subst hl_α hv)
      exact ⟨res₁, .matchInl he₁ hbr₁, hrb⟩
    | _, _, _, .matchInr he₀ hbr₀, _, .matchSum he_α _ hr_α => by
      obtain ⟨_, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      cases hres with | val hvs =>
      cases hvs with | inr hv =>
      obtain ⟨res₁, hbr₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hbr₀ (AlphaExpr.subst hr_α hv)
      exact ⟨res₁, .matchInr he₁ hbr₁, hrb⟩
    | _, _, _, .matchAbort he₀ hab, _, .matchSum he_α _ _ => by
      obtain ⟨res₁, he₁, hres⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .matchAbort he₁ (hres.isAbort hab), hres⟩
    | _, _, _, .iteTrue hc₀ ht₀, _, .ite hc_α ht_α _ => by
      obtain ⟨_, hc₁, hrc⟩ := AlphaExpr.stepEval_aux hprog hc₀ hc_α
      cases hrc with | val hvc =>
      cases hvc.lit_left_eq
      obtain ⟨res₁, ht₁, hrt⟩ := AlphaExpr.stepEval_aux hprog ht₀ ht_α
      exact ⟨res₁, .iteTrue hc₁ ht₁, hrt⟩
    | _, _, _, .iteFalse hc₀ he₀, _, .ite hc_α _ he_α => by
      obtain ⟨_, hc₁, hrc⟩ := AlphaExpr.stepEval_aux hprog hc₀ hc_α
      cases hrc with | val hvc =>
      cases hvc.lit_left_eq
      obtain ⟨res₁, he₁, hre⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨res₁, .iteFalse hc₁ he₁, hre⟩
    | _, _, _, .iteAbort hc₀ hab, _, .ite hc_α _ _ => by
      obtain ⟨res₁, hc₁, hrc⟩ := AlphaExpr.stepEval_aux hprog hc₀ hc_α
      exact ⟨res₁, .iteAbort hc₁ (hrc.isAbort hab), hrc⟩
    | _, _, _, .letVal ha₀ hb₀, _, .letIn ha_α hb_α => by
      obtain ⟨_, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      cases hra with | val hva =>
      obtain ⟨res₁, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ (AlphaExpr.subst hb_α hva)
      exact ⟨res₁, .letVal ha₁ hb₁, hrb⟩
    | _, _, _, .letAbort ha₀ hab, _, .letIn ha_α _ => by
      obtain ⟨res₁, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      exact ⟨res₁, .letAbort ha₁ (hra.isAbort hab), hra⟩
    | _, _, _, .appVal hf₀ ha₀ hb₀, _, .app hf_α ha_α => by
      obtain ⟨_, hf₁, hrf⟩ := AlphaExpr.stepEval_aux hprog hf₀ hf_α
      obtain ⟨_, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      cases hrf with | val hvf =>
      cases hvf with | lam hb_α =>
      cases hra with | val hva =>
      obtain ⟨res₁, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ (AlphaExpr.subst hb_α hva)
      exact ⟨res₁, .appVal hf₁ ha₁ hb₁, hrb⟩
    | _, _, _, .appAbortFn hf₀ hab, _, .app hf_α _ => by
      obtain ⟨res₁, hf₁, hrf⟩ := AlphaExpr.stepEval_aux hprog hf₀ hf_α
      exact ⟨res₁, .appAbortFn hf₁ (hrf.isAbort hab), hrf⟩
    | _, _, _, .appAbortArg hf₀ ha₀ hab, _, .app hf_α ha_α => by
      obtain ⟨_, hf₁, hrf⟩ := AlphaExpr.stepEval_aux hprog hf₀ hf_α
      obtain ⟨res₁, ha₁, hra⟩ := AlphaExpr.stepEval_aux hprog ha₀ ha_α
      cases hrf with | val _ =>
      exact ⟨res₁, .appAbortArg hf₁ ha₁ (hra.isAbort hab), hra⟩
    | _, _, _, @HLLC.StepEval.callVal _ _ _ _ fd _ _ hargs₀ hfind hlen₀ hbody₀, _, .call hargs_α => by
      obtain ⟨_, hargs₁, hr_args⟩ := AlphaExprList.stepEvalArgs_aux hprog hargs₀ hargs_α
      cases hr_args with | inr hvs =>
      have hmem : fd ∈ prog := List.mem_of_find?_eq_some hfind
      have hfd_α : AlphaExpr ((fd.params.map Prod.fst).zip (fd.params.map Prod.fst) ++ [])
          fd.body fd.body := by
        rw [List.append_nil, zip_self_fst_eq_map]
        exact AlphaExpr.of_funWellTyped (hprog fd hmem)
      have hlen_fst : (fd.params.map Prod.fst).length = fd.params.length := List.length_map _
      have hlen₁ : fd.params.length = _ := hlen₀.trans (forall₂_length_eq hvs)
      have hsub_α := AlphaExpr.substMany hfd_α (hlen_fst.trans hlen₀) (hlen_fst.trans hlen₁) hvs
      obtain ⟨res₁, hbody₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hbody₀ hsub_α
      exact ⟨res₁, .callVal hargs₁ hfind hlen₁ hbody₁, hrb⟩
    | _, _, _, .callAbortArgs hargs₀, _, .call hargs_α => by
      obtain ⟨_, hargs₁, hr_args⟩ := AlphaExprList.stepEvalArgs_aux hprog hargs₀ hargs_α
      cases hr_args with | inl hres =>
      exact ⟨_, .callAbortArgs hargs₁, hres⟩
    | _, _, _, .loopBreak hi₀ hb₀, _, .loop hi_α hb_α => by
      obtain ⟨_, hi₁, hri⟩ := AlphaExpr.stepEval_aux hprog hi₀ hi_α
      cases hri with | val hvi =>
      obtain ⟨_, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ (AlphaExpr.subst hb_α hvi)
      cases hrb with | val hvs =>
      cases hvs with | inr hvo =>
      exact ⟨.val _, .loopBreak hi₁ hb₁, .val hvo⟩
    | _, _, _, .loopContinue hi₀ hb₀ hrest₀, _, .loop hi_α hb_α => by
      obtain ⟨_, hi₁, hri⟩ := AlphaExpr.stepEval_aux hprog hi₀ hi_α
      cases hri with | val hvi =>
      obtain ⟨_, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ (AlphaExpr.subst hb_α hvi)
      cases hrb with | val hvs =>
      cases hvs with | inl hvn =>
      obtain ⟨res₁, hrest₁, hrr⟩ :=
        AlphaExpr.stepEval_aux hprog hrest₀ (.loop (.val hvn) hb_α)
      exact ⟨res₁, .loopContinue hi₁ hb₁ hrest₁, hrr⟩
    | _, _, _, .loopInitAbort hi₀ hab, _, .loop hi_α _ => by
      obtain ⟨res₁, hi₁, hri⟩ := AlphaExpr.stepEval_aux hprog hi₀ hi_α
      exact ⟨res₁, .loopInitAbort hi₁ (hri.isAbort hab), hri⟩
    | _, _, _, .loopBodyAbort hi₀ hb₀ hab, _, .loop hi_α hb_α => by
      obtain ⟨_, hi₁, hri⟩ := AlphaExpr.stepEval_aux hprog hi₀ hi_α
      cases hri with | val hvi =>
      obtain ⟨res₁, hb₁, hrb⟩ := AlphaExpr.stepEval_aux hprog hb₀ (AlphaExpr.subst hb_α hvi)
      exact ⟨res₁, .loopBodyAbort hi₁ hb₁ (hrb.isAbort hab), hrb⟩

  private theorem AlphaExprList.stepEvalArgs_aux {prog : HLLC.Prog}
      (hprog : HLLC.ProgWellTyped prog) :
      ∀ {n : Nat} {es₀ : List HLLC.Expr} {r₀ : HLLC.Result ⊕ List HLLC.Val},
        HLLC.StepEvalArgs prog n es₀ r₀ →
        ∀ {es₁ : List HLLC.Expr}, AlphaExprList [] es₀ es₁ →
          ∃ r₁, HLLC.StepEvalArgs prog n es₁ r₁ ∧ AlphaArgsRes r₀ r₁
    | _, _, _, .nil n, _, .nil => ⟨.inr [], .nil n, .inr .nil⟩
    | _, _, _, .consVal he₀ hes₀, _, .cons he_α hes_α => by
      obtain ⟨_, he₁, hre⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      obtain ⟨_, hes₁, hres⟩ := AlphaExprList.stepEvalArgs_aux hprog hes₀ hes_α
      cases hre with | val hv =>
      cases hres with | inr hvs =>
      exact ⟨.inr (_ :: _), .consVal he₁ hes₁, .inr (.cons hv hvs)⟩
    | _, _, _, .consAbortHead he₀ hab, _, .cons he_α _ => by
      obtain ⟨res₁, he₁, hre⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      exact ⟨.inl res₁, .consAbortHead he₁ (hre.isAbort hab), .inl hre⟩
    | _, _, _, .consAbortTail he₀ hes₀, _, .cons he_α hes_α => by
      obtain ⟨_, he₁, hre⟩ := AlphaExpr.stepEval_aux hprog he₀ he_α
      obtain ⟨_, hes₁, hres⟩ := AlphaExprList.stepEvalArgs_aux hprog hes₀ hes_α
      cases hre with | val _ =>
      cases hres with | inl hr =>
      exact ⟨.inl _, .consAbortTail he₁ hes₁, .inl hr⟩
end

theorem AlphaExpr.stepEval {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog)
    {n : Nat} {e₀ e₁ : HLLC.Expr} {res₀ : HLLC.Result}
    (hα : AlphaExpr [] e₀ e₁) (heval : HLLC.StepEval prog n e₀ res₀) :
    ∃ res₁, HLLC.StepEval prog n e₁ res₁ ∧ AlphaRes res₀ res₁ :=
  AlphaExpr.stepEval_aux hprog heval hα

theorem AlphaExprList.stepEvalArgs {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog)
    {n : Nat} {es₀ es₁ : List HLLC.Expr} {r₀ : HLLC.Result ⊕ List HLLC.Val}
    (hα : AlphaExprList [] es₀ es₁) (heval : HLLC.StepEvalArgs prog n es₀ r₀) :
    ∃ r₁, HLLC.StepEvalArgs prog n es₁ r₁ ∧ AlphaArgsRes r₀ r₁ :=
  AlphaExprList.stepEvalArgs_aux hprog heval hα

theorem AlphaExpr.stepEval_of_closed_hasType_renameVars_fwd {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {f : Var → Var} (hf : Function.Injective f)
    {n : Nat} {e : HLLC.Expr} {τ : HLLC.Ty} {res₀ : HLLC.Result}
    (hty : HLLC.HasType prog [] e τ) (heval : HLLC.StepEval prog n e res₀) :
    ∃ res₁, HLLC.StepEval prog n (e.renameVars f) res₁ ∧ AlphaRes res₀ res₁ :=
  (AlphaExpr.of_closed_hasType_renameVars hf hty).stepEval hprog heval

theorem AlphaExpr.stepEval_of_closed_hasType_renameVars_bwd {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {f : Var → Var} (hf : Function.Injective f)
    {n : Nat} {e : HLLC.Expr} {τ : HLLC.Ty} {res₁ : HLLC.Result}
    (hty : HLLC.HasType prog [] e τ) (heval : HLLC.StepEval prog n (e.renameVars f) res₁) :
    ∃ res₀, HLLC.StepEval prog n e res₀ ∧ AlphaRes res₀ res₁ := by
  obtain ⟨res₀, heval₀, hres⟩ :=
    (AlphaExpr.of_closed_hasType_renameVars hf hty).symm_nil.stepEval hprog heval
  exact ⟨res₀, heval₀, hres.symm⟩

theorem AlphaExpr.stepEval_of_closed_hasType_applySubst_fwd {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {sub : IdSubst} (hinj : sub.Injective)
    {n : Nat} {e : HLLC.Expr} {τ : HLLC.Ty} {res₀ : HLLC.Result}
    (hty : HLLC.HasType prog [] e τ) (heval : HLLC.StepEval prog n e res₀) :
    ∃ res₁, HLLC.StepEval prog n (e.applySubst sub) res₁ ∧ AlphaRes res₀ res₁ :=
  AlphaExpr.stepEval_of_closed_hasType_renameVars_fwd hprog hinj.applyHLLCVar hty heval

theorem AlphaExpr.stepEval_of_closed_hasType_applySubst_bwd {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {sub : IdSubst} (hinj : sub.Injective)
    {n : Nat} {e : HLLC.Expr} {τ : HLLC.Ty} {res₁ : HLLC.Result}
    (hty : HLLC.HasType prog [] e τ) (heval : HLLC.StepEval prog n (e.applySubst sub) res₁) :
    ∃ res₀, HLLC.StepEval prog n e res₀ ∧ AlphaRes res₀ res₁ :=
  AlphaExpr.stepEval_of_closed_hasType_renameVars_bwd hprog hinj.applyHLLCVar hty heval

end LeanDev.LLBCSharp
