import LeanDev.HLLC.Syntax
import LeanDev.HLLC.Typing

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName UnOp BinOp)

/-! ## Syntactic Simple Expressions and Capture-Avoiding Substitution -/

/-- Syntactic subset of HLLC expressions that are pure and cheap/safe to substitute on the RHS
of `let`-bindings and in beta-reduction: closed values (including literals), variables, lambdas
whose body is simple, and pairs of simple expressions. -/
inductive SimpleExpr where
  | val  (v : Val)
  | var  (x : Var)
  | lam  (x : Var) (body : SimpleExpr)
  | pair (e₀ e₁ : SimpleExpr)
  deriving Repr

/-- Embed a `SimpleExpr` back into `Expr`. -/
def SimpleExpr.toExpr : SimpleExpr → Expr
  | .val v => .val v
  | .var x => .var x
  | .lam x body => .lam x body.toExpr
  | .pair e₀ e₁ => .pair e₀.toExpr e₁.toExpr

/-- Boolean predicate recognizing simple expressions (`SimpleExpr`). -/
def Expr.isSimple : Expr → Bool
  | .val _ => true
  | .var _ => true
  | .lam _ body => body.isSimple
  | .pair e₀ e₁ => e₀.isSimple && e₁.isSimple
  | _ => false

/-- Parse an `Expr` into a `SimpleExpr` when it belongs to the simple syntactic fragment. -/
def Expr.toSimple? : Expr → Option SimpleExpr
  | .val v => some (.val v)
  | .var x => some (.var x)
  | .lam x body => (body.toSimple?).map (.lam x)
  | .pair e₀ e₁ =>
      match e₀.toSimple?, e₁.toSimple? with
      | some s₀, some s₁ => some (.pair s₀ s₁)
      | _, _ => none
  | _ => none

theorem SimpleExpr.isSimple_toExpr (s : SimpleExpr) : s.toExpr.isSimple = true := by
  induction s with
  | val _ | var _ => rfl
  | lam _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [SimpleExpr.toExpr, Expr.isSimple, ih₀, ih₁]

theorem Expr.toSimple?_isSome_eq_isSimple (e : Expr) : (e.toSimple?).isSome = e.isSimple := by
  match e with
  | .val _ | .var _ => rfl
  | .lam _ body =>
    simp only [Expr.toSimple?, Expr.isSimple, Option.isSome_map,
      body.toSimple?_isSome_eq_isSimple]
  | .pair e₀ e₁ =>
    have ih₀ := e₀.toSimple?_isSome_eq_isSimple
    have ih₁ := e₁.toSimple?_isSome_eq_isSimple
    simp only [Expr.toSimple?, Expr.isSimple, ← ih₀, ← ih₁]
    cases e₀.toSimple? <;> cases e₁.toSimple? <;> rfl
  | .unop _ _ | .binop _ _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .loop _ _ _ | .panic => rfl

theorem Expr.toSimple?_toExpr {e : Expr} {s : SimpleExpr} (h : e.toSimple? = some s) :
    s.toExpr = e := by
  match e with
  | .val v =>
    simp only [Expr.toSimple?, Option.some.injEq] at h
    subst h; rfl
  | .var x =>
    simp only [Expr.toSimple?, Option.some.injEq] at h
    subst h; rfl
  | .lam x body =>
    simp only [Expr.toSimple?, Option.map_eq_some_iff] at h
    obtain ⟨sb, hsb, rfl⟩ := h
    simp only [SimpleExpr.toExpr, body.toSimple?_toExpr hsb]
  | .pair e₀ e₁ =>
    simp only [Expr.toSimple?] at h
    split at h <;> try contradiction
    rename_i s₀ s₁ hs₀ hs₁
    simp only [Option.some.injEq] at h
    subst h
    simp only [SimpleExpr.toExpr, e₀.toSimple?_toExpr hs₀, e₁.toSimple?_toExpr hs₁]
  | .unop _ _ | .binop _ _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    simp [Expr.toSimple?] at h

mutual
/-- Shadow-safe check ensuring that replacing free occurrences of `x` with `s` does not
capture any free variable of `s` under an inner binder or touch `.val` closures. -/
def Expr.canSubstSimpleExpr (e : Expr) (x : Var) (s : Expr) : Bool :=
  match e with
  | .val _ => true
  | .var _ => true
  | .unop _ e => e.canSubstSimpleExpr x s
  | .binop _ e₀ e₁ => e₀.canSubstSimpleExpr x s && e₁.canSubstSimpleExpr x s
  | .pair e₀ e₁ => e₀.canSubstSimpleExpr x s && e₁.canSubstSimpleExpr x s
  | .fst e | .snd e | .inl e | .inr e => e.canSubstSimpleExpr x s
  | .letIn z e₁ e₂ =>
      e₁.canSubstSimpleExpr x s &&
      (if z == x then true
       else if s.hasVar z then !e₂.hasVar x
       else e₂.canSubstSimpleExpr x s)
  | .lam z body =>
      if z == x then true
      else if s.hasVar z then !body.hasVar x
      else body.canSubstSimpleExpr x s
  | .matchSum e x₀ e₀ x₁ e₁ =>
      e.canSubstSimpleExpr x s &&
      (if x₀ == x then true else if s.hasVar x₀ then !e₀.hasVar x else e₀.canSubstSimpleExpr x s) &&
      (if x₁ == x then true else if s.hasVar x₁ then !e₁.hasVar x else e₁.canSubstSimpleExpr x s)
  | .ite ec et ee =>
      ec.canSubstSimpleExpr x s && et.canSubstSimpleExpr x s && ee.canSubstSimpleExpr x s
  | .app ef ea => ef.canSubstSimpleExpr x s && ea.canSubstSimpleExpr x s
  | .call _ args => Expr.canSubstSimpleExprList args x s
  | .loop e_init x_acc e_body =>
      e_init.canSubstSimpleExpr x s &&
      (if x_acc == x then true
       else if s.hasVar x_acc then !e_body.hasVar x
       else e_body.canSubstSimpleExpr x s)
  | .panic => true

def Expr.canSubstSimpleExprList (es : List Expr) (x : Var) (s : Expr) : Bool :=
  match es with
  | [] => true
  | e :: es => e.canSubstSimpleExpr x s && Expr.canSubstSimpleExprList es x s
end

mutual
/-- Replace free occurrences of `.var x` with `s`. -/
def Expr.substSimpleExpr (e : Expr) (x : Var) (s : Expr) : Expr :=
  match e with
  | .var z => if z == x then s else .var z
  | .val v => .val v
  | .unop op e => .unop op (e.substSimpleExpr x s)
  | .binop op e₀ e₁ => .binop op (e₀.substSimpleExpr x s) (e₁.substSimpleExpr x s)
  | .pair e₀ e₁ => .pair (e₀.substSimpleExpr x s) (e₁.substSimpleExpr x s)
  | .fst e => .fst (e.substSimpleExpr x s)
  | .snd e => .snd (e.substSimpleExpr x s)
  | .inl e => .inl (e.substSimpleExpr x s)
  | .inr e => .inr (e.substSimpleExpr x s)
  | .matchSum e x₀ e₀ x₁ e₁ =>
      .matchSum (e.substSimpleExpr x s)
        x₀ (if x₀ == x then e₀ else e₀.substSimpleExpr x s)
        x₁ (if x₁ == x then e₁ else e₁.substSimpleExpr x s)
  | .ite ec et ee =>
      .ite (ec.substSimpleExpr x s) (et.substSimpleExpr x s) (ee.substSimpleExpr x s)
  | .letIn z e₁ e₂ =>
      .letIn z (e₁.substSimpleExpr x s) (if z == x then e₂ else e₂.substSimpleExpr x s)
  | .lam z body =>
      .lam z (if z == x then body else body.substSimpleExpr x s)
  | .app ef ea => .app (ef.substSimpleExpr x s) (ea.substSimpleExpr x s)
  | .call fn args => .call fn (Expr.substSimpleExprList args x s)
  | .loop e_init x_acc e_body =>
      .loop (e_init.substSimpleExpr x s) x_acc
        (if x_acc == x then e_body else e_body.substSimpleExpr x s)
  | .panic => .panic

def Expr.substSimpleExprList (es : List Expr) (x : Var) (s : Expr) : List Expr :=
  match es with
  | [] => []
  | e :: es => e.substSimpleExpr x s :: Expr.substSimpleExprList es x s
end

/-- Substitute a simple expression `s` for `x` in `e_tail` when shadow-safe. -/
def Expr.substSimple (x : Var) (s e_tail : Expr) : Option Expr :=
  if s.isSimple && e_tail.canSubstSimpleExpr x s then
    some (e_tail.substSimpleExpr x s)
  else
    none

/-! ## `redexWeight` and Structural Termination Measures -/

theorem Expr.numNodes_pos (e : Expr) : 0 < e.numNodes := by
  cases e <;> simp [Expr.numNodes] <;> omega

mutual
/-- Redex weight of an expression: `2` per `.app`, `1` per `.letIn`, `0` on leaves.
Every `SimpleExpr` has `redexWeight = 0`, so substituting a simple expression preserves
`redexWeight` regardless of variable duplication, while every `let`/`app` head reduction
strictly decreases `redexWeight`. -/
def Expr.redexWeight : Expr → Nat
  | .val _ | .var _ | .panic => 0
  | .unop _ e | .fst e | .snd e | .inl e | .inr e | .lam _ e => e.redexWeight
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .loop e₀ _ e₁ => e₀.redexWeight + e₁.redexWeight
  | .matchSum e _ e₀ _ e₁ | .ite e e₀ e₁ =>
      e.redexWeight + e₀.redexWeight + e₁.redexWeight
  | .letIn _ e₁ e₂ => 1 + e₁.redexWeight + e₂.redexWeight
  | .app ef ea => 2 + ef.redexWeight + ea.redexWeight
  | .call _ args => Expr.redexWeightList args

def Expr.redexWeightList : List Expr → Nat
  | [] => 0
  | e :: es => e.redexWeight + Expr.redexWeightList es
end

theorem Expr.redexWeight_of_isSimple {s : Expr} (h : s.isSimple = true) :
    s.redexWeight = 0 := by
  match s with
  | .val _ | .var _ => rfl
  | .lam _ body =>
    simp only [Expr.isSimple] at h
    exact body.redexWeight_of_isSimple h
  | .pair e₀ e₁ =>
    simp only [Expr.isSimple, Bool.and_eq_true] at h
    simp only [Expr.redexWeight, e₀.redexWeight_of_isSimple h.1, e₁.redexWeight_of_isSimple h.2]
  | .unop _ _ | .binop _ _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    simp [Expr.isSimple] at h

mutual
theorem Expr.redexWeight_substSimpleExpr {x : Var} {s : Expr} (hs : s.redexWeight = 0) (e : Expr) :
    (e.substSimpleExpr x s).redexWeight = e.redexWeight := by
  match e with
  | .val _ => simp only [Expr.substSimpleExpr]
  | .var z =>
    simp only [Expr.substSimpleExpr]
    split
    · exact hs
    · rfl
  | .unop op e =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e]
  | .binop op e₀ e₁ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight,
      redexWeight_substSimpleExpr hs e₀, redexWeight_substSimpleExpr hs e₁]
  | .pair e₀ e₁ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight,
      redexWeight_substSimpleExpr hs e₀, redexWeight_substSimpleExpr hs e₁]
  | .fst e =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e]
  | .snd e =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e]
  | .inl e =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e]
  | .inr e =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e]
  | .matchSum e x₀ e₀ x₁ e₁ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e]
    split <;> split <;> simp only [redexWeight_substSimpleExpr hs e₀, redexWeight_substSimpleExpr hs e₁]
  | .ite ec et ee =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight,
      redexWeight_substSimpleExpr hs ec, redexWeight_substSimpleExpr hs et,
      redexWeight_substSimpleExpr hs ee]
  | .letIn z e₁ e₂ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e₁]
    split <;> simp only [redexWeight_substSimpleExpr hs e₂]
  | .lam z body =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight]
    split <;> simp only [redexWeight_substSimpleExpr hs body]
  | .app ef ea =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight,
      redexWeight_substSimpleExpr hs ef, redexWeight_substSimpleExpr hs ea]
  | .call fn args =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeightList_substSimpleExprList hs args]
  | .loop e_init x_acc e_body =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, redexWeight_substSimpleExpr hs e_init]
    split <;> simp only [redexWeight_substSimpleExpr hs e_body]
  | .panic => simp only [Expr.substSimpleExpr]

theorem Expr.redexWeightList_substSimpleExprList {x : Var} {s : Expr} (hs : s.redexWeight = 0)
    (es : List Expr) :
    Expr.redexWeightList (Expr.substSimpleExprList es x s) = Expr.redexWeightList es := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [Expr.substSimpleExprList, Expr.redexWeightList,
      redexWeight_substSimpleExpr hs e, redexWeightList_substSimpleExprList hs es]
end

theorem Expr.redexWeight_substSimple {x : Var} {e₁ e₂ e' : Expr}
    (h : Expr.substSimple x e₁ e₂ = some e') :
    e'.redexWeight = e₂.redexWeight := by
  simp only [Expr.substSimple] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    simp only [Option.some.injEq] at h
    subst h
    exact Expr.redexWeight_substSimpleExpr (e₁.redexWeight_of_isSimple hcond.1) e₂
  · contradiction

/-! ## Root Peephole Reduction Steps and Mutual Simplifier -/

/-- Recursive root peephole reductions (`let` of simple RHS, `app` of `lam`), which re-enter
`simplify` on the reduced expression and strictly decrease `Expr.redexWeight`. -/
def simplifyHeadRecStep? : Expr → Option Expr
  | .letIn x e₁ e₂ =>
      Expr.substSimple x e₁ e₂
  | .app (.lam x body) ea =>
      if ea.isSimple then
        match Expr.substSimple x ea body with
        | some e' => some e'
        | none    => some (.letIn x ea body)
      else match body with
        | .var y => if y == x then some ea else none
        | _      => none
  | _ => none

/-- Non-recursive root projection folding on already-simplified pair expressions and values. -/
def simplifyHeadProj : Expr → Expr
  | .fst (.pair e₀ e₁) => if e₁.isSimple then e₀ else .fst (.pair e₀ e₁)
  | .fst (.val (.pair v₀ _)) => .val v₀
  | .snd (.pair e₀ e₁) => if e₀.isSimple then e₁ else .snd (.pair e₀ e₁)
  | .snd (.val (.pair _ v₁)) => .val v₁
  | e => e

theorem simplifyHeadRecStep?_redexWeight_lt {e e' : Expr}
    (h : simplifyHeadRecStep? e = some e') :
    e'.redexWeight < e.redexWeight := by
  match e with
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?] at h
    have hsub := Expr.redexWeight_substSimple h
    have he₁ : e₁.isSimple = true := by
      simp only [Expr.substSimple] at h
      split at h
      · rename_i hc; exact (Bool.and_eq_true _ _).mp hc |>.1
      · contradiction
    have hw₁ := e₁.redexWeight_of_isSimple he₁
    simp only [Expr.redexWeight]
    omega
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · rename_i hea
        have hwa := ea.redexWeight_of_isSimple hea
        split at h
        · rename_i e_sub hsub_eq
          simp only [Option.some.injEq] at h
          subst h
          have hsub := Expr.redexWeight_substSimple hsub_eq
          simp only [Expr.redexWeight]
          omega
        · simp only [Option.some.injEq] at h
          subst h
          simp only [Expr.redexWeight]
          omega
      · cases body with
        | var y =>
          simp only at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            simp only [Expr.redexWeight]
            omega
          · contradiction
        | _ => simp at h
    | _ => simp [simplifyHeadRecStep?] at h
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    simp [simplifyHeadRecStep?] at h

theorem simplifyHeadProj_redexWeight_le (e : Expr) :
    (simplifyHeadProj e).redexWeight ≤ e.redexWeight := by
  match e with
  | .fst inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · simp only [Expr.redexWeight]; omega
      · exact Nat.le_refl _
    | val v =>
      cases v <;> simp [simplifyHeadProj, Expr.redexWeight]
    | _ => exact Nat.le_refl _
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · simp only [Expr.redexWeight]; omega
      · exact Nat.le_refl _
    | val v =>
      cases v <;> simp [simplifyHeadProj, Expr.redexWeight]
    | _ => exact Nat.le_refl _
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .loop _ _ _ | .panic =>
    exact Nat.le_refl _

theorem lex3_of_lt₁ {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} (h : a₁ < a₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Prod.Lex.left _ _ h

theorem lex3_of_le₁_lt₂ {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} (h₁ : a₁ ≤ a₂) (h₂ : b₁ < b₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) := by
  rcases Nat.lt_or_eq_of_le h₁ with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h₂)

theorem lex3_of_le₁_eq₂_lt₃ {a₁ a₂ b c₁ c₂ : Nat} (h₁ : a₁ ≤ a₂) (h₃ : c₁ < c₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b, c₁) (a₂, b, c₂) := by
  rcases Nat.lt_or_eq_of_le h₁ with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ (Prod.Lex.right _ h₃)

mutual
def simplifyHeadAux (e : Expr) : { e' : Expr // e'.redexWeight ≤ e.redexWeight } :=
  match h : simplifyHeadRecStep? e with
  | some e_red =>
      have hlt : e_red.redexWeight < e.redexWeight := simplifyHeadRecStep?_redexWeight_lt h
      let r := simplifyAux e_red
      ⟨r.1, Nat.le_trans r.2 (Nat.le_of_lt hlt)⟩
  | none =>
      ⟨simplifyHeadProj e, simplifyHeadProj_redexWeight_le e⟩
termination_by (e.redexWeight, 0, 0)
decreasing_by
  exact lex3_of_lt₁ hlt

def simplifyAux (e : Expr) : { e' : Expr // e'.redexWeight ≤ e.redexWeight } :=
  match e with
  | .unop op e₁ =>
      let r₁ := simplifyAux e₁
      have hle : (Expr.unop op r₁.1).redexWeight ≤ (Expr.unop op e₁).redexWeight := r₁.2
      let r := simplifyHeadAux (.unop op r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .binop op e₀ e₁ =>
      let r₀ := simplifyAux e₀
      let r₁ := simplifyAux e₁
      have hle : (Expr.binop op r₀.1 r₁.1).redexWeight ≤ (Expr.binop op e₀ e₁).redexWeight := by
        have := r₀.2; have := r₁.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.binop op r₀.1 r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .pair e₀ e₁ =>
      let r₀ := simplifyAux e₀
      let r₁ := simplifyAux e₁
      have hle : (Expr.pair r₀.1 r₁.1).redexWeight ≤ (Expr.pair e₀ e₁).redexWeight := by
        have := r₀.2; have := r₁.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.pair r₀.1 r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .fst e₁ =>
      let r₁ := simplifyAux e₁
      have hle : (Expr.fst r₁.1).redexWeight ≤ (Expr.fst e₁).redexWeight := r₁.2
      let r := simplifyHeadAux (.fst r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .snd e₁ =>
      let r₁ := simplifyAux e₁
      have hle : (Expr.snd r₁.1).redexWeight ≤ (Expr.snd e₁).redexWeight := r₁.2
      let r := simplifyHeadAux (.snd r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .inl e₁ =>
      let r₁ := simplifyAux e₁
      have hle : (Expr.inl r₁.1).redexWeight ≤ (Expr.inl e₁).redexWeight := r₁.2
      let r := simplifyHeadAux (.inl r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .inr e₁ =>
      let r₁ := simplifyAux e₁
      have hle : (Expr.inr r₁.1).redexWeight ≤ (Expr.inr e₁).redexWeight := r₁.2
      let r := simplifyHeadAux (.inr r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .matchSum e_scrut x₀ e₀ x₁ e₁ =>
      let rs := simplifyAux e_scrut
      let r₀ := simplifyAux e₀
      let r₁ := simplifyAux e₁
      have hle : (Expr.matchSum rs.1 x₀ r₀.1 x₁ r₁.1).redexWeight ≤
          (Expr.matchSum e_scrut x₀ e₀ x₁ e₁).redexWeight := by
        have := rs.2; have := r₀.2; have := r₁.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.matchSum rs.1 x₀ r₀.1 x₁ r₁.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .ite ec et ee =>
      let rc := simplifyAux ec
      let rt := simplifyAux et
      let re := simplifyAux ee
      have hle : (Expr.ite rc.1 rt.1 re.1).redexWeight ≤ (Expr.ite ec et ee).redexWeight := by
        have := rc.2; have := rt.2; have := re.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.ite rc.1 rt.1 re.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .letIn x e₁ e₂ =>
      let r₁ := simplifyAux e₁
      let r₂ := simplifyAux e₂
      have hle : (Expr.letIn x r₁.1 r₂.1).redexWeight ≤ (Expr.letIn x e₁ e₂).redexWeight := by
        have := r₁.2; have := r₂.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.letIn x r₁.1 r₂.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .lam x body =>
      let rb := simplifyAux body
      have hle : (Expr.lam x rb.1).redexWeight ≤ (Expr.lam x body).redexWeight := rb.2
      let r := simplifyHeadAux (.lam x rb.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .app ef ea =>
      let rf := simplifyAux ef
      let ra := simplifyAux ea
      have hle : (Expr.app rf.1 ra.1).redexWeight ≤ (Expr.app ef ea).redexWeight := by
        have := rf.2; have := ra.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.app rf.1 ra.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .call fn args =>
      let r_args := simplifyArgsAux args
      have hle : (Expr.call fn r_args.1).redexWeight ≤ (Expr.call fn args).redexWeight := r_args.2
      let r := simplifyHeadAux (.call fn r_args.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .loop e_init x_acc e_body =>
      let ri := simplifyAux e_init
      let rb := simplifyAux e_body
      have hle : (Expr.loop ri.1 x_acc rb.1).redexWeight ≤ (Expr.loop e_init x_acc e_body).redexWeight := by
        have := ri.2; have := rb.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.loop ri.1 x_acc rb.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .val v => ⟨.val v, Nat.le_refl _⟩
  | .var x => ⟨.var x, Nat.le_refl _⟩
  | .panic => ⟨.panic, Nat.le_refl _⟩
termination_by (e.redexWeight, 1, 2 * e.numNodes)
decreasing_by
  all_goals
    first
    | exact lex3_of_le₁_lt₂ hle (by omega)
    | exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeight]; omega)
        (by simp only [Expr.numNodes]; omega)

def simplifyArgsAux (args : List Expr) :
    { args' : List Expr // Expr.redexWeightList args' ≤ Expr.redexWeightList args } :=
  match args with
  | [] => ⟨[], Nat.le_refl _⟩
  | e :: es =>
      have hpos : 0 < e.numNodes := e.numNodes_pos
      let re := simplifyAux e
      let res := simplifyArgsAux es
      ⟨re.1 :: res.1, by
        have := re.2; have := res.2
        simp only [Expr.redexWeightList]; omega⟩
termination_by (Expr.redexWeightList args, 1, 2 * Expr.numNodesList args + 1)
decreasing_by
  · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
      (by simp only [Expr.numNodesList]; omega)
  · exact lex3_of_le₁_eq₂_lt₃ (by simp only [Expr.redexWeightList]; omega)
      (by simp only [Expr.numNodesList]; omega)
end

/-- Root peephole reductions (`let` of simple RHS, `app` of `lam`, and `.fst`/`.snd` on simple pairs),
recursively calling `simplify` whenever a `let` or `app` reduction fires. -/
def simplifyHead (e : Expr) : Expr :=
  (simplifyHeadAux e).1

/-- Bottom-up structural HLLC simplifier applying `simplifyHead` at every node. -/
def simplify (e : Expr) : Expr :=
  (simplifyAux e).1

theorem simplifyHead_redexWeight_le (e : Expr) :
    (simplifyHead e).redexWeight ≤ e.redexWeight :=
  (simplifyHeadAux e).2

theorem simplify_redexWeight_le (e : Expr) :
    (simplify e).redexWeight ≤ e.redexWeight :=
  (simplifyAux e).2

theorem simplifyArgsAux_val (args : List Expr) :
    (simplifyArgsAux args).1 = args.map simplify := by
  induction args with
  | nil =>
    unfold simplifyArgsAux
    rfl
  | cons e es ih =>
    conv => lhs; unfold simplifyArgsAux
    simp only [List.map_cons, simplify, ih]

theorem simplify_redexWeightList_le (args : List Expr) :
    Expr.redexWeightList (args.map simplify) ≤ Expr.redexWeightList args := by
  rw [← simplifyArgsAux_val]
  exact (simplifyArgsAux args).2

theorem simplifyHead_eq_step (e : Expr) :
    simplifyHead e = match simplifyHeadRecStep? e with
      | some e_red => simplify e_red
      | none => simplifyHeadProj e := by
  unfold simplifyHead simplify
  conv => lhs; unfold simplifyHeadAux
  split <;> simp [*]

theorem simplifyHead_eq (e : Expr) :
    simplifyHead e = match e with
      | .letIn x e₁ e₂ =>
          match Expr.substSimple x e₁ e₂ with
          | some e' => simplify e'
          | none    => .letIn x e₁ e₂
      | .app (.lam x body) ea =>
          if ea.isSimple then
            match Expr.substSimple x ea body with
            | some e' => simplify e'
            | none    => simplify (.letIn x ea body)
          else match body with
            | .var y => if y == x then simplify ea else .app (.lam x (.var y)) ea
            | _      => .app (.lam x body) ea
      | .fst (.pair e₀ e₁) =>
          if e₁.isSimple then e₀ else .fst (.pair e₀ e₁)
      | .fst (.val (.pair v₀ _)) => .val v₀
      | .snd (.pair e₀ e₁) =>
          if e₀.isSimple then e₁ else .snd (.pair e₀ e₁)
      | .snd (.val (.pair _ v₁)) => .val v₁
      | e => e := by
  rw [simplifyHead_eq_step]
  match e with
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?]
    cases Expr.substSimple x e₁ e₂ <;> rfl
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?]
      cases h : ea.isSimple
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases body with
        | var y =>
          simp only
          cases hyx : (y == x) <;> rfl
        | _ => rfl
      · simp only [↓reduceIte]
        cases Expr.substSimple x ea body <;> rfl
    | _ => rfl
  | .fst inner =>
    cases inner with
    | pair e₀ e₁ => rfl
    | val v => cases v <;> rfl
    | _ => rfl
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ => rfl
    | val v => cases v <;> rfl
    | _ => rfl
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .loop _ _ _ | .panic =>
    rfl

@[simp] theorem simplify_val (v : Val) : simplify (.val v) = .val v := by
  unfold simplify; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_var (x : Var) : simplify (.var x) = .var x := by
  unfold simplify; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_panic : simplify .panic = .panic := by
  unfold simplify; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_unop (op : UnOp) (e : Expr) :
    simplify (.unop op e) = simplifyHead (.unop op (simplify e)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_binop (op : BinOp) (e₀ e₁ : Expr) :
    simplify (.binop op e₀ e₁) = simplifyHead (.binop op (simplify e₀) (simplify e₁)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_pair (e₀ e₁ : Expr) :
    simplify (.pair e₀ e₁) = simplifyHead (.pair (simplify e₀) (simplify e₁)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_fst (e : Expr) :
    simplify (.fst e) = simplifyHead (.fst (simplify e)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_snd (e : Expr) :
    simplify (.snd e) = simplifyHead (.snd (simplify e)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_inl (e : Expr) :
    simplify (.inl e) = simplifyHead (.inl (simplify e)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_inr (e : Expr) :
    simplify (.inr e) = simplifyHead (.inr (simplify e)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_matchSum (e : Expr) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr) :
    simplify (.matchSum e x₀ e₀ x₁ e₁) =
      simplifyHead (.matchSum (simplify e) x₀ (simplify e₀) x₁ (simplify e₁)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_ite (ec et ee : Expr) :
    simplify (.ite ec et ee) = simplifyHead (.ite (simplify ec) (simplify et) (simplify ee)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_letIn (x : Var) (e₁ e₂ : Expr) :
    simplify (.letIn x e₁ e₂) = simplifyHead (.letIn x (simplify e₁) (simplify e₂)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_lam (x : Var) (body : Expr) :
    simplify (.lam x body) = simplifyHead (.lam x (simplify body)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_app (ef ea : Expr) :
    simplify (.app ef ea) = simplifyHead (.app (simplify ef) (simplify ea)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_call (fn : FunName) (args : List Expr) :
    simplify (.call fn args) = simplifyHead (.call fn (args.map simplify)) := by
  unfold simplify simplifyHead
  conv => lhs; unfold simplifyAux
  dsimp only
  rw [simplifyArgsAux_val]
  rfl

@[simp] theorem simplify_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) :
    simplify (.loop e_init x_acc e_body) =
      simplifyHead (.loop (simplify e_init) x_acc (simplify e_body)) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

def simplifyFunDecl (fd : FunDecl) : FunDecl :=
  { fd with body := simplify fd.body }

def simplifyProg (prog : Prog) : Prog :=
  prog.map simplifyFunDecl

end LeanDev.HLLC
