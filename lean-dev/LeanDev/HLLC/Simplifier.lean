import LeanDev.HLLC.Syntax
import LeanDev.HLLC.Typing

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName UnOp BinOp)

/-! ## Syntactic Simple Expressions and Capture-Avoiding Substitution -/

/-- Syntactic subset of HLLC expressions that are pure and cheap/safe to substitute on the RHS
of `let`-bindings and in beta-reduction: closed values (including literals), variables, lambdas
(which are syntactic values in call-by-value HLLC, whatever their body), and pairs / sum
injections of simple expressions. Simple expressions always evaluate to a value in one
"structural" pass and never panic. -/
inductive SimpleExpr where
  | val  (v : Val)
  | var  (x : Var)
  | lam  (x : Var) (body : Expr)
  | pair (e₀ e₁ : SimpleExpr)
  | inl  (e : SimpleExpr)
  | inr  (e : SimpleExpr)
  | fst  (e : SimpleExpr)
  | snd  (e : SimpleExpr)
  deriving Repr

/-- Embed a `SimpleExpr` back into `Expr`. -/
def SimpleExpr.toExpr : SimpleExpr → Expr
  | .val v => .val v
  | .var x => .var x
  | .lam x body => .lam x body
  | .pair e₀ e₁ => .pair e₀.toExpr e₁.toExpr
  | .inl e => .inl e.toExpr
  | .inr e => .inr e.toExpr
  | .fst e => .fst e.toExpr
  | .snd e => .snd e.toExpr

/-- Boolean predicate recognizing simple expressions (`SimpleExpr`). -/
def Expr.isSimple : Expr → Bool
  | .val _ => true
  | .var _ => true
  | .lam _ _ => true
  | .pair e₀ e₁ => e₀.isSimple && e₁.isSimple
  | .inl e | .inr e => e.isSimple
  | .fst e | .snd e => e.isSimple
  | _ => false

/-- Parse an `Expr` into a `SimpleExpr` when it belongs to the simple syntactic fragment. -/
def Expr.toSimple? : Expr → Option SimpleExpr
  | .val v => some (.val v)
  | .var x => some (.var x)
  | .lam x body => some (.lam x body)
  | .pair e₀ e₁ =>
      match e₀.toSimple?, e₁.toSimple? with
      | some s₀, some s₁ => some (.pair s₀ s₁)
      | _, _ => none
  | .inl e => (e.toSimple?).map .inl
  | .inr e => (e.toSimple?).map .inr
  | .fst e => (e.toSimple?).map .fst
  | .snd e => (e.toSimple?).map .snd
  | _ => none

theorem Expr.toSimple?_isSome_eq_isSimple (e : Expr) : (e.toSimple?).isSome = e.isSimple := by
  match e with
  | .val _ | .var _ | .lam _ _ => rfl
  | .pair e₀ e₁ =>
    have ih₀ := e₀.toSimple?_isSome_eq_isSimple
    have ih₁ := e₁.toSimple?_isSome_eq_isSimple
    simp only [Expr.toSimple?, Expr.isSimple, ← ih₀, ← ih₁]
    cases e₀.toSimple? <;> cases e₁.toSimple? <;> rfl
  | .inl e =>
    simp only [Expr.toSimple?, Expr.isSimple, Option.isSome_map, e.toSimple?_isSome_eq_isSimple]
  | .inr e =>
    simp only [Expr.toSimple?, Expr.isSimple, Option.isSome_map, e.toSimple?_isSome_eq_isSimple]
  | .fst e =>
    simp only [Expr.toSimple?, Expr.isSimple, Option.isSome_map, e.toSimple?_isSome_eq_isSimple]
  | .snd e =>
    simp only [Expr.toSimple?, Expr.isSimple, Option.isSome_map, e.toSimple?_isSome_eq_isSimple]
  | .unop _ _ | .binop _ _ _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub => rfl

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
    simp only [Expr.toSimple?, Option.some.injEq] at h
    subst h; rfl
  | .pair e₀ e₁ =>
    simp only [Expr.toSimple?] at h
    split at h <;> try contradiction
    rename_i s₀ s₁ hs₀ hs₁
    simp only [Option.some.injEq] at h
    subst h
    simp only [SimpleExpr.toExpr, e₀.toSimple?_toExpr hs₀, e₁.toSimple?_toExpr hs₁]
  | .inl e =>
    simp only [Expr.toSimple?, Option.map_eq_some_iff] at h
    obtain ⟨se, hse, rfl⟩ := h
    simp only [SimpleExpr.toExpr, e.toSimple?_toExpr hse]
  | .inr e =>
    simp only [Expr.toSimple?, Option.map_eq_some_iff] at h
    obtain ⟨se, hse, rfl⟩ := h
    simp only [SimpleExpr.toExpr, e.toSimple?_toExpr hse]
  | .fst e =>
    simp only [Expr.toSimple?, Option.map_eq_some_iff] at h
    obtain ⟨se, hse, rfl⟩ := h
    simp only [SimpleExpr.toExpr, e.toSimple?_toExpr hse]
  | .snd e =>
    simp only [Expr.toSimple?, Option.map_eq_some_iff] at h
    obtain ⟨se, hse, rfl⟩ := h
    simp only [SimpleExpr.toExpr, e.toSimple?_toExpr hse]
  | .unop _ _ | .binop _ _ _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .app _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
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
  | .magic _ _ args => Expr.canSubstSimpleExprList args x s
  | .loop e_init x_acc e_body =>
      e_init.canSubstSimpleExpr x s &&
      (if x_acc == x then true
       else if s.hasVar x_acc then !e_body.hasVar x
       else e_body.canSubstSimpleExpr x s)
  | .panic | .ub => true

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
  | .magic op retTy args => .magic op retTy (Expr.substSimpleExprList args x s)
  | .loop e_init x_acc e_body =>
      .loop (e_init.substSimpleExpr x s) x_acc
        (if x_acc == x then e_body else e_body.substSimpleExpr x s)
  | .panic => .panic
  | .ub => .ub

def Expr.substSimpleExprList (es : List Expr) (x : Var) (s : Expr) : List Expr :=
  match es with
  | [] => []
  | e :: es => e.substSimpleExpr x s :: Expr.substSimpleExprList es x s
end

mutual
/-- Number of free occurrences of `.var x` in an expression (closure values `.val` are closed
and contribute nothing). -/
def Expr.varCount (x : Var) : Expr → Nat
  | .val _ | .panic | .ub => 0
  | .var z => if z == x then 1 else 0
  | .unop _ e | .fst e | .snd e | .inl e | .inr e => e.varCount x
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => e₀.varCount x + e₁.varCount x
  | .ite ec et ee => ec.varCount x + et.varCount x + ee.varCount x
  | .matchSum e x₀ e₀ x₁ e₁ =>
      e.varCount x + (if x₀ == x then 0 else e₀.varCount x) +
        (if x₁ == x then 0 else e₁.varCount x)
  | .letIn z e₁ e₂ => e₁.varCount x + (if z == x then 0 else e₂.varCount x)
  | .lam z body => if z == x then 0 else body.varCount x
  | .call _ args => Expr.varCountList x args
  | .magic _ _ args => Expr.varCountList x args
  | .loop ei z eb => ei.varCount x + (if z == x then 0 else eb.varCount x)

def Expr.varCountList (x : Var) : List Expr → Nat
  | [] => 0
  | e :: es => e.varCount x + Expr.varCountList x es
end

/-! ## Closedness of Expressions -/

mutual
/-- `e.closedIn bound` holds when every free variable of `e` belongs to `bound`. -/
def Expr.closedIn (bound : List Var) : Expr → Bool
  | .val _ | .panic | .ub => true
  | .var y => bound.contains y
  | .unop _ e | .fst e | .snd e | .inl e | .inr e => e.closedIn bound
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => e₀.closedIn bound && e₁.closedIn bound
  | .ite ec et ee => ec.closedIn bound && et.closedIn bound && ee.closedIn bound
  | .matchSum e x₀ e₀ x₁ e₁ =>
      e.closedIn bound && e₀.closedIn (x₀ :: bound) && e₁.closedIn (x₁ :: bound)
  | .letIn z e₁ e₂ => e₁.closedIn bound && e₂.closedIn (z :: bound)
  | .lam z body => body.closedIn (z :: bound)
  | .call _ args => Expr.closedInList bound args
  | .magic _ _ args => Expr.closedInList bound args
  | .loop ei z eb => ei.closedIn bound && eb.closedIn (z :: bound)

def Expr.closedInList (bound : List Var) : List Expr → Bool
  | [] => true
  | e :: es => e.closedIn bound && Expr.closedInList bound es
end

private theorem contains_cons_false {bound : List Var} {z u : Var}
    (hzu : (z != u) = true) (hnot : bound.contains u = false) :
    (z :: bound).contains u = false := by
  have hne : z ≠ u := by simpa [bne] using hzu
  simp only [List.contains_cons, Bool.or_eq_false_iff]
  exact ⟨by simpa [beq_iff_eq] using (Ne.symm hne), hnot⟩

private theorem hasVar_binder_false {z u : Var} {b : Expr} {bound : List Var}
    (hnot : bound.contains u = false)
    (ih : (z :: bound).contains u = false → b.hasVar u = false) :
    (z != u && b.hasVar u) = false := by
  cases hzu : (z != u)
  · rfl
  · simp only [Bool.true_and]; exact ih (contains_cons_false hzu hnot)

mutual
theorem Expr.hasVar_false_of_closedIn {bound : List Var} {e : Expr} {u : Var}
    (hc : e.closedIn bound = true) (hnot : bound.contains u = false) :
    e.hasVar u = false := by
  match e with
  | .val _ | .panic | .ub => rfl
  | .var y =>
    simp only [Expr.closedIn] at hc
    simp only [Expr.hasVar]
    cases hyu : (y == u)
    · rfl
    · have := beq_iff_eq.mp hyu; subst this; rw [hc] at hnot; contradiction
  | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
    simp only [Expr.closedIn] at hc
    simp only [Expr.hasVar]
    exact Expr.hasVar_false_of_closedIn hc hnot
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
    simp only [Expr.closedIn, Bool.and_eq_true] at hc
    simp only [Expr.hasVar, Bool.or_eq_false_iff]
    exact ⟨Expr.hasVar_false_of_closedIn hc.1 hnot, Expr.hasVar_false_of_closedIn hc.2 hnot⟩
  | .ite ec et ee =>
    simp only [Expr.closedIn, Bool.and_eq_true] at hc
    simp only [Expr.hasVar, Bool.or_eq_false_iff]
    exact ⟨⟨Expr.hasVar_false_of_closedIn hc.1.1 hnot, Expr.hasVar_false_of_closedIn hc.1.2 hnot⟩,
      Expr.hasVar_false_of_closedIn hc.2 hnot⟩
  | .matchSum e x₀ e₀ x₁ e₁ =>
    simp only [Expr.closedIn, Bool.and_eq_true] at hc
    simp only [Expr.hasVar, Bool.or_eq_false_iff]
    exact ⟨⟨Expr.hasVar_false_of_closedIn hc.1.1 hnot,
      hasVar_binder_false hnot (fun h => Expr.hasVar_false_of_closedIn hc.1.2 h)⟩,
      hasVar_binder_false hnot (fun h => Expr.hasVar_false_of_closedIn hc.2 h)⟩
  | .letIn z e₁ e₂ =>
    simp only [Expr.closedIn, Bool.and_eq_true] at hc
    simp only [Expr.hasVar, Bool.or_eq_false_iff]
    exact ⟨Expr.hasVar_false_of_closedIn hc.1 hnot,
      hasVar_binder_false hnot (fun h => Expr.hasVar_false_of_closedIn hc.2 h)⟩
  | .lam z body =>
    simp only [Expr.closedIn] at hc
    simp only [Expr.hasVar]
    exact hasVar_binder_false hnot (fun h => Expr.hasVar_false_of_closedIn hc h)
  | .call _ args =>
    simp only [Expr.closedIn] at hc
    simp only [Expr.hasVar]
    exact Expr.hasVarList_false_of_closedInList hc hnot
  | .magic _ _ args =>
    simp only [Expr.closedIn] at hc
    simp only [Expr.hasVar]
    exact Expr.hasVarList_false_of_closedInList hc hnot
  | .loop ei z eb =>
    simp only [Expr.closedIn, Bool.and_eq_true] at hc
    simp only [Expr.hasVar, Bool.or_eq_false_iff]
    exact ⟨Expr.hasVar_false_of_closedIn hc.1 hnot,
      hasVar_binder_false hnot (fun h => Expr.hasVar_false_of_closedIn hc.2 h)⟩

theorem Expr.hasVarList_false_of_closedInList {bound : List Var} {es : List Expr} {u : Var}
    (hc : Expr.closedInList bound es = true) (hnot : bound.contains u = false) :
    Expr.hasVarList u es = false := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [Expr.closedInList, Bool.and_eq_true] at hc
    simp only [Expr.hasVarList, Bool.or_eq_false_iff]
    exact ⟨Expr.hasVar_false_of_closedIn hc.1 hnot, Expr.hasVarList_false_of_closedInList hc.2 hnot⟩
end

theorem Expr.hasVar_lam_false_of_closedIn {x : Var} {body : Expr}
    (hc : body.closedIn [x] = true) (u : Var) :
    (Expr.lam x body).hasVar u = false := by
  simp only [Expr.hasVar]
  exact hasVar_binder_false (bound := []) rfl (fun h => Expr.hasVar_false_of_closedIn hc h)

/-- Recognize the bound variable itself (used to detect identity functions `λ x => x`). -/
def Expr.isVarOf (x : Var) : Expr → Bool
  | .var y => y == x
  | _ => false

theorem Expr.eq_var_of_isVarOf {x : Var} {e : Expr} (h : e.isVarOf x = true) : e = .var x := by
  match e with
  | .var y =>
    simp only [Expr.isVarOf] at h
    rw [beq_iff_eq.mp h]
  | .val _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _ | .lam _ _ | .app _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub => simp [Expr.isVarOf] at h

/-! ## `redexWeight` and Structural Termination Measures -/

theorem Expr.numNodes_pos (e : Expr) : 0 < e.numNodes := by
  cases e <;> simp [Expr.numNodes] <;> omega

mutual
/-- Redex weight of an expression: `2` per `.app`, `1` per `.letIn`, `0` on leaves, and
`1 + body` for every closure value `.val (.lam x body)` (which can be turned into the
syntactic lambda `.lam x body`). Pair / sum values only weigh something when they contain
such a closure value. Every `let`/`app` head reduction strictly decreases `redexWeight`. -/
def Expr.redexWeight : Expr → Nat
  | .val v => v.redexWeight
  | .var _ | .panic | .ub => 0
  | .unop _ e | .fst e | .snd e | .inl e | .inr e | .lam _ e => e.redexWeight
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .loop e₀ _ e₁ => e₀.redexWeight + e₁.redexWeight
  | .matchSum e _ e₀ _ e₁ | .ite e e₀ e₁ =>
      e.redexWeight + e₀.redexWeight + e₁.redexWeight
  | .letIn _ e₁ e₂ => 1 + e₁.redexWeight + e₂.redexWeight
  | .app ef ea => 2 + ef.redexWeight + ea.redexWeight
  | .call _ args => Expr.redexWeightList args
  | .magic _ _ args => Expr.redexWeightList args

def Expr.redexWeightList : List Expr → Nat
  | [] => 0
  | e :: es => e.redexWeight + Expr.redexWeightList es

def Val.redexWeight : Val → Nat
  | .lit _ | .rawPtr _ _ => 0
  | .lam _ body => 1 + body.redexWeight
  | .pair v₀ v₁ =>
      let w := v₀.redexWeight + v₁.redexWeight
      if w == 0 then 0 else 1 + w
  | .inl v | .inr v =>
      let w := v.redexWeight
      if w == 0 then 0 else 1 + w
end

mutual
theorem Expr.redexWeight_substSimpleExpr (x : Var) (s e : Expr) :
    (e.substSimpleExpr x s).redexWeight = e.redexWeight + e.varCount x * s.redexWeight := by
  match e with
  | .val _ | .panic | .ub => simp only [Expr.substSimpleExpr, Expr.varCount]; omega
  | .var z =>
    simp only [Expr.substSimpleExpr, Expr.varCount]
    split <;> simp [Expr.redexWeight]
  | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeight_substSimpleExpr x s e]
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeight_substSimpleExpr x s e₀, Expr.redexWeight_substSimpleExpr x s e₁,
      Nat.add_mul]
    omega
  | .ite ec et ee =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeight_substSimpleExpr x s ec, Expr.redexWeight_substSimpleExpr x s et,
      Expr.redexWeight_substSimpleExpr x s ee, Nat.add_mul]
    omega
  | .matchSum e x₀ e₀ x₁ e₁ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeight_substSimpleExpr x s e, Nat.add_mul]
    have h₀ := Expr.redexWeight_substSimpleExpr x s e₀
    have h₁ := Expr.redexWeight_substSimpleExpr x s e₁
    split <;> split <;> simp only [h₀, h₁, Nat.zero_mul] <;> omega
  | .letIn z e₁ e₂ =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeight_substSimpleExpr x s e₁, Nat.add_mul]
    have h₂ := Expr.redexWeight_substSimpleExpr x s e₂
    split <;> simp only [h₂, Nat.zero_mul] <;> omega
  | .loop ei z eb =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeight_substSimpleExpr x s ei, Nat.add_mul]
    have hb := Expr.redexWeight_substSimpleExpr x s eb
    split <;> simp only [hb, Nat.zero_mul] <;> omega
  | .lam z body =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount]
    have hb := Expr.redexWeight_substSimpleExpr x s body
    split <;> simp only [hb, Nat.zero_mul] <;> omega
  | .call _ args =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeightList_substSimpleExprList x s args]
  | .magic _ _ args =>
    simp only [Expr.substSimpleExpr, Expr.redexWeight, Expr.varCount,
      Expr.redexWeightList_substSimpleExprList x s args]

theorem Expr.redexWeightList_substSimpleExprList (x : Var) (s : Expr) (es : List Expr) :
    Expr.redexWeightList (Expr.substSimpleExprList es x s) =
      Expr.redexWeightList es + Expr.varCountList x es * s.redexWeight := by
  match es with
  | [] => simp only [Expr.substSimpleExprList, Expr.redexWeightList, Expr.varCountList]; omega
  | e :: es =>
    simp only [Expr.substSimpleExprList, Expr.redexWeightList, Expr.varCountList,
      Expr.redexWeight_substSimpleExpr x s e,
      Expr.redexWeightList_substSimpleExprList x s es, Nat.add_mul]
    omega
end

/-- Substitute a simple expression `s` for `x` in `e_tail` when shadow-safe and when doing so
cannot duplicate redexes (either `s` contains no redex, or `x` occurs at most once). -/
def Expr.substSimple (x : Var) (s e_tail : Expr) : Option Expr :=
  if s.isSimple && (s.redexWeight == 0 || decide (e_tail.varCount x ≤ 1)) &&
      e_tail.canSubstSimpleExpr x s then
    some (e_tail.substSimpleExpr x s)
  else
    none

theorem Expr.substSimple_some_iff {x : Var} {s e_tail e' : Expr} :
    Expr.substSimple x s e_tail = some e' ↔
      (s.isSimple = true ∧ (s.redexWeight = 0 ∨ e_tail.varCount x ≤ 1) ∧
        e_tail.canSubstSimpleExpr x s = true) ∧ e_tail.substSimpleExpr x s = e' := by
  simp only [Expr.substSimple]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    simp only [Option.some.injEq, hc, true_and]
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    simp only [reduceCtorEq, false_iff, not_and]
    intro h₁ _; exact hc ⟨⟨h₁.1, h₁.2.1⟩, h₁.2.2⟩

theorem Expr.redexWeight_substSimple_le {x : Var} {e₁ e₂ e' : Expr}
    (h : Expr.substSimple x e₁ e₂ = some e') :
    e'.redexWeight ≤ e₁.redexWeight + e₂.redexWeight := by
  obtain ⟨⟨_, hw, _⟩, rfl⟩ := Expr.substSimple_some_iff.mp h
  rw [Expr.redexWeight_substSimpleExpr]
  rcases hw with hw | hw
  · rw [hw, Nat.mul_zero]; omega
  · have : e₂.varCount x * e₁.redexWeight ≤ 1 * e₁.redexWeight := Nat.mul_le_mul_right _ hw
    omega

/-! ## Root Peephole Reduction Steps and Mutual Simplifier -/

/-- Beta-reduction of `(λ x => body) ea`: identity functions return their argument, simple
arguments are substituted when `Expr.substSimple` allows it, and every other application is
turned into `let x = ea in body`. -/
def betaStep (x : Var) (body ea : Expr) : Expr :=
  if body.isVarOf x then ea
  else if ea.isSimple then
    match Expr.substSimple x ea body with
    | some e' => e'
    | none    => .letIn x ea body
  else .letIn x ea body

/-- Recursive root peephole reductions, which re-enter `simplify` on the reduced expression and
strictly decrease `Expr.redexWeight`:
* closed closure values `.val (.lam x body)` become syntactic lambdas `.lam x body` (and pair /
  sum values containing closures are split so that the closures can be reached);
* `let x = e in x` becomes `e`, and `let` of a simple RHS is substituted;
* applications of (closure values of) lambdas are beta-reduced (`betaStep`). -/
def simplifyHeadRecStep? : Expr → Option Expr
  | .val (.lam x body) =>
      if body.closedIn [x] then some (.lam x body) else none
  | .val (.pair v₀ v₁) =>
      if v₀.redexWeight + v₁.redexWeight = 0 then none
      else some (.pair (.val v₀) (.val v₁))
  | .val (.inl v) =>
      if v.redexWeight = 0 then none else some (.inl (.val v))
  | .val (.inr v) =>
      if v.redexWeight = 0 then none else some (.inr (.val v))
  | .letIn x e₁ e₂ =>
      if e₂.isVarOf x then some e₁ else Expr.substSimple x e₁ e₂
  | .app (.lam x body) ea =>
      some (betaStep x body ea)
  | .app (.val (.lam x body)) ea =>
      if body.closedIn [x] then some (.app (.lam x body) ea) else none
  | _ => none

/-- Non-recursive root projection folding on already-simplified pair expressions and values. -/
def simplifyHeadProj : Expr → Expr
  | .fst (.pair e₀ e₁) => if e₁.isSimple then e₀ else .fst (.pair e₀ e₁)
  | .fst (.val (.pair v₀ _)) => .val v₀
  | .snd (.pair e₀ e₁) => if e₀.isSimple then e₁ else .snd (.pair e₀ e₁)
  | .snd (.val (.pair _ v₁)) => .val v₁
  | e => e

theorem betaStep_redexWeight_lt (x : Var) (body ea : Expr) :
    (betaStep x body ea).redexWeight < 2 + body.redexWeight + ea.redexWeight := by
  unfold betaStep
  split
  · omega
  · split
    · split
      · rename_i e' hsub
        have := Expr.redexWeight_substSimple_le hsub
        omega
      · simp only [Expr.redexWeight]; omega
    · simp only [Expr.redexWeight]; omega

theorem simplifyHeadRecStep?_redexWeight_lt {e e' : Expr}
    (h : simplifyHeadRecStep? e = some e') :
    e'.redexWeight < e.redexWeight := by
  match e with
  | .val v =>
    cases v with
    | lam x body =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [Expr.redexWeight, Val.redexWeight]; omega
      · contradiction
    | pair v₀ v₁ =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        simp only [Expr.redexWeight, Val.redexWeight, beq_iff_eq, hw, ↓reduceIte]; omega
    | inl v =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        simp only [Expr.redexWeight, Val.redexWeight, beq_iff_eq, hw, ↓reduceIte]; omega
    | inr v =>
      simp only [simplifyHeadRecStep?] at h
      split at h
      · contradiction
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        simp only [Expr.redexWeight, Val.redexWeight, beq_iff_eq, hw, ↓reduceIte]; omega
    | lit _ | rawPtr _ _ => simp [simplifyHeadRecStep?] at h
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp only [Expr.redexWeight]; omega
    · have hsub := Expr.redexWeight_substSimple_le h
      simp only [Expr.redexWeight]
      omega
  | .app ef ea =>
    cases ef with
    | lam x body =>
      simp only [simplifyHeadRecStep?, Option.some.injEq] at h
      subst h
      have := betaStep_redexWeight_lt x body ea
      simp only [Expr.redexWeight]
      omega
    | val v =>
      cases v with
      | lam x body =>
        simp only [simplifyHeadRecStep?] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          simp only [Expr.redexWeight, Val.redexWeight]; omega
        · contradiction
      | _ => simp [simplifyHeadRecStep?] at h
    | _ => simp [simplifyHeadRecStep?] at h
  | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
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
      cases v with
      | pair v₀ v₁ =>
        simp only [simplifyHeadProj, Expr.redexWeight, Val.redexWeight, beq_iff_eq]
        split <;> omega
      | _ => exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | .snd inner =>
    cases inner with
    | pair e₀ e₁ =>
      simp only [simplifyHeadProj]
      split
      · simp only [Expr.redexWeight]; omega
      · exact Nat.le_refl _
    | val v =>
      cases v with
      | pair v₀ v₁ =>
        simp only [simplifyHeadProj, Expr.redexWeight, Val.redexWeight, beq_iff_eq]
        split <;> omega
      | _ => exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .letIn _ _ _
  | .lam _ _ | .app _ _ | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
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
  | .magic op retTy args =>
      let r_args := simplifyArgsAux args
      have hle : (Expr.magic op retTy r_args.1).redexWeight ≤ (Expr.magic op retTy args).redexWeight :=
        r_args.2
      let r := simplifyHeadAux (.magic op retTy r_args.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .loop e_init x_acc e_body =>
      let ri := simplifyAux e_init
      let rb := simplifyAux e_body
      have hle : (Expr.loop ri.1 x_acc rb.1).redexWeight ≤ (Expr.loop e_init x_acc e_body).redexWeight := by
        have := ri.2; have := rb.2; simp only [Expr.redexWeight]; omega
      let r := simplifyHeadAux (.loop ri.1 x_acc rb.1)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .val v =>
      have hle : (Expr.val v).redexWeight ≤ (Expr.val v).redexWeight := Nat.le_refl _
      let r := simplifyHeadAux (.val v)
      ⟨r.1, Nat.le_trans r.2 hle⟩
  | .var x => ⟨.var x, Nat.le_refl _⟩
  | .panic => ⟨.panic, Nat.le_refl _⟩
  | .ub => ⟨.ub, Nat.le_refl _⟩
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
      | .val (.lam x body) =>
          if body.closedIn [x] then simplify (.lam x body) else .val (.lam x body)
      | .val (.pair v₀ v₁) =>
          if v₀.redexWeight + v₁.redexWeight = 0 then .val (.pair v₀ v₁)
          else simplify (.pair (.val v₀) (.val v₁))
      | .val (.inl v) =>
          if v.redexWeight = 0 then .val (.inl v) else simplify (.inl (.val v))
      | .val (.inr v) =>
          if v.redexWeight = 0 then .val (.inr v) else simplify (.inr (.val v))
      | .letIn x e₁ e₂ =>
          if e₂.isVarOf x then simplify e₁ else
          match Expr.substSimple x e₁ e₂ with
          | some e' => simplify e'
          | none    => .letIn x e₁ e₂
      | .app (.lam x body) ea => simplify (betaStep x body ea)
      | .app (.val (.lam x body)) ea =>
          if body.closedIn [x] then simplify (.app (.lam x body) ea)
          else .app (.val (.lam x body)) ea
      | .fst (.pair e₀ e₁) =>
          if e₁.isSimple then e₀ else .fst (.pair e₀ e₁)
      | .fst (.val (.pair v₀ _)) => .val v₀
      | .snd (.pair e₀ e₁) =>
          if e₀.isSimple then e₁ else .snd (.pair e₀ e₁)
      | .snd (.val (.pair _ v₁)) => .val v₁
      | e => e := by
  rw [simplifyHead_eq_step]
  match e with
  | .val v =>
    cases v with
    | lit _ | rawPtr _ _ => rfl
    | lam x body => simp only [simplifyHeadRecStep?]; split <;> simp_all [simplifyHeadProj]
    | pair v₀ v₁ => simp only [simplifyHeadRecStep?]; split <;> simp_all [simplifyHeadProj]
    | inl v => simp only [simplifyHeadRecStep?]; split <;> simp_all [simplifyHeadProj]
    | inr v => simp only [simplifyHeadRecStep?]; split <;> simp_all [simplifyHeadProj]
  | .letIn x e₁ e₂ =>
    simp only [simplifyHeadRecStep?]
    by_cases hid : e₂.isVarOf x = true
    · simp only [hid, ↓reduceIte]
    · simp only [hid, Bool.false_eq_true, ↓reduceIte]
      cases Expr.substSimple x e₁ e₂ <;> rfl
  | .app ef ea =>
    cases ef with
    | lam x body => rfl
    | val v =>
      cases v with
      | lam x body => simp only [simplifyHeadRecStep?]; split <;> simp_all [simplifyHeadProj]
      | _ => rfl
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
  | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _
  | .inl _ | .inr _ | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _
  | .call _ _ | .magic _ _ _ | .loop _ _ _ | .panic | .ub =>
    rfl

@[simp] theorem simplify_val (v : Val) : simplify (.val v) = simplifyHead (.val v) := by
  unfold simplify simplifyHead; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_var (x : Var) : simplify (.var x) = .var x := by
  unfold simplify; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_panic : simplify .panic = .panic := by
  unfold simplify; conv => lhs; unfold simplifyAux

@[simp] theorem simplify_ub : simplify .ub = .ub := by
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

@[simp] theorem simplify_magic (op : MagicName) (retTy : Ty) (args : List Expr) :
    simplify (.magic op retTy args) = simplifyHead (.magic op retTy (args.map simplify)) := by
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
