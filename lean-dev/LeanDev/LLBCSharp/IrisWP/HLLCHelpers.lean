/-
  Pure Substitution, Free-Variable Hygiene, and `HLLC.Iris.wp` Combinator Lemmas
  for LLBC# HLLC Translation Builders (`LeanDev/LLBCSharp/IrisWP/HLLCHelpers.lean`).
-/
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.HLLC.Iris.WeakestPre
import LeanDev.HLLC.Iris.Tactics

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Pure `HLLC.Expr.substMany` and Free-Variable Hygiene -/

@[simp]
theorem substMany_nil (e : HLLC.Expr) : e.substMany [] = e := rfl

@[simp]
theorem substMany_cons (e : HLLC.Expr) (x : LLBC.Var) (v : HLLC.Val)
    (bs : List (LLBC.Var × HLLC.Val)) :
    e.substMany ((x, v) :: bs) = (e.subst x v).substMany bs := rfl

theorem substMany_append (e : HLLC.Expr) (bs₁ bs₂ : List (LLBC.Var × HLLC.Val)) :
    e.substMany (bs₁ ++ bs₂) = (e.substMany bs₁).substMany bs₂ :=
  List.foldl_append

theorem substList_eq_map (x : LLBC.Var) (v : HLLC.Val) (es : List HLLC.Expr) :
    HLLC.Expr.substList x v es = es.map (fun e => e.subst x v) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [HLLC.Expr.substList, ih]

@[simp]
theorem substMany_val (v : HLLC.Val) (bs : List (LLBC.Var × HLLC.Val)) :
    (HLLC.Expr.val v).substMany bs = .val v := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp]
theorem substMany_panic (bs : List (LLBC.Var × HLLC.Val)) :
    HLLC.Expr.panic.substMany bs = .panic := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp]
theorem substMany_ub (bs : List (LLBC.Var × HLLC.Val)) :
    HLLC.Expr.ub.substMany bs = .ub := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem substMany_var (x : LLBC.Var) (ρ : HLLCEnv) :
    (HLLC.Expr.var x).substMany ρ =
      match ρ.lookup? x with
      | some hv => .val hv
      | none => .var x := by
  induction ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, HLLCEnv.lookup?]
    by_cases hkx : k = x
    · subst hkx; simp [substMany_val]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

theorem substMany_var_of_lookup?_some {x : LLBC.Var} {ρ : HLLCEnv} {hv : HLLC.Val}
    (h : ρ.lookup? x = some hv) :
    (HLLC.Expr.var x).substMany ρ = .val hv := by
  rw [substMany_var, h]

theorem substMany_var_of_lookup?_none {x : LLBC.Var} {ρ : HLLCEnv}
    (h : ρ.lookup? x = none) :
    (HLLC.Expr.var x).substMany ρ = .var x := by
  rw [substMany_var, h]

@[simp]
theorem substMany_unop (op : LLBC.UnOp) (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.unop op e).substMany ρ = .unop op (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd _ ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem substMany_binop (op : LLBC.BinOp) (e₀ e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.binop op e₀ e₁).substMany ρ = .binop op (e₀.substMany ρ) (e₁.substMany ρ) := by
  induction ρ generalizing e₀ e₁ with
  | nil => rfl
  | cons hd _ ih => exact ih (e₀.subst hd.1 hd.2) (e₁.subst hd.1 hd.2)

@[simp]
theorem substMany_pair (e₀ e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.pair e₀ e₁).substMany ρ = .pair (e₀.substMany ρ) (e₁.substMany ρ) := by
  induction ρ generalizing e₀ e₁ with
  | nil => rfl
  | cons hd _ ih => exact ih (e₀.subst hd.1 hd.2) (e₁.subst hd.1 hd.2)

@[simp]
theorem substMany_fst (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.fst e).substMany ρ = .fst (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd _ ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem substMany_snd (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.snd e).substMany ρ = .snd (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd _ ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem substMany_inl (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.inl e).substMany ρ = .inl (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd _ ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem substMany_inr (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.inr e).substMany ρ = .inr (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd _ ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem substMany_ite (ec et ee : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.ite ec et ee).substMany ρ =
      .ite (ec.substMany ρ) (et.substMany ρ) (ee.substMany ρ) := by
  induction ρ generalizing ec et ee with
  | nil => rfl
  | cons hd _ ih => exact ih (ec.subst hd.1 hd.2) (et.subst hd.1 hd.2) (ee.subst hd.1 hd.2)

@[simp]
theorem substMany_app (ef ea : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.app ef ea).substMany ρ = .app (ef.substMany ρ) (ea.substMany ρ) := by
  induction ρ generalizing ef ea with
  | nil => rfl
  | cons hd _ ih => exact ih (ef.subst hd.1 hd.2) (ea.subst hd.1 hd.2)

@[simp]
theorem substMany_call (fn : LLBC.FunName) (args : List HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.call fn args).substMany ρ = .call fn (args.map (fun e => e.substMany ρ)) := by
  induction ρ generalizing args with
  | nil =>
    change HLLC.Expr.call fn args = HLLC.Expr.call fn (args.map id)
    rw [List.map_id]
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, substList_eq_map]
    rw [ih (args.map (fun e => e.subst k v)), List.map_map]
    rfl

@[simp]
theorem substMany_magic (op : HLLC.MagicName) (τ : HLLC.Ty) (args : List HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.magic op τ args).substMany ρ = .magic op τ (args.map (fun e => e.substMany ρ)) := by
  induction ρ generalizing args with
  | nil =>
    change HLLC.Expr.magic op τ args = HLLC.Expr.magic op τ (args.map id)
    rw [List.map_id]
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, substList_eq_map]
    rw [ih (args.map (fun e => e.subst k v)), List.map_map]
    rfl

@[simp]
theorem substMany_letIn (x : LLBC.Var) (e₁ e₂ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.letIn x e₁ e₂).substMany ρ =
      .letIn x (e₁.substMany ρ) (e₂.substMany (ρ.erase x)) := by
  induction ρ generalizing e₁ e₂ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

@[simp]
theorem substMany_lam (x : LLBC.Var) (body : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.lam x body).substMany ρ = .lam x (body.substMany (ρ.erase x)) := by
  induction ρ generalizing body with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

@[simp]
theorem substMany_loop (e_init : HLLC.Expr) (x : LLBC.Var) (e_body : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.loop e_init x e_body).substMany ρ =
      .loop (e_init.substMany ρ) x (e_body.substMany (ρ.erase x)) := by
  induction ρ generalizing e_init e_body with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

@[simp]
theorem substMany_matchSum (e : HLLC.Expr) (x₀ : LLBC.Var) (e₀ : HLLC.Expr)
    (x₁ : LLBC.Var) (e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).substMany ρ =
      .matchSum (e.substMany ρ)
        x₀ (e₀.substMany (ρ.erase x₀))
        x₁ (e₁.substMany (ρ.erase x₁)) := by
  induction ρ generalizing e e₀ e₁ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    simp only [substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases h₀ : k = x₀ <;> by_cases h₁ : k = x₁
    · subst h₀; subst h₁; simp [ih]
    · subst h₀
      have hx₁ : (x₁ == k) = Bool.false := beq_false_of_ne (Ne.symm h₁)
      simp [h₁, hx₁, ih]
    · subst h₁
      have hx₀ : (x₀ == k) = Bool.false := beq_false_of_ne (Ne.symm h₀)
      simp [h₀, hx₀, ih]
    · have hx₀ : (x₀ == k) = Bool.false := beq_false_of_ne (Ne.symm h₀)
      have hx₁ : (x₁ == k) = Bool.false := beq_false_of_ne (Ne.symm h₁)
      simp [h₀, h₁, hx₀, hx₁, ih]

mutual
theorem subst_comm {x y : LLBC.Var} (hne : x ≠ y) (v₁ v₂ : HLLC.Val) :
    ∀ (e : HLLC.Expr), (e.subst x v₁).subst y v₂ = (e.subst y v₂).subst x v₁
  | .val _ => rfl
  | .var z => by
    simp only [HLLC.Expr.subst]
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = Bool.false := beq_false_of_ne hne
      simp [hzy, HLLC.Expr.subst]
    · have hzx' : (z == x) = Bool.false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy; simp [hzx', HLLC.Expr.subst]
      · have hzy' : (z == y) = Bool.false := beq_false_of_ne hzy
        simp [hzx', hzy', HLLC.Expr.subst]
  | .unop op e => by simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e]
  | .binop op e₀ e₁ => by
    simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e₀, subst_comm hne v₁ v₂ e₁]
  | .pair e₀ e₁ => by
    simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e₀, subst_comm hne v₁ v₂ e₁]
  | .fst e => by simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e]
  | .snd e => by simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e]
  | .inl e => by simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e]
  | .inr e => by simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ e]
  | .ite ec et ee => by
    simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ ec,
      subst_comm hne v₁ v₂ et, subst_comm hne v₁ v₂ ee]
  | .app ef ea => by
    simp [HLLC.Expr.subst, subst_comm hne v₁ v₂ ef, subst_comm hne v₁ v₂ ea]
  | .call fn args => by simp [HLLC.Expr.subst, substList_comm hne v₁ v₂ args]
  | .magic op τ args => by simp [HLLC.Expr.subst, substList_comm hne v₁ v₂ args]
  | .letIn z e₁ e₂ => by
    simp only [HLLC.Expr.subst, subst_comm hne v₁ v₂ e₁]
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = Bool.false := beq_false_of_ne hne
      simp [hzy]
    · have hzx' : (z == x) = Bool.false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy; simp [hzx']
      · have hzy' : (z == y) = Bool.false := beq_false_of_ne hzy
        simp [hzx', hzy', subst_comm hne v₁ v₂ e₂]
  | .lam z body => by
    simp only [HLLC.Expr.subst]
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = Bool.false := beq_false_of_ne hne
      simp [hzy]
    · have hzx' : (z == x) = Bool.false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy; simp [hzx']
      · have hzy' : (z == y) = Bool.false := beq_false_of_ne hzy
        simp [hzx', hzy', subst_comm hne v₁ v₂ body]
  | .loop ei z eb => by
    simp only [HLLC.Expr.subst, subst_comm hne v₁ v₂ ei]
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = Bool.false := beq_false_of_ne hne
      simp [hzy]
    · have hzx' : (z == x) = Bool.false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy; simp [hzx']
      · have hzy' : (z == y) = Bool.false := beq_false_of_ne hzy
        simp [hzx', hzy', subst_comm hne v₁ v₂ eb]
  | .matchSum e x₀ e₀ x₁ e₁ => by
    simp only [HLLC.Expr.subst, subst_comm hne v₁ v₂ e]
    congr 1
    · by_cases h₀x : x₀ = x
      · subst h₀x
        have h₀y : (x₀ == y) = Bool.false := beq_false_of_ne hne
        simp [h₀y]
      · have h₀x' : (x₀ == x) = Bool.false := beq_false_of_ne h₀x
        by_cases h₀y : x₀ = y
        · subst h₀y; simp [h₀x']
        · have h₀y' : (x₀ == y) = Bool.false := beq_false_of_ne h₀y
          simp [h₀x', h₀y', subst_comm hne v₁ v₂ e₀]
    · by_cases h₁x : x₁ = x
      · subst h₁x
        have h₁y : (x₁ == y) = Bool.false := beq_false_of_ne hne
        simp [h₁y]
      · have h₁x' : (x₁ == x) = Bool.false := beq_false_of_ne h₁x
        by_cases h₁y : x₁ = y
        · subst h₁y; simp [h₁x']
        · have h₁y' : (x₁ == y) = Bool.false := beq_false_of_ne h₁y
          simp [h₁x', h₁y', subst_comm hne v₁ v₂ e₁]
  | .panic => rfl
  | .ub => rfl

theorem substList_comm {x y : LLBC.Var} (hne : x ≠ y) (v₁ v₂ : HLLC.Val) :
    ∀ (es : List HLLC.Expr),
      HLLC.Expr.substList y v₂ (HLLC.Expr.substList x v₁ es) =
      HLLC.Expr.substList x v₁ (HLLC.Expr.substList y v₂ es)
  | [] => rfl
  | e :: es => by
    simp [HLLC.Expr.substList, subst_comm hne v₁ v₂ e, substList_comm hne v₁ v₂ es]
end

private theorem mem_erase_ne {ρ : HLLCEnv} {x k : LLBC.Var} {v : HLLC.Val}
    (h : (k, v) ∈ ρ.erase x) : k ≠ x := by
  induction ρ with
  | nil => cases h
  | cons hd _ ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [HLLCEnv.erase] at h
    split at h
    · exact ih h
    · rename_i hne
      rcases List.mem_cons.mp h with heq | htl
      · cases heq; exact hne
      · exact ih htl

theorem subst_substMany_of_not_mem {bs : HLLCEnv} {x : LLBC.Var} (hv : HLLC.Val)
    (hnot : ∀ k v, (k, v) ∈ bs → k ≠ x) (e : HLLC.Expr) :
    (e.substMany bs).subst x hv = (e.subst x hv).substMany bs := by
  induction bs generalizing e with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    have hkx : k ≠ x := hnot k v (.head _)
    simp only [substMany_cons]
    rw [ih (fun k' v' hm => hnot k' v' (.tail _ hm)) (e.subst k v),
      subst_comm hkx v hv e]

theorem subst_substMany_erase (k : HLLC.Expr) (ρ : HLLCEnv) (x : LLBC.Var) (hv : HLLC.Val) :
    (k.substMany (ρ.erase x)).subst x hv = k.substMany (ρ.set x hv) := by
  rw [HLLCEnv.set, substMany_cons]
  exact subst_substMany_of_not_mem hv (fun _ _ hm => mem_erase_ne hm) k

theorem substMany_reverse_eq_of_nodup {xs : List LLBC.Var} {vs : List HLLC.Val}
    (hlen : xs.length = vs.length) (hnodup : xs.Nodup) (e : HLLC.Expr) :
    e.substMany (xs.zip vs).reverse = e.substMany (xs.zip vs) := by
  induction xs generalizing vs e with
  | nil => cases vs <;> simp at hlen ⊢
  | cons x xs ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.zip_cons_cons, List.reverse_cons, substMany_append,
        substMany_cons, substMany_nil]
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hnot : ∀ k w, (k, w) ∈ (xs.zip vs).reverse → k ≠ x := by
        intro k w hm hk
        subst hk
        exact hx_not (List.of_mem_zip (List.mem_reverse.mp hm)).1
      rw [subst_substMany_of_not_mem v hnot e]
      exact ih (Nat.succ.inj hlen) (List.nodup_cons.mp hnodup).2 (e.subst x v)

/-- Sequentially set a list of `(Var, HLLC.Val)` bindings in `ρ` from left to right. -/
def setList (ρ : HLLCEnv) : List (LLBC.Var × HLLC.Val) → HLLCEnv
  | [] => ρ
  | (x, v) :: rest => setList (ρ.set x v) rest

@[simp]
theorem setList_nil (ρ : HLLCEnv) : setList ρ [] = ρ := rfl

@[simp]
theorem setList_cons (ρ : HLLCEnv) (x : LLBC.Var) (v : HLLC.Val)
    (rest : List (LLBC.Var × HLLC.Val)) :
    setList ρ ((x, v) :: rest) = setList (ρ.set x v) rest := rfl

theorem lookup?_setList_congr {ρ₀ ρ₁ : HLLCEnv} {bs : List (LLBC.Var × HLLC.Val)} {y : LLBC.Var}
    (hy : ρ₀.lookup? y = ρ₁.lookup? y) :
    (setList ρ₀ bs).lookup? y = (setList ρ₁ bs).lookup? y := by
  induction bs generalizing ρ₀ ρ₁ with
  | nil => exact hy
  | cons hd _ ih =>
    apply ih
    simp only [HLLCEnv.lookup?_set]
    split
    · rfl
    · exact hy

theorem lookup?_setList_of_not_mem (ρ : HLLCEnv) (bs : List (LLBC.Var × HLLC.Val)) {y : LLBC.Var}
    (hy : y ∉ bs.map Prod.fst) :
    (setList ρ bs).lookup? y = ρ.lookup? y := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    have hyx : y ≠ x := fun h => hy (h ▸ List.mem_cons_self ..)
    have hytl : y ∉ tl.map Prod.fst := fun hm => hy (List.mem_cons_of_mem _ hm)
    rw [setList_cons, ih _ hytl, HLLCEnv.lookup?_set]
    simp [hyx]

theorem substMany_congr_lookup {ρ₀ ρ₁ : HLLCEnv} :
    ∀ {e : HLLC.Expr}, (∀ x, e.hasVar x = Bool.true → ρ₀.lookup? x = ρ₁.lookup? x) →
      e.substMany ρ₀ = e.substMany ρ₁
  | .val _, _ => by simp
  | .var x, h => by
    rw [substMany_var, substMany_var, h x (by simp [HLLC.Expr.hasVar])]
  | .unop op e, h => by
    simp [substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .binop op e₀ e₁, h => by
    simp [substMany_congr_lookup (e := e₀) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      substMany_congr_lookup (e := e₁) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .pair e₀ e₁, h => by
    simp [substMany_congr_lookup (e := e₀) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      substMany_congr_lookup (e := e₁) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .fst e, h => by
    simp [substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .snd e, h => by
    simp [substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .inl e, h => by
    simp [substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .inr e, h => by
    simp [substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .ite ec et ee, h => by
    simp [substMany_congr_lookup (e := ec) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      substMany_congr_lookup (e := et) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      substMany_congr_lookup (e := ee) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .app ef ea, h => by
    simp [substMany_congr_lookup (e := ef) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      substMany_congr_lookup (e := ea) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .call fn args, h => by
    simp only [substMany_call]
    congr 1
    exact substMany_list_congr args h
  | .magic op τ args, h => by
    simp only [substMany_magic]
    congr 1
    exact substMany_list_congr args h
  | .letIn y e₁ e₂, h => by
    simp only [substMany_letIn]
    congr 1
    · exact substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))
    · refine substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split
      · rfl
      · rename_i hne
        exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .lam y body, h => by
    simp only [substMany_lam]
    congr 1
    refine substMany_congr_lookup (fun x hx => ?_)
    rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
    split
    · rfl
    · rename_i hne
      exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .loop ei y eb, h => by
    simp only [substMany_loop]
    congr 1
    · exact substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))
    · refine substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split
      · rfl
      · rename_i hne
        exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .matchSum e x₀ e₀ x₁ e₁, h => by
    simp only [substMany_matchSum]
    congr 1
    · exact substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))
    · refine substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split; · rfl
      rename_i hne; exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
    · refine substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split; · rfl
      rename_i hne; exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .panic, _ => by simp
  | .ub, _ => by simp
where
  substMany_list_congr :
      ∀ (es : List HLLC.Expr),
        (∀ x, HLLC.Expr.hasVarList x es = Bool.true → ρ₀.lookup? x = ρ₁.lookup? x) →
        es.map (fun e => e.substMany ρ₀) = es.map (fun e => e.substMany ρ₁)
    | [], _ => rfl
    | e :: es, h => by
      simp only [List.map_cons]
      rw [substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVarList, hx])),
        substMany_list_congr es (fun x hx => h x (by simp [HLLC.Expr.hasVarList, hx]))]

theorem substMany_erase_of_lookup?_none {ρ : HLLCEnv} {x : LLBC.Var}
    (h : ρ.lookup? x = none) (e : HLLC.Expr) :
    e.substMany (ρ.erase x) = e.substMany ρ := by
  refine substMany_congr_lookup (fun y _ => ?_)
  rw [HLLCEnv.lookup?_erase]
  split
  · rename_i heq; subst heq; exact h.symm
  · rfl

theorem substMany_erase_tmpVar {ρ : HLLCEnv} (hno : ρ.NoTmpVars) (idx : Nat) (e : HLLC.Expr) :
    e.substMany (ρ.erase (tmpVar idx)) = e.substMany ρ :=
  substMany_erase_of_lookup?_none (hno idx) e

theorem substMany_set_of_hasVar_false {e : HLLC.Expr} {x : LLBC.Var}
    (hx : e.hasVar x = Bool.false) (ρ : HLLCEnv) (hv : HLLC.Val) :
    e.substMany (ρ.set x hv) = e.substMany ρ := by
  refine substMany_congr_lookup (fun y hy => ?_)
  have hne : y ≠ x := fun h => by subst h; rw [hx] at hy; cases hy
  simp [hne]

theorem subst_of_hasVar_false {e : HLLC.Expr} {x : LLBC.Var}
    (hx : e.hasVar x = Bool.false) (hv : HLLC.Val) :
    e.subst x hv = e :=
  HLLC.Iris.subst_of_hasVar_false x hv e hx

@[simp]
theorem substMany_mkTupleExpr (es : List HLLC.Expr) (ρ : HLLCEnv) :
    (mkTupleExpr es).substMany ρ = mkTupleExpr (es.map (fun e => e.substMany ρ)) := by
  induction es with
  | nil => simp [mkTupleExpr]
  | cons e es ih =>
    cases es with
    | nil => simp [mkTupleExpr]
    | cons _ _ => simp [mkTupleExpr, ih]

@[simp]
theorem substMany_accTupleExpr (xs : List LLBC.Var) (ρ : HLLCEnv) :
    (accTupleExpr xs).substMany ρ =
      mkTupleExpr (xs.map (fun x => (HLLC.Expr.var x).substMany ρ)) := by
  unfold accTupleExpr
  rw [substMany_mkTupleExpr, List.map_map]
  rfl

@[simp]
theorem substMany_sumInj (j m : Nat) (e : HLLC.Expr) (ρ : HLLCEnv) :
    (sumInj j m e).substMany ρ = sumInj j m (e.substMany ρ) := by
  induction j generalizing m with
  | zero => unfold sumInj; by_cases hm : m ≤ 1 <;> simp [hm]
  | succ j ih => unfold sumInj; by_cases hm : m ≤ 1 <;> simp [hm, ih (m - 1)]

theorem mkTupleExpr_hasVar_false {es : List HLLC.Expr} {z : LLBC.Var}
    (h : ∀ e ∈ es, e.hasVar z = Bool.false) :
    (mkTupleExpr es).hasVar z = Bool.false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => exact h e (.head _)
    | cons e₁ rest =>
      simp only [mkTupleExpr, HLLC.Expr.hasVar, Bool.or_eq_false_iff]
      exact ⟨h e (.head _), ih (fun e' hm => h e' (.tail _ hm))⟩

theorem accTupleExpr_hasVar_false {xs : List LLBC.Var} {z : LLBC.Var} (hz : z ∉ xs) :
    (accTupleExpr xs).hasVar z = Bool.false := by
  unfold accTupleExpr
  refine mkTupleExpr_hasVar_false fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact beq_false_of_ne (fun h => hz (h ▸ hx))

@[simp]
theorem sumInj_hasVar (j m : Nat) (e : HLLC.Expr) (z : LLBC.Var) :
    (sumInj j m e).hasVar z = e.hasVar z := by
  induction j generalizing m with
  | zero => unfold sumInj; by_cases hm : m ≤ 1 <;> simp [hm, HLLC.Expr.hasVar]
  | succ j ih => unfold sumInj; by_cases hm : m ≤ 1 <;> simp [hm, HLLC.Expr.hasVar, ih (m - 1)]

theorem bindValSyms_hasVar_false (v : Val) (e k : HLLC.Expr) {z : LLBC.Var}
    (he : e.hasVar z = Bool.false)
    (hk : k.hasVar z = Bool.false ∨ ∃ σ ∈ v.allSyms, z = symVar σ) :
    (bindValSyms v e k).hasVar z = Bool.false := by
  induction v generalizing e k with
  | sym σ _ =>
    simp only [bindValSyms, HLLC.Expr.hasVar, he, Bool.false_or]
    rcases hk with h | ⟨σ', hm, rfl⟩
    · simp [h]
    · simp only [Val.allSyms, List.mem_singleton] at hm; subst hm; simp
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₁ : (bindValSyms v₁ (.snd e) k).hasVar z = Bool.false ∨
        ∃ σ ∈ v₀.allSyms, z = symVar σ := by
      rcases hk with h | ⟨σ, hm, rfl⟩
      · exact .inl (ih₁ (.snd e) k he (.inl h))
      · rcases List.mem_append.mp (by simpa [Val.allSyms] using hm) with h₀ | h₁
        · exact .inr ⟨σ, h₀, rfl⟩
        · exact .inl (ih₁ (.snd e) k he (.inr ⟨σ, h₁, rfl⟩))
    exact ih₀ (.fst e) _ he h₁
  | left v _ ih =>
    have hem : (HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).hasVar z =
        Bool.false := by
      by_cases hz : z = tmpVar 0
      · subst hz; simp [HLLC.Expr.hasVar, he]
      · simp [HLLC.Expr.hasVar, he]
    exact ih _ k hem (hk.imp id fun ⟨σ, hm, h⟩ => ⟨σ, by simpa [Val.allSyms] using hm, h⟩)
  | right v _ ih =>
    have hem : (HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).hasVar z =
        Bool.false := by
      by_cases hz : z = tmpVar 0
      · subst hz; simp [HLLC.Expr.hasVar, he]
      · simp [HLLC.Expr.hasVar, he]
    exact ih _ k hem (hk.imp id fun ⟨σ, hm, h⟩ => ⟨σ, by simpa [Val.allSyms] using hm, h⟩)
  | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih e k he (hk.imp id fun ⟨σ, hm, h⟩ => ⟨σ, by simpa [Val.allSyms] using hm, h⟩)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases hk with h | ⟨σ, hm, _⟩
    · exact h
    · simp [Val.allSyms] at hm

theorem bindValSyms_hasVar_tmpVar_false (v : Val) (e k : HLLC.Expr) (idx : Nat)
    (he : e.hasVar (tmpVar idx) = Bool.false) (hk : k.hasVar (tmpVar idx) = Bool.false) :
    (bindValSyms v e k).hasVar (tmpVar idx) = Bool.false :=
  bindValSyms_hasVar_false v e k he (.inl hk)

theorem bindValSyms_hasVar_imp (v : Val) (e k : HLLC.Expr) {z : LLBC.Var}
    (h : (bindValSyms v e k).hasVar z = Bool.true) :
    e.hasVar z = Bool.true ∨ (k.hasVar z = Bool.true ∧ ∀ σ ∈ v.allSyms, z ≠ symVar σ) := by
  by_cases he : e.hasVar z = Bool.true
  · exact .inl he
  · have he_f : e.hasVar z = Bool.false := Bool.eq_false_iff.mpr he
    right
    by_cases hk : k.hasVar z = Bool.true
    · refine ⟨hk, fun σ hσ hz => ?_⟩
      rw [bindValSyms_hasVar_false v e k he_f (.inr ⟨σ, hσ, hz⟩)] at h
      cases h
    · have hk_f : k.hasVar z = Bool.false := Bool.eq_false_iff.mpr hk
      rw [bindValSyms_hasVar_false v e k he_f (.inl hk_f)] at h
      cases h

theorem letTuple_hasVar_false (xs : List LLBC.Var) :
    ∀ (e_tup body : HLLC.Expr) (tmpBase : Nat) {z : LLBC.Var},
      e_tup.hasVar z = Bool.false → (z ∈ xs ∨ body.hasVar z = Bool.false) →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false := by
  induction xs with
  | nil =>
    intro e_tup body tmpBase z he hb; dsimp [letTuple]
    by_cases ht : tmpVar tmpBase = z
    · subst ht; simp [HLLC.Expr.hasVar, he]
    · rcases hb with hm | hb'
      · cases hm
      · simp [HLLC.Expr.hasVar, he, hb']
  | cons x rest ih =>
    intro e_tup body tmpBase z he hb
    cases rest with
    | nil =>
      dsimp [letTuple]
      by_cases hx : x = z
      · subst hx; simp [HLLC.Expr.hasVar, he]
      · rcases hb with hm | hb'
        · exact False.elim (hx (List.mem_singleton.mp hm).symm)
        · simp [HLLC.Expr.hasVar, he, hb']
    | cons x₁ rx =>
      dsimp [letTuple]
      by_cases ht : tmpVar tmpBase = z
      · subst ht; simp [HLLC.Expr.hasVar, he]
      · by_cases hx : x = z
        · subst hx; simp [HLLC.Expr.hasVar, he]
        · have hb' : z ∈ x₁ :: rx ∨ body.hasVar z = Bool.false := by
            rcases hb with hm | h
            · rcases List.mem_cons.mp hm with rfl | htl
              · exact False.elim (hx rfl)
              · exact .inl htl
            · exact .inr h
          have hi := ih (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
            (by simp [HLLC.Expr.hasVar, ht]) hb'
          simp [HLLC.Expr.hasVar, he, hi]

theorem letTuple_hasVar_imp :
    ∀ (xs : List LLBC.Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) {y : LLBC.Var},
      (letTuple xs e_tup body tmpBase).hasVar y = Bool.true →
      (∀ x ∈ xs, ∀ idx, tmpBase ≤ idx → x ≠ tmpVar idx) →
      (∀ idx, tmpBase ≤ idx → body.hasVar (tmpVar idx) = Bool.false) →
      e_tup.hasVar y = Bool.true ∨ (body.hasVar y = Bool.true ∧ y ∉ xs)
  | [], _, _, _, _, h, _, _ => by
    simp only [letTuple, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.imp id fun ⟨_, hb⟩ => ⟨hb, List.not_mem_nil⟩
  | [x], _, _, _, _, h, _, _ => by
    simp only [letTuple, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    exact h.imp id fun ⟨hne, hb⟩ => ⟨hb, by simp [Ne.symm hne]⟩
  | x :: x₁ :: rx, e_tup, body, tmpBase, y, h, hxs, hbody => by
    simp only [letTuple, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true,
      bne_iff_ne, beq_iff_eq] at h
    rcases h with he | ⟨hne_t, ht_eq | ⟨hne_x, hrest⟩⟩
    · exact .inl he
    · exact False.elim (hne_t ht_eq)
    · rcases letTuple_hasVar_imp (x₁ :: rx) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        hrest (fun z hz idx hidx => hxs z (.tail _ hz) idx (by omega))
        (fun idx hidx => hbody idx (by omega)) with hsnd | ⟨hb, hnot⟩
      · simp only [HLLC.Expr.hasVar, beq_iff_eq] at hsnd
        exact False.elim (hne_t hsnd)
      · exact .inr ⟨hb, fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hne_x rfl
          · exact hnot hm'⟩

theorem letTuple_subst_of_not_mem :
    ∀ (xs : List LLBC.Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) {y : LLBC.Var} (v : HLLC.Val),
      y ∉ xs → (∀ j, tmpBase ≤ j → y ≠ tmpVar j) →
      (letTuple xs e_tup body tmpBase).subst y v =
        letTuple xs (e_tup.subst y v) (body.subst y v) tmpBase
  | [], e_tup, body, tmpBase, y, v, _, hy_tmp => by
    have hne : (tmpVar tmpBase == y) = Bool.false :=
      beq_false_of_ne (hy_tmp tmpBase (Nat.le_refl _)).symm
    simp [letTuple, HLLC.Expr.subst, hne]
  | [x], e_tup, body, tmpBase, y, v, hy_xs, _ => by
    have hne : (x == y) = Bool.false :=
      beq_false_of_ne fun h => hy_xs (h ▸ List.mem_singleton_self _)
    simp [letTuple, HLLC.Expr.subst, hne]
  | x :: x₁ :: rx, e_tup, body, tmpBase, y, v, hy_xs, hy_tmp => by
    have hne_t : (tmpVar tmpBase == y) = Bool.false :=
      beq_false_of_ne (hy_tmp tmpBase (Nat.le_refl _)).symm
    have hne_x : (x == y) = Bool.false :=
      beq_false_of_ne fun h => hy_xs (h ▸ List.mem_cons_self ..)
    have hne_tl : y ∉ x₁ :: rx := fun hm => hy_xs (List.mem_cons_of_mem _ hm)
    have ih := letTuple_subst_of_not_mem (x₁ :: rx) (.snd (.var (tmpVar tmpBase))) body
      (tmpBase + 1) v hne_tl (fun j hj => hy_tmp j (by omega))
    simp only [letTuple, HLLC.Expr.subst, hne_t, Bool.false_eq_true, ↓reduceIte, hne_x, ih]

theorem letTuple_subst_of_mem :
    ∀ (xs : List LLBC.Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) {y : LLBC.Var} (v : HLLC.Val),
      y ∈ xs → (∀ j, tmpBase ≤ j → y ≠ tmpVar j) →
      (letTuple xs e_tup body tmpBase).subst y v =
        letTuple xs (e_tup.subst y v) body tmpBase
  | [], _, _, _, _, _, hy_xs, _ => by cases hy_xs
  | [x], e_tup, body, tmpBase, y, v, hy_xs, _ => by
    rcases List.mem_singleton.mp hy_xs with rfl
    simp [letTuple, HLLC.Expr.subst]
  | x :: x₁ :: rx, e_tup, body, tmpBase, y, v, hy_xs, hy_tmp => by
    have hne_t : (tmpVar tmpBase == y) = Bool.false :=
      beq_false_of_ne (hy_tmp tmpBase (Nat.le_refl _)).symm
    by_cases hyx : y = x
    · subst hyx
      simp [letTuple, HLLC.Expr.subst, hne_t]
    · have hne_x : (x == y) = Bool.false := beq_false_of_ne (Ne.symm hyx)
      have hy_tl : y ∈ x₁ :: rx := by
        rcases List.mem_cons.mp hy_xs with rfl | hm
        · exact False.elim (hyx rfl)
        · exact hm
      have ih := letTuple_subst_of_mem (x₁ :: rx) (.snd (.var (tmpVar tmpBase))) body
        (tmpBase + 1) v hy_tl (fun j hj => hy_tmp j (by omega))
      simp only [letTuple, HLLC.Expr.subst, hne_t, Bool.false_eq_true, ↓reduceIte, hne_x, ih]

theorem matchExit_hasVar_false :
    ∀ (e_exit : HLLC.Expr) (K : List HLLC.Expr) (d : Nat) {z : LLBC.Var},
      e_exit.hasVar z = Bool.false → (∀ k ∈ K, k.hasVar z = Bool.false) →
      (matchExit e_exit K d).hasVar z = Bool.false
  | _, [], _, _, _, _ => rfl
  | _, [k], _, _, _, hk => hk k (.head _)
  | e_exit, k :: k₁ :: ks, d, z, he, hk => by
    dsimp [matchExit]
    have ih := matchExit_hasVar_false (.var (tmpVar (100 + 2 * d + 1))) (k₁ :: ks) (d + 1) (z := z)
    by_cases hz : z = tmpVar (100 + 2 * d + 1)
    · subst hz; simp [HLLC.Expr.hasVar, he, hk k (.head _)]
    · have hvar : (HLLC.Expr.var (tmpVar (100 + 2 * d + 1))).hasVar z = Bool.false :=
        beq_false_of_ne (Ne.symm hz)
      have hrest := ih hvar (fun k' hm => hk k' (.tail _ hm))
      simp [HLLC.Expr.hasVar, he, hk k (.head _), hrest]

/-! ## 2. Convenience, Tuple, and `letTuple` `wp` Rules -/

section WpHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
  {E : CoPset} {prog : HLLC.Prog}

theorem wp_letIn_bind (x : LLBC.Var) (e₁ e₂ : HLLC.Expr) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (.letIn x e₁ e₂) Φ =
      HLLC.Iris.wpWith MSpecs E prog e₁ (HLLC.Iris.bindVal Φ fun v₁ =>
        HLLC.Iris.wpWith MSpecs E prog (.letIn x (.val v₁) e₂) Φ) := by
  rw [HLLC.Iris.wpWith_letIn]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v₁ => simp

theorem wp_substMany_letIn_val (x : LLBC.Var) (v₁ : HLLC.Val) (e₂ : HLLC.Expr)
    (ρ : HLLCEnv) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.letIn x (.val v₁) e₂).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₂.substMany (ρ.set x v₁)) Φ := by
  rw [substMany_letIn, substMany_val, HLLC.Iris.wpWith_letIn_val, subst_substMany_erase]

theorem wp_substMany_letIn_bind (x : LLBC.Var) (e₁ e₂ : HLLC.Expr)
    (ρ : HLLCEnv) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.letIn x e₁ e₂).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₁.substMany ρ) (HLLC.Iris.bindVal Φ fun v₁ =>
        HLLC.Iris.wpWith MSpecs E prog (e₂.substMany (ρ.set x v₁)) Φ) := by
  rw [substMany_letIn, HLLC.Iris.wpWith_letIn]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v₁ => simp [subst_substMany_erase]

private theorem wpArgs_congr (es : List HLLC.Expr) {Φ₁ Φ₂ : HLLC.Iris.Post GF}
    {K₁ K₂ : List HLLC.Val → IProp GF}
    (hΦ : Φ₁ .panic = Φ₂ .panic)
    (hK : ∀ vs, vs.length = es.length → iprop(|={E}=> K₁ vs) = iprop(|={E}=> K₂ vs)) :
    HLLC.Iris.wpArgsWith MSpecs E prog es Φ₁ K₁ = HLLC.Iris.wpArgsWith MSpecs E prog es Φ₂ K₂ := by
  induction es generalizing K₁ K₂ with
  | nil =>
    simp only [HLLC.Iris.wpArgsWith_nil]
    exact hK [] rfl
  | cons e rest ih =>
    simp only [HLLC.Iris.wpArgsWith_cons]
    congr 1; funext r; cases r with
    | panic => exact hΦ
    | val v =>
      dsimp only [HLLC.Iris.bindVal]
      exact ih (fun vs hlen => hK (v :: vs) (by simp [hlen]))

theorem wp_mkTupleExpr_eq_wpArgs (es : List HLLC.Expr) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (mkTupleExpr es) Φ =
      HLLC.Iris.wpArgsWith MSpecs E prog es Φ (fun vs => iprop(|={E}=> Φ (.val (mkTupleVal vs)))) := by
  induction es generalizing Φ with
  | nil =>
    simp [mkTupleExpr, mkTupleVal, HLLC.Iris.fupd_idem_eq]
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [mkTupleExpr, HLLC.Iris.wpArgsWith_cons, HLLC.Iris.wpArgsWith_nil]
      refine HLLC.Iris.wpWith_congr_fupd fun r => ?_
      cases r with
      | panic => rfl
      | val v => simp [mkTupleVal, HLLC.Iris.fupd_idem_eq]
    | cons e₁ tl =>
      dsimp only [mkTupleExpr]
      rw [HLLC.Iris.wpWith_pair, HLLC.Iris.wpArgsWith_cons]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v₀ =>
        dsimp only [HLLC.Iris.bindVal]
        rw [ih _]
        refine wpArgs_congr (e₁ :: tl) rfl fun vs hlen => ?_
        cases vs with
        | nil => simp at hlen
        | cons v₁ rest_vs =>
          simp [mkTupleVal, HLLC.Iris.fupd_idem_eq]

@[simp]
theorem wp_mkTupleExpr_vals (vs : List HLLC.Val) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (mkTupleExpr (vs.map HLLC.Expr.val)) Φ =
      iprop(|={E}=> Φ (.val (mkTupleVal vs))) := by
  rw [wp_mkTupleExpr_eq_wpArgs]
  change HLLC.Iris.wpArgsWith MSpecs E prog (HLLC.Iris.EctxItem.valExprs vs) Φ _ = _
  simp [HLLC.Iris.fupd_idem_eq]

theorem wp_mkTupleExpr_vals_eq (vs : List HLLC.Val) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (mkTupleExpr (vs.map HLLC.Expr.val)) Φ =
      HLLC.Iris.wpWith MSpecs E prog (.val (mkTupleVal vs)) Φ := by
  simp

theorem wp_mkTupleExpr_bind (vs : List HLLC.Val) (e : HLLC.Expr) (rest : List HLLC.Expr)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (mkTupleExpr (vs.map HLLC.Expr.val ++ e :: rest)) Φ =
      HLLC.Iris.wpWith MSpecs E prog e (HLLC.Iris.bindVal Φ fun v =>
        HLLC.Iris.wpWith MSpecs E prog (mkTupleExpr ((vs ++ [v]).map HLLC.Expr.val ++ rest)) Φ) := by
  simp only [wp_mkTupleExpr_eq_wpArgs, HLLC.Iris.wpArgsWith_append]
  have hL : List.map HLLC.Expr.val vs = HLLC.Iris.EctxItem.valExprs vs := rfl
  rw [hL, HLLC.Iris.wpArgsWith_valExprs, HLLC.Iris.fupd_wpArgsWith, HLLC.Iris.wpArgsWith_cons]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v =>
    have hR : List.map HLLC.Expr.val (vs ++ [v]) =
        HLLC.Iris.EctxItem.valExprs (vs ++ [v]) := rfl
    dsimp only [HLLC.Iris.bindVal]
    rw [hR, HLLC.Iris.wpArgsWith_valExprs, HLLC.Iris.fupd_wpArgsWith]
    simp

mutual
private theorem hasVar_subst_self (x : LLBC.Var) (v : HLLC.Val) :
    ∀ (e : HLLC.Expr), (e.subst x v).hasVar x = Bool.false
  | .val _ | .panic | .ub => rfl
  | .var y => by
    dsimp [HLLC.Expr.subst, HLLC.Expr.hasVar]
    by_cases hyx : y = x
    · subst hyx; simp [HLLC.Expr.hasVar]
    · simp [HLLC.Expr.hasVar, beq_false_of_ne hyx]
  | .unop _ e | .fst e | .snd e | .inl e | .inr e => by
    simpa [HLLC.Expr.subst, HLLC.Expr.hasVar] using hasVar_subst_self x v e
  | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => by
    simp [HLLC.Expr.subst, HLLC.Expr.hasVar, hasVar_subst_self x v e₀, hasVar_subst_self x v e₁]
  | .ite ec et ee => by
    simp [HLLC.Expr.subst, HLLC.Expr.hasVar,
      hasVar_subst_self x v ec, hasVar_subst_self x v et, hasVar_subst_self x v ee]
  | .matchSum e x₀ e₀ x₁ e₁ => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, hasVar_subst_self x v e,
      Bool.false_or, Bool.or_eq_false_iff]
    constructor
    · by_cases h₀ : x₀ = x <;> simp [h₀, hasVar_subst_self x v e₀]
    · by_cases h₁ : x₁ = x <;> simp [h₁, hasVar_subst_self x v e₁]
  | .letIn z e₁ e₂ | .loop e₁ z e₂ => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, hasVar_subst_self x v e₁, Bool.false_or]
    by_cases hz : z = x <;> simp [hz, hasVar_subst_self x v e₂]
  | .lam z body => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar]
    by_cases hz : z = x <;> simp [hz, hasVar_subst_self x v body]
  | .call _ args | .magic _ _ args => hasVarList_substList_self x v args

private theorem hasVarList_substList_self (x : LLBC.Var) (v : HLLC.Val) :
    ∀ (es : List HLLC.Expr), HLLC.Expr.hasVarList x (HLLC.Expr.substList x v es) = Bool.false
  | [] => rfl
  | e :: es => by
    simp [HLLC.Expr.substList, HLLC.Expr.hasVarList,
      hasVar_subst_self x v e, hasVarList_substList_self x v es]
end

mutual
private theorem hasVar_subst_of_false (y : LLBC.Var) (v : HLLC.Val) {x : LLBC.Var} :
    ∀ (e : HLLC.Expr), e.hasVar x = Bool.false → (e.subst y v).hasVar x = Bool.false
  | .val _, _ | .panic, _ | .ub, _ => rfl
  | .var z, hz => by
    dsimp [HLLC.Expr.subst]
    by_cases hzy : z = y
    · subst hzy; simp [HLLC.Expr.hasVar]
    · simp [hzy, hz]
  | .unop _ e, hz | .fst e, hz | .snd e, hz | .inl e, hz | .inr e, hz => by
    simpa [HLLC.Expr.subst, HLLC.Expr.hasVar] using hasVar_subst_of_false y v e hz
  | .binop _ e₀ e₁, hz | .pair e₀ e₁, hz | .app e₀ e₁, hz => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_false_iff] at hz ⊢
    exact ⟨hasVar_subst_of_false y v e₀ hz.1, hasVar_subst_of_false y v e₁ hz.2⟩
  | .ite ec et ee, hz => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_false_iff] at hz ⊢
    exact ⟨⟨hasVar_subst_of_false y v ec hz.1.1, hasVar_subst_of_false y v et hz.1.2⟩,
      hasVar_subst_of_false y v ee hz.2⟩
  | .matchSum e x₀ e₀ x₁ e₁, hz => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hz ⊢
    refine ⟨⟨hasVar_subst_of_false y v e hz.1.1, ?_⟩, ?_⟩
    · by_cases h₀ : x₀ = y
      · subst h₀; simpa using hz.1.2
      · by_cases hx₀ : x₀ = x
        · subst hx₀; simp
        · simp [h₀, hx₀] at hz ⊢; exact hasVar_subst_of_false y v e₀ hz.1.2
    · by_cases h₁ : x₁ = y
      · subst h₁; simpa using hz.2
      · by_cases hx₁ : x₁ = x
        · subst hx₁; simp
        · simp [h₁, hx₁] at hz ⊢; exact hasVar_subst_of_false y v e₁ hz.2
  | .letIn z e₁ e₂, hz | .loop e₁ z e₂, hz => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hz ⊢
    refine ⟨hasVar_subst_of_false y v e₁ hz.1, ?_⟩
    by_cases hz_y : z = y
    · subst hz_y; simpa using hz.2
    · by_cases hz_x : z = x
      · subst hz_x; simp
      · simp [hz_y, hz_x] at hz ⊢; exact hasVar_subst_of_false y v e₂ hz.2
  | .lam z body, hz => by
    simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.and_eq_false_iff] at hz ⊢
    by_cases hz_y : z = y
    · subst hz_y; simpa using hz
    · by_cases hz_x : z = x
      · subst hz_x; simp
      · simp [hz_y, hz_x] at hz ⊢; exact hasVar_subst_of_false y v body hz
  | .call _ args, hz | .magic _ _ args, hz => by
    simpa [HLLC.Expr.subst, HLLC.Expr.hasVar] using hasVarList_substList_of_false y v args hz

private theorem hasVarList_substList_of_false (y : LLBC.Var) (v : HLLC.Val) {x : LLBC.Var} :
    ∀ (es : List HLLC.Expr), HLLC.Expr.hasVarList x es = Bool.false →
      HLLC.Expr.hasVarList x (HLLC.Expr.substList y v es) = Bool.false
  | [], _ => rfl
  | e :: es, hz => by
    simp only [HLLC.Expr.substList, HLLC.Expr.hasVarList, Bool.or_eq_false_iff] at hz ⊢
    exact ⟨hasVar_subst_of_false y v e hz.1, hasVarList_substList_of_false y v es hz.2⟩
end

private theorem hasVar_substMany_of_false {x : LLBC.Var} (bs : HLLCEnv) :
    ∀ {e : HLLC.Expr}, e.hasVar x = Bool.false → (e.substMany bs).hasVar x = Bool.false := by
  induction bs with
  | nil => intro _ h; exact h
  | cons hd _ ih =>
    intro e h; exact ih (hasVar_subst_of_false hd.1 hd.2 e h)

private theorem hasVar_substMany_of_mem {bs : HLLCEnv} {x : LLBC.Var} {v : HLLC.Val}
    (hm : (x, v) ∈ bs) (e : HLLC.Expr) : (e.substMany bs).hasVar x = Bool.false := by
  induction bs generalizing e with
  | nil => cases hm
  | cons hd tail ih =>
    rcases hd with ⟨y, w⟩
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      exact hasVar_substMany_of_false tail (hasVar_subst_self x v e)
    · exact ih htl (e.subst y w)

private theorem wpArgs_eq_vals {es : List HLLC.Expr} {vs : List HLLC.Val}
    (h : List.Forall₂ (fun e hv =>
      ∀ Ψ : HLLC.Iris.Post GF, HLLC.Iris.wpWith MSpecs E prog e Ψ = iprop(|={E}=> Ψ (.val hv))) es vs)
    (Φ_panic : HLLC.Iris.Post GF) (K : List HLLC.Val → IProp GF) :
    HLLC.Iris.wpArgsWith MSpecs E prog es Φ_panic K = iprop(|={E}=> K vs) := by
  induction h generalizing K with
  | nil => simp
  | @cons e hv rest vs he _ ih =>
    simp only [HLLC.Iris.wpArgsWith_cons, he, HLLC.Iris.bindVal_val, ih, HLLC.Iris.fupd_idem_eq]

private theorem forall₂_map_left {α β γ : Type _} {R : β → γ → Prop} {f : α → β}
    {xs : List α} {ys : List γ} (h : List.Forall₂ (fun a c => R (f a) c) xs ys) :
    List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons hr ih

theorem wp_substMany_mkTupleExpr_vals {es : List HLLC.Expr} {vs : List HLLC.Val} {ρ : HLLCEnv}
    (h : List.Forall₂ (fun e hv =>
      ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv))) es vs)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr es).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (mkTupleVal vs))) := by
  rw [substMany_mkTupleExpr, wp_mkTupleExpr_eq_wpArgs]
  rw [wpArgs_eq_vals (forall₂_map_left h), HLLC.Iris.fupd_idem_eq]

theorem wp_accTupleExpr_substMany {xs : List LLBC.Var} {vs : List HLLC.Val} {ρ : HLLCEnv}
    (h : List.Forall₂ (fun x hv => ρ.lookup? x = some hv) xs vs)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((accTupleExpr xs).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (mkTupleVal vs))) := by
  unfold accTupleExpr
  refine wp_substMany_mkTupleExpr_vals ?_ Φ
  refine forall₂_map_left (h.imp (fun hx Ψ => ?_))
  rw [substMany_var_of_lookup?_some hx, HLLC.Iris.wpWith_val]

theorem wp_letTuple_bind (xs : List LLBC.Var) (e_tup body : HLLC.Expr) (tmpBase : Nat)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (letTuple xs e_tup body tmpBase) Φ =
      HLLC.Iris.wpWith MSpecs E prog e_tup (HLLC.Iris.bindVal Φ fun v_tup =>
        HLLC.Iris.wpWith MSpecs E prog (letTuple xs (.val v_tup) body tmpBase) Φ) := by
  cases xs with
  | nil => exact wp_letIn_bind (tmpVar tmpBase) e_tup body Φ
  | cons x rest =>
    cases rest with
    | nil => exact wp_letIn_bind x e_tup body Φ
    | cons _ _ => exact wp_letIn_bind (tmpVar tmpBase) e_tup _ Φ

private theorem wp_substMany_letIn_bind_val (x : LLBC.Var) (e₁ e₂ : HLLC.Expr)
    (ρ : HLLCEnv) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.letIn x e₁ e₂).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₁.substMany ρ) (HLLC.Iris.bindVal Φ fun v₁ =>
        HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.letIn x (.val v₁) e₂).substMany ρ) Φ) := by
  rw [wp_substMany_letIn_bind]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v₁ => exact (wp_substMany_letIn_val x v₁ e₂ ρ Φ).symm

theorem wp_substMany_letTuple_bind (xs : List LLBC.Var) (e_tup body : HLLC.Expr)
    (tmpBase : Nat) (ρ : HLLCEnv) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((letTuple xs e_tup body tmpBase).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e_tup.substMany ρ) (HLLC.Iris.bindVal Φ fun v_tup =>
        HLLC.Iris.wpWith MSpecs E prog ((letTuple xs (.val v_tup) body tmpBase).substMany ρ) Φ) := by
  cases xs with
  | nil => exact wp_substMany_letIn_bind_val (tmpVar tmpBase) e_tup body ρ Φ
  | cons x rest =>
    cases rest with
    | nil => exact wp_substMany_letIn_bind_val x e_tup body ρ Φ
    | cons _ _ => exact wp_substMany_letIn_bind_val (tmpVar tmpBase) e_tup _ ρ Φ

private theorem exists_mem_zip_of_mem {α β : Type _} :
    ∀ {xs : List α} {ys : List β} {x : α},
      xs.length = ys.length → x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | a :: xs, b :: ys, x, hlen, hx => by
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ⟨b, .head _⟩
    · obtain ⟨y, hy⟩ := exists_mem_zip_of_mem (Nat.succ.inj hlen) htl
      exact ⟨y, .tail _ hy⟩

theorem wp_letTuple_val :
    ∀ {xs : List LLBC.Var} {vs : List HLLC.Val} {body : HLLC.Expr} {tmpBase : Nat},
      xs.length = vs.length →
      (∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j) →
      (∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false) →
      ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wpWith MSpecs E prog (letTuple xs (.val (mkTupleVal vs)) body tmpBase) Φ =
          HLLC.Iris.wpWith MSpecs E prog (body.substMany (xs.zip vs).reverse) Φ
  | [], [], body, tmpBase, _, _, hbody, Φ => by
    simp [letTuple, HLLC.Iris.wpWith_letIn_val, subst_of_hasVar_false (hbody tmpBase (Nat.le_refl _))]
  | [x], [v], body, _, _, _, _, Φ => by
    simp [letTuple, mkTupleVal, HLLC.Iris.wpWith_letIn_val]
  | x :: x₁ :: rx, v :: v₁ :: rv, body, tmpBase, hlen, hxs, hbody, Φ => by
    let v_tl := mkTupleVal (v₁ :: rv)
    have htx : (x == tmpVar tmpBase) = Bool.false :=
      beq_false_of_ne (hxs x (.head _) tmpBase (Nat.le_refl _))
    have ht_not : tmpVar tmpBase ∉ x₁ :: rx := fun hm =>
      (hxs (tmpVar tmpBase) (.tail _ hm) tmpBase (Nat.le_refl _)) rfl
    have ht_lt : ∀ j, tmpBase + 1 ≤ j → tmpVar tmpBase ≠ tmpVar j := fun j hj heq => by
      have : tmpBase = j := tmpVar_inj.mp heq
      omega
    dsimp [letTuple, mkTupleVal]
    rw [HLLC.Iris.wpWith_letIn_val]
    simp only [HLLC.Expr.subst, htx, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [letTuple_subst_of_not_mem (x₁ :: rx) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
      (.pair v v_tl) ht_not ht_lt]
    simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte,
      subst_of_hasVar_false (hbody tmpBase (Nat.le_refl _)) (.pair v v_tl)]
    rw [HLLC.Iris.wpWith_letIn, HLLC.Iris.wpWith_fst_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
    have hx_lt : ∀ j, tmpBase + 1 ≤ j → x ≠ tmpVar j :=
      fun j hj => hxs x (.head _) j (by omega)
    by_cases hmem : x ∈ x₁ :: rx
    · rw [letTuple_subst_of_mem (x₁ :: rx) _ body (tmpBase + 1) v hmem hx_lt]
      simp only [HLLC.Expr.subst]
      rw [wp_letTuple_bind, HLLC.Iris.wpWith_snd_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
      rw [wp_letTuple_val (Nat.succ.inj hlen)
        (fun y hy j hj => hxs y (.tail _ hy) j (by omega))
        (fun j hj => hbody j (by omega))]
      obtain ⟨w, hw⟩ := exists_mem_zip_of_mem (Nat.succ.inj hlen) hmem
      have hsub : (body.substMany ((x₁ :: rx).zip (v₁ :: rv)).reverse).subst x v =
          body.substMany ((x₁ :: rx).zip (v₁ :: rv)).reverse :=
        subst_of_hasVar_false (hasVar_substMany_of_mem (List.mem_reverse.mpr hw) body) v
      have hsub' : body.substMany (((x, v) :: (x₁, v₁) :: rx.zip rv).reverse) =
          body.substMany ((x₁ :: rx).zip (v₁ :: rv)).reverse := by
        change body.substMany (((x, v) :: ((x₁ :: rx).zip (v₁ :: rv))).reverse) = _
        rw [List.reverse_cons, substMany_append, substMany_cons, substMany_nil, hsub]
      rw [hsub']
    · rw [letTuple_subst_of_not_mem (x₁ :: rx) _ body (tmpBase + 1) v hmem hx_lt]
      simp only [HLLC.Expr.subst]
      rw [wp_letTuple_bind, HLLC.Iris.wpWith_snd_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
      rw [wp_letTuple_val (Nat.succ.inj hlen)
        (fun y hy j hj => hxs y (.tail _ hy) j (by omega))
        (fun j hj => hasVar_subst_of_false x v body (hbody j (by omega)))]
      have hnot : ∀ k w, (k, w) ∈ ((x₁ :: rx).zip (v₁ :: rv)).reverse → k ≠ x := by
        intro k w hm hk; subst hk
        exact hmem (List.of_mem_zip (List.mem_reverse.mp hm)).1
      rw [← subst_substMany_of_not_mem v hnot body]
      simp [List.zip_cons_cons, List.reverse_cons, substMany_append]
  | [], _ :: _, _, _, hlen, _, _, _ | _ :: _, [], _, _, hlen, _, _, _
  | [_], _ :: _ :: _, _, _, hlen, _, _, _ | _ :: _ :: _, [_], _, _, hlen, _, _, _ => by
    simp at hlen

theorem wp_letTuple_val_of_nodup {xs : List LLBC.Var} {vs : List HLLC.Val}
    {body : HLLC.Expr} {tmpBase : Nat}
    (hlen : xs.length = vs.length) (hnodup : xs.Nodup)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (letTuple xs (.val (mkTupleVal vs)) body tmpBase) Φ =
      HLLC.Iris.wpWith MSpecs E prog (body.substMany (xs.zip vs)) Φ := by
  rw [wp_letTuple_val hlen hxs hbody, substMany_reverse_eq_of_nodup hlen hnodup]

theorem wp_substMany_letTuple_val :
    ∀ {xs : List LLBC.Var} {vs : List HLLC.Val} {body : HLLC.Expr} {ρ : HLLCEnv} {tmpBase : Nat},
      xs.length = vs.length →
      (∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j) →
      (∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false) →
      ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wpWith MSpecs E prog ((letTuple xs (.val (mkTupleVal vs)) body tmpBase).substMany ρ) Φ =
          HLLC.Iris.wpWith MSpecs E prog (body.substMany (setList ρ (xs.zip vs))) Φ
  | [], [], body, ρ, tmpBase, _, _, hbody, Φ => by
    dsimp [letTuple, mkTupleVal]
    rw [wp_substMany_letIn_val, substMany_set_of_hasVar_false (hbody tmpBase (Nat.le_refl _))]
  | [x], [v], body, ρ, _, _, _, _, Φ => by
    dsimp [letTuple, mkTupleVal]
    rw [wp_substMany_letIn_val]
  | x :: x₁ :: rx, v :: v₁ :: rv, body, ρ, tmpBase, hlen, hxs, hbody, Φ => by
    let t := tmpVar tmpBase
    let v_tl := mkTupleVal (v₁ :: rv)
    let ρ₁ := ρ.set t (.pair v v_tl)
    let ρ₂ := ρ₁.set x v
    dsimp [letTuple, mkTupleVal]
    rw [wp_substMany_letIn_val, wp_substMany_letIn_bind]
    have hfst_eq : (HLLC.Expr.fst (.var t)).substMany ρ₁ = .fst (.val (.pair v v_tl)) := by
      rw [substMany_fst, substMany_var_of_lookup?_some (hv := .pair v v_tl) (by simp [ρ₁])]
    rw [hfst_eq, HLLC.Iris.wpWith_fst_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
    rw [wp_substMany_letTuple_bind]
    have hxt : t ≠ x := (hxs x (.head _) tmpBase (Nat.le_refl _)).symm
    have hsnd_eq : (HLLC.Expr.snd (.var t)).substMany ρ₂ = .snd (.val (.pair v v_tl)) := by
      rw [substMany_snd, substMany_var_of_lookup?_some (hv := .pair v v_tl) (by simp [ρ₂, ρ₁, hxt])]
    rw [hsnd_eq, HLLC.Iris.wpWith_snd_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
    rw [wp_substMany_letTuple_val (Nat.succ.inj hlen)
      (fun y hy j hj => hxs y (.tail _ hy) j (by omega))
      (fun j hj => hbody j (by omega))]
    have heq : body.substMany (setList ρ₂ ((x₁ :: rx).zip (v₁ :: rv))) =
        body.substMany (setList (ρ.set x v) ((x₁ :: rx).zip (v₁ :: rv))) := by
      refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
      have hyt : y ≠ t := fun h => by subst h; rw [hbody tmpBase (Nat.le_refl _)] at hy; cases hy
      simp [ρ₂, ρ₁, hyt]
    rw [heq]
    rfl
  | [], _ :: _, _, _, _, hlen, _, _, _ | _ :: _, [], _, _, _, hlen, _, _, _
  | [_], _ :: _ :: _, _, _, _, hlen, _, _, _ | _ :: _ :: _, [_], _, _, _, hlen, _, _, _ => by
    simp at hlen

/-! ## 3. `bindValSyms` `wp` Rules -/

theorem lookup?_bindValSymsEnv_of_not_mem_allSyms (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv)
    {y : LLBC.Var} (hy : ∀ σ ∈ v.allSyms, y ≠ symVar σ) :
    (bindValSymsEnv v hv ρ).lookup? y = ρ.lookup? y := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    have hne : y ≠ symVar σ := hy σ (by simp [Val.allSyms])
    simp [bindValSymsEnv, hne]
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ : ∀ σ ∈ v₀.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simp [Val.allSyms, h])
    have h₁ : ∀ σ ∈ v₁.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simp [Val.allSyms, h])
    cases hv with
    | pair a b => dsimp [bindValSymsEnv]; rw [ih₁ b _ h₁, ih₀ a _ h₀]
    | _ => simp only [bindValSymsEnv]; rw [ih₁ _ _ h₁, ih₀ _ _ h₀]
  | left v _ ih =>
    have hv' : ∀ σ ∈ v.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simpa [Val.allSyms] using h)
    cases hv with
    | inl a => exact ih a ρ hv'
    | _ => exact ih _ ρ hv'
  | right v _ ih =>
    have hv' : ∀ σ ∈ v.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simpa [Val.allSyms] using h)
    cases hv with
    | inr a => exact ih a ρ hv'
    | _ => exact ih _ ρ hv'
  | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih hv ρ (fun σ h => hy σ (by simpa [Val.allSyms] using h))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem valLiveAgree_of_evalVal {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (h : EvalVal Ω ρ v (some hv)) : ValLiveAgree v hv hv := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv with
  | lit l => cases hout; exact .lit l _
  | rawPtr bi off τ => cases hout; exact .rawPtr bi off τ _
  | sym σ τ => exact .sym σ τ hv
  | @pair v₀ v₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some w₀ =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some w₁ =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hout
        subst hout
        exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left v τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hout
      subst hout
      exact .left τ (ih rfl)
  | @right v τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hout
      subst hout
      exact .right τ (ih rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hout)
  | borrowShr τ _ _ => exact .borrowShr _ τ hv
  | borrowRes τ _ _ => exact .borrowRes _ τ hv
  | bot _ | loanMut _ _ | ignored _ => cases hout

theorem wp_substMany_bindValSyms {v : Val} {hv : HLLC.Val} {e k : HLLC.Expr} {ρ : HLLCEnv}
    (he : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)))
    (hshape : ValLiveAgree v hv hv)
    (hno_sym : ∀ σ ∈ v.allSyms, e.hasVar (symVar σ) = Bool.false)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((bindValSyms v e k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (bindValSymsEnv v hv ρ)) Φ := by
  induction v generalizing hv e k ρ with
  | sym σ _ =>
    dsimp [bindValSyms, bindValSymsEnv]
    rw [wp_substMany_letIn_bind, he]
    simp
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hshape with | @pair _ _ hv₀ hv₁ _ _ hs₀ hs₁ =>
    dsimp [bindValSyms, bindValSymsEnv]
    have he₀ : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.fst e).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₀)) := by
      intro Ψ
      rw [substMany_fst, HLLC.Iris.wpWith_fst, he]
      simp [HLLC.Iris.fupd_idem_eq]
    rw [ih₀ he₀ hs₀ (fun σ h => hno_sym σ (by simp [Val.allSyms, h]))]
    let ρ₀ := bindValSymsEnv v₀ hv₀ ρ
    have he_eq : e.substMany ρ₀ = e.substMany ρ := by
      refine substMany_congr_lookup (fun y hy =>
        lookup?_bindValSymsEnv_of_not_mem_allSyms v₀ hv₀ ρ (fun σ hσ heq => ?_))
      subst heq
      rw [hno_sym σ (by simp [Val.allSyms, hσ])] at hy; cases hy
    have he₁ : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.snd e).substMany ρ₀) Ψ = iprop(|={E}=> Ψ (.val hv₁)) := by
      intro Ψ
      rw [substMany_snd, he_eq, HLLC.Iris.wpWith_snd, he]
      simp [HLLC.Iris.fupd_idem_eq]
    exact ih₁ he₁ hs₁ (fun σ h => hno_sym σ (by simp [Val.allSyms, h]))
  | left v _ ih =>
    cases hshape with | @left _ _ hv₀ _ hs =>
    dsimp [bindValSyms, bindValSymsEnv]
    let em := HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
    have hem : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpWith MSpecs E prog (em.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₀)) := by
      intro Ψ
      simp only [em, substMany_matchSum, substMany_panic,
        substMany_var_of_lookup?_none (by simp : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none)]
      rw [HLLC.Iris.wpWith_matchSum, he]
      simp [HLLC.Expr.subst, HLLC.Iris.fupd_idem_eq]
    refine ih hem hs (fun σ h => ?_)
    have hs₀ := hno_sym σ (by simpa [Val.allSyms] using h)
    have hne : (tmpVar 0 == symVar σ) = Bool.false := beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
    simp [HLLC.Expr.hasVar, hs₀, hne]
  | right v _ ih =>
    cases hshape with | @right _ _ hv₀ _ hs =>
    dsimp [bindValSyms, bindValSymsEnv]
    let em := HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
    have hem : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpWith MSpecs E prog (em.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₀)) := by
      intro Ψ
      simp only [em, substMany_matchSum, substMany_panic,
        substMany_var_of_lookup?_none (by simp : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none)]
      rw [HLLC.Iris.wpWith_matchSum, he]
      simp [HLLC.Expr.subst, HLLC.Iris.fupd_idem_eq]
    refine ih hem hs (fun σ h => ?_)
    have hs₀ := hno_sym σ (by simpa [Val.allSyms] using h)
    have hne : (tmpVar 0 == symVar σ) = Bool.false := beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
    simp [HLLC.Expr.hasVar, hs₀, hne]
  | borrowMut _ _ ih =>
    cases hshape with | borrowMut _ hs =>
    exact ih he hs (fun σ h => hno_sym σ (by simpa [Val.allSyms] using h))
  | loanShr _ _ ih =>
    cases hshape with | loanShr _ hs =>
    exact ih he hs (fun σ h => hno_sym σ (by simpa [Val.allSyms] using h))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem wp_substMany_bindValSyms_val {v : Val} {hv : HLLC.Val} {k : HLLC.Expr} {ρ : HLLCEnv}
    (hshape : ValLiveAgree v hv hv) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((bindValSyms v (.val hv) k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (bindValSymsEnv v hv ρ)) Φ :=
  wp_substMany_bindValSyms (fun _ => by simp) hshape (fun _ _ => rfl) Φ

theorem wp_bindValSyms_val {v : Val} {hv : HLLC.Val} {k : HLLC.Expr}
    (hshape : ValLiveAgree v hv hv) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (bindValSyms v (.val hv) k) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (bindValSymsEnv v hv [])) Φ := by
  simpa using wp_substMany_bindValSyms_val (ρ := []) hshape Φ

/-! ## 4. Loop Combinators (`valInj`, `sumInj`, `matchExit`, `bindExitVars`, `buildLoopExpr`) -/

/-- Value counterpart to `sumInj`. -/
def valInj (j : Nat) (m : Nat) (v : HLLC.Val) : HLLC.Val :=
  if m ≤ 1 then v
  else match j with
  | 0 => .inl v
  | j' + 1 => .inr (valInj j' (m - 1) v)

@[simp]
theorem valInj_of_le_one {m : Nat} (hm : m ≤ 1) (j : Nat) (v : HLLC.Val) :
    valInj j m v = v := by
  unfold valInj; split <;> first | rfl | omega

@[simp]
theorem valInj_zero {m : Nat} (hm : 1 < m) (v : HLLC.Val) :
    valInj 0 m v = .inl v := by
  unfold valInj; split <;> first | omega | rfl

@[simp]
theorem valInj_succ {j m : Nat} (hm : 1 < m) (v : HLLC.Val) :
    valInj (j + 1) m v = .inr (valInj j (m - 1) v) := by
  conv => lhs; unfold valInj
  split <;> first | omega | rfl

theorem wp_sumInj (j m : Nat) (e : HLLC.Expr) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (sumInj j m e) Φ =
      HLLC.Iris.wpWith MSpecs E prog e (HLLC.Iris.bindVal Φ fun v =>
        iprop(|={E}=> Φ (.val (valInj j m v)))) := by
  induction j generalizing m Φ with
  | zero =>
    unfold sumInj
    by_cases hm : m ≤ 1
    · simp only [hm, ↓reduceIte, valInj_of_le_one hm]
      refine HLLC.Iris.wpWith_congr_fupd fun r => ?_
      cases r <;> simp [HLLC.Iris.fupd_idem_eq]
    · have hlt : 1 < m := by omega
      simp only [hm, ↓reduceIte, HLLC.Iris.wpWith_inl, valInj_zero hlt]
  | succ j ih =>
    unfold sumInj
    by_cases hm : m ≤ 1
    · simp only [hm, ↓reduceIte, valInj_of_le_one hm]
      refine HLLC.Iris.wpWith_congr_fupd fun r => ?_
      cases r <;> simp [HLLC.Iris.fupd_idem_eq]
    · have hlt : 1 < m := by omega
      simp only [hm, ↓reduceIte, HLLC.Iris.wpWith_inr, valInj_succ hlt]
      rw [ih (m - 1) _]
      refine HLLC.Iris.wpWith_congr_fupd fun r => ?_
      cases r <;> simp [HLLC.Iris.fupd_idem_eq]

@[simp]
theorem wp_sumInj_val (j m : Nat) (v : HLLC.Val) (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (sumInj j m (.val v)) Φ =
      iprop(|={E}=> Φ (.val (valInj j m v))) := by
  rw [wp_sumInj, HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq]

theorem wp_matchExit_valInj_gen :
    ∀ (K : List HLLC.Expr) (d j : Nat) (hj : j < K.length)
      (e_exit : HLLC.Expr) (ρ₀ ρ : HLLCEnv) (v : HLLC.Val),
      (∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpWith MSpecs E prog (e_exit.substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (valInj j K.length v)))) →
      (∀ idx, 100 + 2 * d ≤ idx → ρ.lookup? (tmpVar idx) = none) →
      (∀ idx, 100 + 2 * d ≤ idx → (K[j]'hj).hasVar (tmpVar idx) = Bool.false) →
      (∀ y, (K[j]'hj).hasVar y = Bool.true → ρ.lookup? y = ρ₀.lookup? y) →
      ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wpWith MSpecs E prog ((matchExit e_exit K d).substMany ρ) Φ =
          HLLC.Iris.wpWith MSpecs E prog ((K[j]'hj).substMany ρ₀) Φ
  | [], _, _, hj, _, _, _, _, _, _, _, _, _ => by cases hj
  | [k], d, j, hj, e_exit, ρ₀, ρ, v, _, _, _, hagree, Φ => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    dsimp [matchExit] at hagree ⊢
    rw [substMany_congr_lookup hagree]
  | k₀ :: k₁ :: ks, d, j, hj, e_exit, ρ₀, ρ, v, he, hρ, htmp, hagree, Φ => by
    let x₀ := tmpVar (100 + 2 * d)
    let x₁ := tmpVar (100 + 2 * d + 1)
    dsimp [matchExit]
    rw [substMany_matchSum, HLLC.Iris.wpWith_matchSum, he]
    cases j with
    | zero =>
      simp only [valInj_zero (by simp : 1 < (k₀ :: k₁ :: ks).length),
        HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith, subst_substMany_erase]
      dsimp only [List.getElem_cons_zero] at htmp hagree ⊢
      rw [substMany_set_of_hasVar_false (htmp (100 + 2 * d) (Nat.le_refl _))]
      rw [substMany_congr_lookup hagree]
    | succ j' =>
      have hj' : j' < (k₁ :: ks).length := Nat.lt_of_succ_lt_succ hj
      let v' := valInj j' (k₁ :: ks).length v
      simp only [valInj_succ (by simp : 1 < (k₀ :: k₁ :: ks).length),
        HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith, subst_substMany_erase]
      refine wp_matchExit_valInj_gen (k₁ :: ks) (d + 1) j' hj' (.var x₁) ρ₀ (ρ.set x₁ v') v
        (fun Ψ => by
          rw [substMany_var_of_lookup?_some (hv := v') (by simp [x₁]), HLLC.Iris.wpWith_val])
        (fun idx hidx => by
          have hne : tmpVar idx ≠ x₁ := fun h => by
            have := tmpVar_inj.mp h; omega
          simp [HLLCEnv.lookup?_set, hne, hρ idx (by omega)])
        (fun idx hidx => htmp idx (by omega))
        (fun y hy => by
          have hne : y ≠ x₁ := fun h => by
            subst h
            have h1 := htmp (100 + 2 * d + 1) (by omega)
            simp only [List.getElem_cons_succ] at h1
            rw [h1] at hy; cases hy
          simp [HLLCEnv.lookup?_set, hne, hagree y hy])
        Φ

theorem wp_substMany_matchExit_valInj {K : List HLLC.Expr} {d j : Nat} (hj : j < K.length)
    (v : HLLC.Val) {ρ : HLLCEnv}
    (hρ : ∀ idx, 100 + 2 * d ≤ idx → ρ.lookup? (tmpVar idx) = none)
    (htmp : ∀ idx, 100 + 2 * d ≤ idx → (K[j]'hj).hasVar (tmpVar idx) = Bool.false)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((matchExit (.val (valInj j K.length v)) K d).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((K[j]'hj).substMany ρ) Φ :=
  wp_matchExit_valInj_gen K d j hj (.val (valInj j K.length v)) ρ ρ v
    (fun _ => by simp) hρ htmp (fun _ _ => rfl) Φ

theorem wp_matchExit_valInj {K : List HLLC.Expr} {j : Nat} (hj : j < K.length)
    (v : HLLC.Val)
    (htmp : ∀ idx, 100 ≤ idx → (K[j]'hj).hasVar (tmpVar idx) = Bool.false)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (matchExit (.val (valInj j K.length v)) K) Φ =
      HLLC.Iris.wpWith MSpecs E prog (K[j]'hj) Φ := by
  simpa using wp_substMany_matchExit_valInj (d := 0) (ρ := []) hj v (fun _ _ => rfl) htmp Φ

theorem wp_matchExit_valInj_bang {K : List HLLC.Expr} {j : Nat} (hj : j < K.length)
    (v : HLLC.Val)
    (htmp : ∀ idx, 100 ≤ idx → (K[j]! : HLLC.Expr).hasVar (tmpVar idx) = Bool.false)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (matchExit (.val (valInj j K.length v)) K) Φ =
      HLLC.Iris.wpWith MSpecs E prog (K[j]!) Φ := by
  have hbang : K[j]! = K[j]'hj := getElem!_pos K j hj
  rw [hbang] at htmp ⊢
  exact wp_matchExit_valInj hj v htmp Φ

theorem wp_substMany_matchExit_bindExitVars_valInj :
    ∀ (K_exit : List HLLC.Expr) (exitVarsList : List (List LLBC.Var)) (d j : Nat)
      (hj : j < K_exit.length) (hlen : exitVarsList.length = K_exit.length)
      (ρ : HLLCEnv) (vs : List HLLC.Val),
      ρ.lookup? (exitScrutVar d) = some (valInj j K_exit.length (mkTupleVal vs)) →
      (exitVarsList[j]'(by omega)).length = vs.length →
      (∀ x ∈ exitVarsList[j]'(by omega), ∀ idx, 1 ≤ idx → x ≠ tmpVar idx) →
      (∀ idx, 1 ≤ idx → (K_exit[j]'hj).hasVar (tmpVar idx) = Bool.false) →
      ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wpWith MSpecs E prog
          ((matchExit (.var (exitScrutVar d)) (bindExitVars exitVarsList K_exit d) d).substMany ρ)
          Φ =
          HLLC.Iris.wpWith MSpecs E prog
            ((K_exit[j]'hj).substMany (setList ρ ((exitVarsList[j]'(by omega)).zip vs))) Φ
  | [], _, _, _, hj, _, _, _, _, _, _, _, _ => by cases hj
  | [k], exitVarsList, d, j, hj, hlen, ρ, vs, hscrut, hvs, hvars, hnotmp, Φ => by
    rcases exitVarsList with _ | ⟨ev, _ | _⟩ <;> try (simp at hlen)
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    dsimp [bindExitVars, matchExit] at hscrut hvs hvars hnotmp ⊢
    rw [wp_substMany_letTuple_bind,
      substMany_var_of_lookup?_some (by simpa [valInj] using hscrut),
      HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
    exact wp_substMany_letTuple_val hvs hvars hnotmp Φ
  | k₀ :: k₁ :: ks, exitVarsList, d, j, hj, hlen, ρ, vs, hscrut, hvs, hvars, hnotmp, Φ => by
    rcases exitVarsList with _ | ⟨ev₀, _ | ⟨ev₁, evs⟩⟩ <;> try (simp at hlen)
    have hcons : bindExitVars (ev₀ :: ev₁ :: evs) (k₀ :: k₁ :: ks) d =
        letTuple ev₀ (.var (tmpVar (100 + 2 * d))) k₀ 1 ::
          bindExitVars (ev₁ :: evs) (k₁ :: ks) (d + 1) := rfl
    have hne_b : bindExitVars (ev₁ :: evs) (k₁ :: ks) (d + 1) ≠ [] := by
      cases ks <;> simp [bindExitVars]
    have hmatch : matchExit (.var (exitScrutVar d))
        (bindExitVars (ev₀ :: ev₁ :: evs) (k₀ :: k₁ :: ks) d) d =
        .matchSum (.var (exitScrutVar d)) (tmpVar (100 + 2 * d))
          (letTuple ev₀ (.var (tmpVar (100 + 2 * d))) k₀ 1)
          (tmpVar (100 + 2 * d + 1))
          (matchExit (.var (tmpVar (100 + 2 * d + 1)))
            (bindExitVars (ev₁ :: evs) (k₁ :: ks) (d + 1)) (d + 1)) := by
      rw [hcons]
      cases hbd : bindExitVars (ev₁ :: evs) (k₁ :: ks) (d + 1) with
      | nil => exact False.elim (hne_b hbd)
      | cons _ _ => rfl
    rw [hmatch, substMany_matchSum, HLLC.Iris.wpWith_matchSum,
      substMany_var_of_lookup?_some hscrut, HLLC.Iris.wpWith_val]
    cases j with
    | zero =>
      simp only [valInj_zero (by simp : 1 < (k₀ :: k₁ :: ks).length),
        HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith, subst_substMany_erase]
      dsimp only [List.getElem_cons_zero] at hvs hvars hnotmp ⊢
      let x₀ := tmpVar (100 + 2 * d)
      rw [wp_substMany_letTuple_bind,
        substMany_var_of_lookup?_some (hv := mkTupleVal vs) (by simp),
        HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith,
        wp_substMany_letTuple_val hvs hvars hnotmp]
      congr 1
      refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
      have hne : y ≠ x₀ := fun h => by
        subst h; rw [hnotmp (100 + 2 * d) (by omega)] at hy; cases hy
      simp [x₀, hne]
    | succ j' =>
      have hj' : j' < (k₁ :: ks).length := Nat.lt_of_succ_lt_succ hj
      simp only [valInj_succ (by simp : 1 < (k₀ :: k₁ :: ks).length),
        HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith, subst_substMany_erase]
      change HLLC.Iris.wpWith MSpecs E prog
        ((matchExit (.var (exitScrutVar (d + 1))) (bindExitVars (ev₁ :: evs) (k₁ :: ks) (d + 1)) (d + 1)).substMany
          (ρ.set (exitScrutVar (d + 1)) (valInj j' (k₁ :: ks).length (mkTupleVal vs)))) Φ = _
      rw [wp_substMany_matchExit_bindExitVars_valInj (k₁ :: ks) (ev₁ :: evs) (d + 1) j' hj'
        (by simpa using hlen) _ vs (by simp [exitScrutVar]) hvs hvars hnotmp Φ]
      congr 1
      refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
      have hne : y ≠ exitScrutVar (d + 1) := fun h => by
        subst h
        have h1 := hnotmp (100 + 2 * d + 1) (by omega)
        simp only [List.getElem_cons_succ] at h1
        dsimp [exitScrutVar] at hy
        rw [h1] at hy; cases hy
      simp [hne]

theorem wp_substMany_buildLoopExpr_inv {P : IProp GF} (Inv : List HLLC.Val → IProp GF)
    {accVars : List LLBC.Var} {exitVarsList : List (List LLBC.Var)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr} {ρ : HLLCEnv} {Φ : HLLC.Iris.Post GF}
    (hacc_vars : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (he_body_tmp : ∀ idx, e_body.hasVar (tmpVar idx) = Bool.false)
    (hlen_exit : exitVarsList.length = K_exit.length)
    (hexit_vars : ∀ j (hj : j < exitVarsList.length),
      ∀ x ∈ exitVarsList[j]'hj, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hK_tmp : ∀ j (hj : j < K_exit.length),
      ∀ idx, 1 ≤ idx → (K_exit[j]'hj).hasVar (tmpVar idx) = Bool.false)
    (hinit : P ⊢ HLLC.Iris.wpWith MSpecs E prog ((accTupleExpr accVars).substMany ρ)
      (HLLC.Iris.bindVal Φ fun v₀ =>
        iprop(∃ vs₀ : List HLLC.Val, ⌜v₀ = mkTupleVal vs₀ ∧ accVars.length = vs₀.length⌝ ∗ Inv vs₀)))
    (hstep : ⊢ □ (∀ vs : List HLLC.Val, ⌜accVars.length = vs.length⌝ -∗ Inv vs -∗
      HLLC.Iris.wpWith MSpecs E prog (e_body.substMany (setList ρ (accVars.zip vs)))
        (HLLC.Iris.bindVal Φ fun v_step =>
          match v_step with
          | .inl v_next =>
            iprop(∃ vs' : List HLLC.Val,
              ⌜v_next = mkTupleVal vs' ∧ accVars.length = vs'.length⌝ ∗ Inv vs')
          | .inr v_out =>
            iprop(∃ (j : Nat) (hj : j < K_exit.length) (vs_exit : List HLLC.Val),
              ⌜v_out = valInj j K_exit.length (mkTupleVal vs_exit) ∧
                (exitVarsList[j]'(by omega)).length = vs_exit.length⌝ ∗
              HLLC.Iris.wpWith MSpecs E prog
                ((K_exit[j]'hj).substMany (setList ρ ((exitVarsList[j]'(by omega)).zip vs_exit))) Φ)
          | _ => iprop(False)))) :
    P ⊢ HLLC.Iris.wpWith MSpecs E prog ((buildLoopExpr accVars exitVarsList e_body K_exit).substMany ρ) Φ := by
  let k_exit := matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0
  let eb_loop := (letTuple accVars (.var (tmpVar 0)) e_body 1).substMany (ρ.erase (tmpVar 0))
  let Ψ_exit : HLLC.Iris.Post GF :=
    HLLC.Iris.bindVal Φ fun v_exit => HLLC.Iris.wpWith MSpecs E prog (k_exit.substMany (ρ.set (tmpVar 99) v_exit)) Φ
  let InvVal : HLLC.Val → IProp GF := fun w =>
    iprop(∃ vs : List HLLC.Val, ⌜w = mkTupleVal vs ∧ accVars.length = vs.length⌝ ∗ Inv vs)
  unfold buildLoopExpr
  rw [wp_substMany_letIn_bind, substMany_loop,
    HLLC.Iris.wpWith_bind_ctx_eq (fun e => HLLC.Expr.loop e (tmpVar 0) eb_loop)]
  refine hinit.trans ((HLLC.Iris.wpWith_mono fun r => ?_).trans .rfl)
  cases r with
  | panic => exact .rfl
  | val v₀ =>
    dsimp only [HLLC.Iris.bindVal]
    iintro ⟨%vs₀, %hv₀, HInv₀⟩
    iapply (HLLC.Iris.wpWith_loop_inv InvVal (tmpVar 0) eb_loop Ψ_exit)
    · iintro !> %v ⟨%vs, %hv, HInv⟩
      rcases hv with ⟨rfl, hlen_vs⟩
      dsimp only [eb_loop]
      rw [subst_substMany_erase, wp_substMany_letTuple_bind,
        substMany_var_of_lookup?_some (hv := mkTupleVal vs) (by simp),
        HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith,
        wp_substMany_letTuple_val hlen_vs hacc_vars (fun j _ => he_body_tmp j)]
      have heq_eb : e_body.substMany (setList (ρ.set (tmpVar 0) (mkTupleVal vs)) (accVars.zip vs)) =
          e_body.substMany (setList ρ (accVars.zip vs)) := by
        refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
        have h0 : y ≠ tmpVar 0 := fun h => by subst h; rw [he_body_tmp 0] at hy; cases hy
        simp [HLLCEnv.lookup?_set, h0]
      rw [heq_eb]
      ihave Hstep := hstep
      ispecialize Hstep $$ %vs %hlen_vs HInv
      iapply HLLC.Iris.wpWith_wand $$ [] Hstep
      iintro %r_step; cases r_step with
      | panic => dsimp only [HLLC.Iris.bindVal, Ψ_exit]; iintro H; iexact H
      | val v_step =>
        dsimp only [HLLC.Iris.bindVal]
        cases v_step with
        | inl v_next =>
          iintro Hn; iapply HLLC.Iris.fupd_intro_wand; iexact Hn
        | inr v_out =>
          iintro ⟨%j, %hj, %vs_exit, %hv_out, Hwp⟩
          rcases hv_out with ⟨rfl, hlen_exit_j⟩
          dsimp only [Ψ_exit, k_exit]
          rw [HLLC.Iris.bindVal_val]
          change _ ⊢ |={E}=> HLLC.Iris.wpWith MSpecs E prog
            ((matchExit (.var (exitScrutVar 0)) (bindExitVars exitVarsList K_exit 0) 0).substMany
              (ρ.set (tmpVar 99) (valInj j K_exit.length (mkTupleVal vs_exit)))) Φ
          rw [wp_substMany_matchExit_bindExitVars_valInj K_exit exitVarsList 0 j hj hlen_exit _
            vs_exit (by simp [exitScrutVar]) hlen_exit_j (hexit_vars j (by omega)) (hK_tmp j hj)]
          have heq_exit : (K_exit[j]'hj).substMany
                (setList (ρ.set (tmpVar 99) (valInj j K_exit.length (mkTupleVal vs_exit)))
                  ((exitVarsList[j]'(by omega)).zip vs_exit)) =
              (K_exit[j]'hj).substMany (setList ρ ((exitVarsList[j]'(by omega)).zip vs_exit)) := by
            refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
            have h99 : y ≠ tmpVar 99 := fun h => by
              subst h; rw [hK_tmp j hj 99 (by omega)] at hy; cases hy
            simp [h99]
          rw [heq_exit]
          iapply HLLC.Iris.fupd_intro_wand
        | lit _ | rawPtr _ _ | pair _ _ | lam _ _ => iintro Hfalse; iexfalso; iexact Hfalse
    · iexists vs₀
      isplitr
      · exact pure_intro hv₀
      · iexact HInv₀

/-- Whether `rv` may introduce symbolic subvalues bound by `bindValSyms` in `applyAssignHLLC`. -/
def rvalBindsSyms : Rval → Bool
  | .op _ | .unop _ _ | .binop _ _ _ => true
  | _ => false

/-- Symbolic-binding environment update performed by `applyAssignHLLC` for rvalue `rv`. -/
def applyAssignHLLCSymEnv (rv : Rval) (v : Val) (hv_rv : HLLC.Val) (ρ : HLLCEnv) : HLLCEnv :=
  if rvalBindsSyms rv then bindValSymsEnv v hv_rv ρ else ρ

/-- Symbolic-binding expression wrapper performed by `applyAssignHLLC` for rvalue `rv`. -/
def applyAssignHLLCSymExpr (rv : Rval) (v : Val) (e_tmp k : HLLC.Expr) : HLLC.Expr :=
  if rvalBindsSyms rv then bindValSyms v e_tmp k else k

private theorem applyAssignHLLC_eq (Ω : State) (p : Place) (rv : Rval) (v v_p : Val)
    (u : Unnamed) (k : HLLC.Expr) (tmpIdx : Nat) :
    applyAssignHLLC Ω p rv v v_p u k tmpIdx =
      let retTmp := tmpAssnVar tmpIdx
      let k_upd := HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var retTmp)) k
      let k_eval := HLLC.Expr.letIn retTmp (translateRval Ω rv) (applyAssignHLLCSymExpr rv v (.var retTmp) k_upd)
      if v_p.isBot then k_eval else .letIn (anonVar u) (translatePlace Ω p) k_eval := by
  cases rv <;> rfl

private theorem wp_substMany_applyAssignHLLC_eval {Ω : State} {p : Place} {rv : Rval} {v : Val}
    {k : HLLC.Expr} {tmpIdx : Nat} {ρ : HLLCEnv} {hv_rv hv_upd : HLLC.Val}
    (hrval : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω rv).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_rv)))
    (hshape : rvalBindsSyms rv = Bool.true → ValLiveAgree v hv_rv hv_rv)
    (hupd : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog
        ((translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))).substMany
          (applyAssignHLLCSymEnv rv v hv_rv (ρ.set (tmpAssnVar tmpIdx) hv_rv))) Ψ =
        iprop(|={E}=> Ψ (.val hv_upd)))
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
      ((HLLC.Expr.letIn (tmpAssnVar tmpIdx) (translateRval Ω rv)
        (applyAssignHLLCSymExpr rv v (.var (tmpAssnVar tmpIdx))
          (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))) k))).substMany ρ)
      Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany
          ((applyAssignHLLCSymEnv rv v hv_rv (ρ.set (tmpAssnVar tmpIdx) hv_rv)).set
            (progVar p.rootVar) hv_upd))
        Φ := by
  rw [wp_substMany_letIn_bind, hrval, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
  cases rv with
  | op _ | unop _ _ | binop _ _ _ =>
    simp only [applyAssignHLLCSymExpr, applyAssignHLLCSymEnv, rvalBindsSyms, ↓reduceIte] at hupd ⊢
    rw [wp_substMany_bindValSyms (v := v) (hv := hv_rv)
      (fun Ψ => by rw [substMany_var_of_lookup?_some (hv := hv_rv) (by simp), HLLC.Iris.wpWith_val])
      (hshape rfl) (fun σ _ => by
        simp [HLLC.Expr.hasVar, beq_false_of_ne (symVar_ne_tmpAssnVar σ tmpIdx).symm])]
    rw [wp_substMany_letIn_bind, hupd, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
  | mutBorrow _ | sharedBorrow _ | reservedBorrow _ | rawPtr _ =>
    simp only [applyAssignHLLCSymExpr, applyAssignHLLCSymEnv, rvalBindsSyms,
      Bool.false_eq_true, ↓reduceIte] at hupd ⊢
    rw [wp_substMany_letIn_bind, hupd, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]

theorem wp_substMany_applyAssignHLLC_isBot {Ω : State} {p : Place} {rv : Rval} {v v_p : Val}
    {u : Unnamed} {k : HLLC.Expr} {tmpIdx : Nat} {ρ : HLLCEnv} {hv_rv hv_upd : HLLC.Val}
    (hbot : v_p.isBot = Bool.true)
    (hrval : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω rv).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_rv)))
    (hshape : rvalBindsSyms rv = Bool.true → ValLiveAgree v hv_rv hv_rv)
    (hupd : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog
        ((translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))).substMany
          (applyAssignHLLCSymEnv rv v hv_rv (ρ.set (tmpAssnVar tmpIdx) hv_rv))) Ψ =
        iprop(|={E}=> Ψ (.val hv_upd)))
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyAssignHLLC Ω p rv v v_p u k tmpIdx).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany
          ((applyAssignHLLCSymEnv rv v hv_rv (ρ.set (tmpAssnVar tmpIdx) hv_rv)).set
            (progVar p.rootVar) hv_upd))
        Φ := by
  rw [applyAssignHLLC_eq]
  simp only [hbot, ↓reduceIte]
  exact wp_substMany_applyAssignHLLC_eval hrval hshape hupd Φ

theorem wp_substMany_applyAssignHLLC_notBot {Ω : State} {p : Place} {rv : Rval} {v v_p : Val}
    {u : Unnamed} {k : HLLC.Expr} {tmpIdx : Nat} {ρ : HLLCEnv} {hv_p hv_rv hv_upd : HLLC.Val}
    (hnotBot : v_p.isBot = Bool.false)
    (hplace : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_p)))
    (hrval : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω rv).substMany (ρ.set (anonVar u) hv_p)) Ψ =
        iprop(|={E}=> Ψ (.val hv_rv)))
    (hshape : rvalBindsSyms rv = Bool.true → ValLiveAgree v hv_rv hv_rv)
    (hupd : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpWith MSpecs E prog
        ((translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))).substMany
          (applyAssignHLLCSymEnv rv v hv_rv ((ρ.set (anonVar u) hv_p).set (tmpAssnVar tmpIdx) hv_rv))) Ψ =
        iprop(|={E}=> Ψ (.val hv_upd)))
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyAssignHLLC Ω p rv v v_p u k tmpIdx).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany
          ((applyAssignHLLCSymEnv rv v hv_rv
            ((ρ.set (anonVar u) hv_p).set (tmpAssnVar tmpIdx) hv_rv)).set
            (progVar p.rootVar) hv_upd))
        Φ := by
  rw [applyAssignHLLC_eq]
  simp only [hnotBot, Bool.false_eq_true, ↓reduceIte]
  rw [wp_substMany_letIn_bind, hplace, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
  exact wp_substMany_applyAssignHLLC_eval hrval hshape hupd Φ

end WpHelpers

end LeanDev.LLBCSharp.IrisWP
