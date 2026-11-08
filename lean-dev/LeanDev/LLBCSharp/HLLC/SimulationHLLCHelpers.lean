import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.HLLC.SimulationHLLCCont
import LeanDev.HLLC.Syntax
import LeanDev.HLLC.Semantics
import LeanDev.HLLC.Typing
import LeanDev.HLLC.Determinism

namespace LeanDev.LLBCSharp

/-- Convert LLBC# literal to LLBC literal. -/
def eraseLit : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Erase a concrete LLBC value to an HLLC value (erasing reference/borrow wrappers). -/
def eraseVal : Val → HLLC.Val
  | .lit l => .lit (eraseLit l)
  | .left v _ => .inl (eraseVal v)
  | .right v _ => .inr (eraseVal v)
  | .pair v₀ v₁ => .pair (eraseVal v₀) (eraseVal v₁)
  | .borrowMut _ v => eraseVal v
  | .loanShr _ v => eraseVal v
  | _ => .lit .unit

/-- Value expressions are invariant under substitution. -/
@[simp]
theorem Expr.substMany_val (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.val v).substMany bs = HLLC.Expr.val v := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Panic expressions are invariant under substitution. -/
@[simp]
theorem Expr.substMany_panic (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.panic).substMany bs = HLLC.Expr.panic := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Substitution on empty list is identity. -/
@[simp]
theorem Expr.substMany_nil (e : HLLC.Expr) : e.substMany [] = e := rfl

@[simp]
theorem Expr.substMany_cons (e : HLLC.Expr) (x : Var) (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
    e.substMany ((x, v) :: bs) = (e.subst x v).substMany bs := rfl

theorem Expr.substMany_append (e : HLLC.Expr) (bs₁ bs₂ : List (Var × HLLC.Val)) :
    e.substMany (bs₁ ++ bs₂) = (e.substMany bs₁).substMany bs₂ := by
  simp [HLLC.Expr.substMany, List.foldl_append]

theorem Expr.substList_eq_map (x : Var) (v : HLLC.Val) (es : List HLLC.Expr) :
    HLLC.Expr.substList x v es = es.map (fun e => e.subst x v) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [HLLC.Expr.substList, ih]

theorem Expr.substMany_var (x : Var) (ρ : HLLCEnv) :
    (HLLC.Expr.var x).substMany ρ =
      match ρ.lookup? x with
      | some hv => .val hv
      | none => .var x := by
  induction ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [Expr.substMany_cons, HLLC.Expr.subst, HLLCEnv.lookup?]
    by_cases hkx : k = x
    · subst hkx
      simp [Expr.substMany_val]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

theorem Expr.substMany_var_of_lookup?_some {x : Var} {ρ : HLLCEnv} {hv : HLLC.Val}
    (h : ρ.lookup? x = some hv) :
    (HLLC.Expr.var x).substMany ρ = .val hv := by
  rw [Expr.substMany_var, h]

theorem Expr.substMany_var_of_lookup?_none {x : Var} {ρ : HLLCEnv}
    (h : ρ.lookup? x = none) :
    (HLLC.Expr.var x).substMany ρ = .var x := by
  rw [Expr.substMany_var, h]

@[simp]
theorem Expr.substMany_unop (op : LeanDev.LLBC.UnOp) (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.unop op e).substMany ρ = .unop op (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd tl ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_binop (op : LeanDev.LLBC.BinOp) (e₀ e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.binop op e₀ e₁).substMany ρ = .binop op (e₀.substMany ρ) (e₁.substMany ρ) := by
  induction ρ generalizing e₀ e₁ with
  | nil => rfl
  | cons hd tl ih => exact ih (e₀.subst hd.1 hd.2) (e₁.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_pair (e₀ e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.pair e₀ e₁).substMany ρ = .pair (e₀.substMany ρ) (e₁.substMany ρ) := by
  induction ρ generalizing e₀ e₁ with
  | nil => rfl
  | cons hd tl ih => exact ih (e₀.subst hd.1 hd.2) (e₁.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_fst (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.fst e).substMany ρ = .fst (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd tl ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_snd (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.snd e).substMany ρ = .snd (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd tl ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_inl (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.inl e).substMany ρ = .inl (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd tl ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_inr (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.inr e).substMany ρ = .inr (e.substMany ρ) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons hd tl ih => exact ih (e.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_ite (ec et ee : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.ite ec et ee).substMany ρ =
      .ite (ec.substMany ρ) (et.substMany ρ) (ee.substMany ρ) := by
  induction ρ generalizing ec et ee with
  | nil => rfl
  | cons hd tl ih => exact ih (ec.subst hd.1 hd.2) (et.subst hd.1 hd.2) (ee.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_app (ef ea : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.app ef ea).substMany ρ = .app (ef.substMany ρ) (ea.substMany ρ) := by
  induction ρ generalizing ef ea with
  | nil => rfl
  | cons hd tl ih => exact ih (ef.subst hd.1 hd.2) (ea.subst hd.1 hd.2)

@[simp]
theorem Expr.substMany_call (fn : LeanDev.LLBC.FunName) (args : List HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.call fn args).substMany ρ = .call fn (args.map (fun e => e.substMany ρ)) := by
  induction ρ generalizing args with
  | nil =>
    change HLLC.Expr.call fn args = HLLC.Expr.call fn (args.map id)
    rw [List.map_id]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [Expr.substMany_cons, HLLC.Expr.subst, Expr.substList_eq_map]
    rw [ih (args.map (fun e => e.subst k v)), List.map_map]
    rfl

@[simp]
theorem Expr.substMany_letIn (x : Var) (e₁ e₂ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.letIn x e₁ e₂).substMany ρ =
      .letIn x (e₁.substMany ρ) (e₂.substMany (ρ.erase x)) := by
  induction ρ generalizing e₁ e₂ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [Expr.substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

@[simp]
theorem Expr.substMany_lam (x : Var) (body : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.lam x body).substMany ρ = .lam x (body.substMany (ρ.erase x)) := by
  induction ρ generalizing body with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [Expr.substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

@[simp]
theorem Expr.substMany_loop (e_init : HLLC.Expr) (x : Var) (e_body : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.loop e_init x e_body).substMany ρ =
      .loop (e_init.substMany ρ) x (e_body.substMany (ρ.erase x)) := by
  induction ρ generalizing e_init e_body with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [Expr.substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm hkx)
      simp [hkx, hxk, ih]

@[simp]
theorem Expr.substMany_matchSum (e : HLLC.Expr) (x₀ : Var) (e₀ : HLLC.Expr)
    (x₁ : Var) (e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).substMany ρ =
      .matchSum (e.substMany ρ)
        x₀ (e₀.substMany (ρ.erase x₀))
        x₁ (e₁.substMany (ρ.erase x₁)) := by
  induction ρ generalizing e e₀ e₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [Expr.substMany_cons, HLLC.Expr.subst, HLLCEnv.erase]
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
theorem Expr.subst_comm {x y : Var} (hne : x ≠ y) (v₁ v₂ : HLLC.Val) :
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
  | .unop op e => by simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e]
  | .binop op e₀ e₁ => by
    simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e₀, Expr.subst_comm hne v₁ v₂ e₁]
  | .pair e₀ e₁ => by
    simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e₀, Expr.subst_comm hne v₁ v₂ e₁]
  | .fst e => by simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e]
  | .snd e => by simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e]
  | .inl e => by simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e]
  | .inr e => by simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e]
  | .ite ec et ee => by
    simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ ec,
      Expr.subst_comm hne v₁ v₂ et, Expr.subst_comm hne v₁ v₂ ee]
  | .app ef ea => by
    simp [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ ef, Expr.subst_comm hne v₁ v₂ ea]
  | .call fn args => by simp [HLLC.Expr.subst, Expr.substList_comm hne v₁ v₂ args]
  | .letIn z e₁ e₂ => by
    simp only [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e₁]
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = Bool.false := beq_false_of_ne hne
      simp [hzy]
    · have hzx' : (z == x) = Bool.false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy; simp [hzx']
      · have hzy' : (z == y) = Bool.false := beq_false_of_ne hzy
        simp [hzx', hzy', Expr.subst_comm hne v₁ v₂ e₂]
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
        simp [hzx', hzy', Expr.subst_comm hne v₁ v₂ body]
  | .loop ei z eb => by
    simp only [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ ei]
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = Bool.false := beq_false_of_ne hne
      simp [hzy]
    · have hzx' : (z == x) = Bool.false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy; simp [hzx']
      · have hzy' : (z == y) = Bool.false := beq_false_of_ne hzy
        simp [hzx', hzy', Expr.subst_comm hne v₁ v₂ eb]
  | .matchSum e x₀ e₀ x₁ e₁ => by
    simp only [HLLC.Expr.subst, Expr.subst_comm hne v₁ v₂ e]
    congr 1
    · by_cases h₀x : x₀ = x
      · subst h₀x
        have h₀y : (x₀ == y) = Bool.false := beq_false_of_ne hne
        simp [h₀y]
      · have h₀x' : (x₀ == x) = Bool.false := beq_false_of_ne h₀x
        by_cases h₀y : x₀ = y
        · subst h₀y; simp [h₀x']
        · have h₀y' : (x₀ == y) = Bool.false := beq_false_of_ne h₀y
          simp [h₀x', h₀y', Expr.subst_comm hne v₁ v₂ e₀]
    · by_cases h₁x : x₁ = x
      · subst h₁x
        have h₁y : (x₁ == y) = Bool.false := beq_false_of_ne hne
        simp [h₁y]
      · have h₁x' : (x₁ == x) = Bool.false := beq_false_of_ne h₁x
        by_cases h₁y : x₁ = y
        · subst h₁y; simp [h₁x']
        · have h₁y' : (x₁ == y) = Bool.false := beq_false_of_ne h₁y
          simp [h₁x', h₁y', Expr.subst_comm hne v₁ v₂ e₁]
  | .panic => rfl

theorem Expr.substList_comm {x y : Var} (hne : x ≠ y) (v₁ v₂ : HLLC.Val) :
    ∀ (es : List HLLC.Expr),
      HLLC.Expr.substList y v₂ (HLLC.Expr.substList x v₁ es) =
      HLLC.Expr.substList x v₁ (HLLC.Expr.substList y v₂ es)
  | [] => rfl
  | e :: es => by
    simp [HLLC.Expr.substList, Expr.subst_comm hne v₁ v₂ e, Expr.substList_comm hne v₁ v₂ es]
end

private theorem mem_erase_ne {ρ : HLLCEnv} {x k : Var} {v : HLLC.Val}
    (h : (k, v) ∈ ρ.erase x) : k ≠ x := by
  induction ρ with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [HLLCEnv.erase] at h
    split at h
    · exact ih h
    · rename_i hne
      rcases List.mem_cons.mp h with heq | htl
      · cases heq; exact hne
      · exact ih htl

theorem Expr.subst_substMany_of_not_mem {bs : HLLCEnv} {x : Var} (hv : HLLC.Val)
    (hnot : ∀ k v, (k, v) ∈ bs → k ≠ x) (e : HLLC.Expr) :
    (e.substMany bs).subst x hv = (e.subst x hv).substMany bs := by
  induction bs generalizing e with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hkx : k ≠ x := hnot k v (.head _)
    simp only [Expr.substMany_cons]
    rw [ih (fun k' v' hm => hnot k' v' (.tail _ hm)) (e.subst k v),
      Expr.subst_comm hkx v hv e]

theorem Expr.subst_substMany_erase (k : HLLC.Expr) (ρ : HLLCEnv) (x : Var) (hv : HLLC.Val) :
    (k.substMany (ρ.erase x)).subst x hv = k.substMany (ρ.set x hv) := by
  rw [HLLCEnv.set, Expr.substMany_cons]
  exact Expr.subst_substMany_of_not_mem hv (fun _ _ hm => mem_erase_ne hm) k

theorem Expr.substMany_congr_lookup {ρ₀ ρ₁ : HLLCEnv} :
    ∀ {e : HLLC.Expr}, (∀ x, e.hasVar x = Bool.true → ρ₀.lookup? x = ρ₁.lookup? x) →
      e.substMany ρ₀ = e.substMany ρ₁
  | .val _, _ => by simp
  | .var x, h => by
    rw [Expr.substMany_var, Expr.substMany_var, h x (by simp [HLLC.Expr.hasVar])]
  | .unop op e, h => by
    simp [Expr.substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .binop op e₀ e₁, h => by
    simp [Expr.substMany_congr_lookup (e := e₀) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      Expr.substMany_congr_lookup (e := e₁) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .pair e₀ e₁, h => by
    simp [Expr.substMany_congr_lookup (e := e₀) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      Expr.substMany_congr_lookup (e := e₁) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .fst e, h => by
    simp [Expr.substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .snd e, h => by
    simp [Expr.substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .inl e, h => by
    simp [Expr.substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .inr e, h => by
    simp [Expr.substMany_congr_lookup (fun x hx => h x (by simpa [HLLC.Expr.hasVar] using hx))]
  | .ite ec et ee, h => by
    simp [Expr.substMany_congr_lookup (e := ec) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      Expr.substMany_congr_lookup (e := et) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      Expr.substMany_congr_lookup (e := ee) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .app ef ea, h => by
    simp [Expr.substMany_congr_lookup (e := ef) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx])),
      Expr.substMany_congr_lookup (e := ea) (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))]
  | .call fn args, h => by
    simp only [Expr.substMany_call]
    congr 1
    exact substMany_list_congr args h
  | .letIn y e₁ e₂, h => by
    simp only [Expr.substMany_letIn]
    congr 1
    · exact Expr.substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))
    · refine Expr.substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split
      · rfl
      · rename_i hne
        exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .lam y body, h => by
    simp only [Expr.substMany_lam]
    congr 1
    refine Expr.substMany_congr_lookup (fun x hx => ?_)
    rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
    split
    · rfl
    · rename_i hne
      exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .loop ei y eb, h => by
    simp only [Expr.substMany_loop]
    congr 1
    · exact Expr.substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))
    · refine Expr.substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split
      · rfl
      · rename_i hne
        exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .matchSum e x₀ e₀ x₁ e₁, h => by
    simp only [Expr.substMany_matchSum]
    congr 1
    · exact Expr.substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVar, hx]))
    · refine Expr.substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split; · rfl
      rename_i hne; exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
    · refine Expr.substMany_congr_lookup (fun x hx => ?_)
      rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split; · rfl
      rename_i hne; exact h x (by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, Ne.symm hne])
  | .panic, _ => by simp
where
  substMany_list_congr :
      ∀ (es : List HLLC.Expr),
        (∀ x, HLLC.Expr.hasVarList x es = Bool.true → ρ₀.lookup? x = ρ₁.lookup? x) →
        es.map (fun e => e.substMany ρ₀) = es.map (fun e => e.substMany ρ₁)
    | [], _ => rfl
    | e :: es, h => by
      simp only [List.map_cons]
      rw [Expr.substMany_congr_lookup (fun x hx => h x (by simp [HLLC.Expr.hasVarList, hx])),
        substMany_list_congr es (fun x hx => h x (by simp [HLLC.Expr.hasVarList, hx]))]

theorem Expr.substMany_erase_of_lookup?_none {ρ : HLLCEnv} {x : Var}
    (h : ρ.lookup? x = none) (e : HLLC.Expr) :
    e.substMany (ρ.erase x) = e.substMany ρ := by
  refine Expr.substMany_congr_lookup (fun y _ => ?_)
  rw [HLLCEnv.lookup?_erase]
  split
  · rename_i heq; subst heq; exact h.symm
  · rfl

theorem Expr.substMany_erase_tmpVar {ρ : HLLCEnv} (hno : ρ.NoTmpVars) (idx : Nat) (e : HLLC.Expr) :
    e.substMany (ρ.erase (tmpVar idx)) = e.substMany ρ :=
  Expr.substMany_erase_of_lookup?_none (hno idx) e

theorem Expr.substMany_set_of_hasVar_false {e : HLLC.Expr} {x : Var} (hx : e.hasVar x = Bool.false)
    (ρ : HLLCEnv) (hv : HLLC.Val) :
    e.substMany (ρ.set x hv) = e.substMany ρ := by
  refine Expr.substMany_congr_lookup (fun y hy => ?_)
  have hne : y ≠ x := fun h => by subst h; rw [hx] at hy; cases hy
  simp [hne]

theorem Expr.substMany_erase_of_hasVar_false {e : HLLC.Expr} {x : Var} (hx : e.hasVar x = Bool.false)
    (ρ : HLLCEnv) :
    e.substMany (ρ.erase x) = e.substMany ρ := by
  refine Expr.substMany_congr_lookup (fun y hy => ?_)
  have hne : y ≠ x := fun h => by subst h; rw [hx] at hy; cases hy
  simp [hne]

theorem Expr.subst_of_hasVar_false {e : HLLC.Expr} {x : Var} (hx : e.hasVar x = Bool.false)
    (hv : HLLC.Val) : e.subst x hv = e := by
  simpa [HLLCEnv.set, HLLCEnv.erase] using Expr.substMany_set_of_hasVar_false hx [] hv

@[simp]
theorem substMany_mkTupleExpr (es : List HLLC.Expr) (ρ : HLLCEnv) :
    (mkTupleExpr es).substMany ρ = mkTupleExpr (es.map (fun e => e.substMany ρ)) := by
  induction es with
  | nil => simp [mkTupleExpr]
  | cons e es ih =>
    cases es with
    | nil => simp [mkTupleExpr]
    | cons e₁ rest => simp [mkTupleExpr, ih]

/-- Whether an HLLC type contains no `.fn` arrows. -/
def hllcTyHasNoFn : HLLC.Ty → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => hllcTyHasNoFn τ₀ && hllcTyHasNoFn τ₁
  | .fn _ _ => false

@[simp]
theorem eraseTySharp_hasNoFn (τ : Ty) : hllcTyHasNoFn (eraseTySharp τ) = Bool.true := by
  induction τ <;> simp [eraseTySharp, hllcTyHasNoFn, *]

theorem mkTupleTy_hasNoFn {τs : List HLLC.Ty}
    (h : ∀ τ ∈ τs, hllcTyHasNoFn τ = Bool.true) :
    hllcTyHasNoFn (mkTupleTy τs) = Bool.true := by
  induction τs with
  | nil => rfl
  | cons τ rest ih =>
    cases rest with
    | nil => exact h τ (.head _)
    | cons τ₁ tl =>
      simp [mkTupleTy, hllcTyHasNoFn, h τ (.head _), ih (fun t ht => h t (.tail _ ht))]

theorem valHasType_hasNoLam_of_hasNoFn {prog : HLLC.Prog} :
    ∀ {hv : HLLC.Val} {τ : HLLC.Ty},
      HLLC.ValHasType prog hv τ → hllcTyHasNoFn τ = Bool.true → hllcValHasNoLam hv = Bool.true
  | .lit _, _, _, _ => rfl
  | .pair v₀ v₁, .pair _ _, .pair h₀ h₁, hnf => by
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    simp [hllcValHasNoLam, valHasType_hasNoLam_of_hasNoFn (hv := v₀) h₀ hnf.1,
      valHasType_hasNoLam_of_hasNoFn (hv := v₁) h₁ hnf.2]
  | .inl v, .sum _ _, .inl h, hnf => by
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    exact valHasType_hasNoLam_of_hasNoFn (hv := v) h hnf.1
  | .inr v, .sum _ _, .inr h, hnf => by
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    exact valHasType_hasNoLam_of_hasNoFn (hv := v) h hnf.2
  | .lam _ _, .fn _ _, .lam _, hnf => by simp [hllcTyHasNoFn] at hnf

theorem valHasType_prog_of_hasNoLam {prog₁ prog₂ : HLLC.Prog} :
    ∀ {hv : HLLC.Val} {τ : HLLC.Ty},
      hllcValHasNoLam hv = Bool.true → HLLC.ValHasType prog₁ hv τ → HLLC.ValHasType prog₂ hv τ
  | .lit (.bool b), _, _, .litBool _ => .litBool b
  | .lit (.int n), _, _, .litInt _ => .litInt n
  | .lit .unit, _, _, .litUnit => .litUnit
  | .pair v₀ v₁, _, hnl, .pair h₀ h₁ => by
    simp only [hllcValHasNoLam, Bool.and_eq_true] at hnl
    exact .pair (valHasType_prog_of_hasNoLam (hv := v₀) hnl.1 h₀)
      (valHasType_prog_of_hasNoLam (hv := v₁) hnl.2 h₁)
  | .inl v, _, hnl, .inl h => .inl (valHasType_prog_of_hasNoLam (hv := v) hnl h)
  | .inr v, _, hnl, .inr h => .inr (valHasType_prog_of_hasNoLam (hv := v) hnl h)
  | .lam _ _, _, hnl, _ => by simp [hllcValHasNoLam] at hnl

theorem valHasType_prog_iff_empty_of_hasNoLam {prog : HLLC.Prog} {hv : HLLC.Val} {τ : HLLC.Ty}
    (hnolam : hllcValHasNoLam hv = Bool.true) :
    HLLC.ValHasType prog hv τ ↔ HLLC.ValHasType [] hv τ :=
  ⟨valHasType_prog_of_hasNoLam hnolam, valHasType_prog_of_hasNoLam hnolam⟩

end LeanDev.LLBCSharp
