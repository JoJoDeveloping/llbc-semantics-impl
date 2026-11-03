import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation
import LeanDev.LLBCSharp.SimulationHLLCCont
import LeanDev.HLLC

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
theorem Expr.substMany_val (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.val v).substMany bs = HLLC.Expr.val v := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, w⟩
    dsimp [HLLC.Expr.substMany, List.foldl] at *
    exact ih

/-- Panic expressions are invariant under substitution. -/
theorem Expr.substMany_panic (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.panic).substMany bs = HLLC.Expr.panic := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    dsimp [HLLC.Expr.substMany, List.foldl] at *
    exact ih

/-- Substitution on empty list is identity. -/
theorem Expr.substMany_nil (e : HLLC.Expr) : e.substMany [] = e := rfl

/-- Concrete skip statement never panics. -/
theorem not_panic_skip {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State}
    (h : StepEvalStmt .llbcPlus prog n Ω_l .skip (.done .panic Ω₁_l)) : False := by
  generalize hs : Stmt.skip = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg _ _ ih => exact ih hs hres
  | _ => cases hs <;> cases hres

/-- Concrete ret statement never panics. -/
theorem not_panic_ret {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State}
    (h : StepEvalStmt .llbcPlus prog n Ω_l .ret (.done .panic Ω₁_l)) : False := by
  generalize hs : Stmt.ret = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg _ _ ih => exact ih hs hres
  | _ => cases hs <;> cases hres

/-- Concrete break statement never panics. -/
theorem not_panic_brk {prog : Prog} {n i : Nat} {Ω_l Ω₁_l : State}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.brk i) (.done .panic Ω₁_l)) : False := by
  generalize hs : Stmt.brk i = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg _ _ ih => exact ih hs hres
  | _ => cases hs <;> cases hres

/-- Concrete continue statement never panics. -/
theorem not_panic_cont {prog : Prog} {n i : Nat} {Ω_l Ω₁_l : State}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.cont i) (.done .panic Ω₁_l)) : False := by
  generalize hs : Stmt.cont i = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg _ _ ih => exact ih hs hres
  | _ => cases hs <;> cases hres

/-- Concrete assign statement never panics. -/
theorem not_panic_assign {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State} {p : Place} {rv : Rval}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.assign p rv) (.done .panic Ω₁_l)) : False := by
  generalize hs : Stmt.assign p rv = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg _ _ ih => exact ih hs hres
  | _ => cases hs <;> cases hres

/-- Concrete output statement never panics. -/
theorem not_panic_output {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State} {p : Place}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.output p) (.done .panic Ω₁_l)) : False := by
  generalize hs : Stmt.output p = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg _ _ ih => exact ih hs hres
  | _ => cases hs <;> cases hres

/-- Substitution unfolding on head binding. -/
theorem Expr.substMany_cons (e : HLLC.Expr) (x : Var) (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
    e.substMany ((x, v) :: bs) = (e.subst x v).substMany bs := rfl

/-- Looking up the head variable returns the head value. -/
theorem Expr.substMany_var_same (x : Var) (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.var x).substMany ((x, v) :: bs) = HLLC.Expr.val v := by
  rw [Expr.substMany_cons]
  dsimp [HLLC.Expr.subst]
  simp only [beq_self_eq_true, ite_true]
  exact Expr.substMany_val v bs

/-- Looking up a different variable skips the head binding. -/
theorem Expr.substMany_var_ne (x y : Var) (v : HLLC.Val) (bs : List (Var × HLLC.Val)) (hne : y ≠ x) :
    (HLLC.Expr.var y).substMany ((x, v) :: bs) = (HLLC.Expr.var y).substMany bs := by
  rw [Expr.substMany_cons]
  dsimp [HLLC.Expr.subst]
  have hneq : (y == x) = false := by
    apply beq_false_of_ne
    exact hne
  rw [hneq]
  rfl

/-- Substitution distributes over function application. -/
theorem Expr.substMany_app (ef ea : HLLC.Expr) (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.app ef ea).substMany bs = HLLC.Expr.app (ef.substMany bs) (ea.substMany bs) := by
  induction bs generalizing ef ea with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    rw [Expr.substMany_cons, Expr.substMany_cons, Expr.substMany_cons]
    dsimp [HLLC.Expr.subst]
    exact ih (ef.subst x v) (ea.subst x v)

/-- Substitution distributes over conditional expressions. -/
theorem Expr.substMany_ite (ec et ee : HLLC.Expr) (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.ite ec et ee).substMany bs =
      HLLC.Expr.ite (ec.substMany bs) (et.substMany bs) (ee.substMany bs) := by
  induction bs generalizing ec et ee with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    rw [Expr.substMany_cons, Expr.substMany_cons, Expr.substMany_cons, Expr.substMany_cons]
    dsimp [HLLC.Expr.subst]
    exact ih (ec.subst x v) (et.subst x v) (ee.subst x v)

/-- Substitution distributes over matchSum when bound variables are not in the environment. -/
theorem Expr.substMany_matchSum (e : HLLC.Expr) (x₀ : Var) (e₀ : HLLC.Expr) (x₁ : Var) (e₁ : HLLC.Expr)
    (bs : List (Var × HLLC.Val)) (h₀ : ∀ b ∈ bs, b.1 ≠ x₀) (h₁ : ∀ b ∈ bs, b.1 ≠ x₁) :
    (HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).substMany bs =
      HLLC.Expr.matchSum (e.substMany bs) x₀ (e₀.substMany bs) x₁ (e₁.substMany bs) := by
  induction bs generalizing e e₀ e₁ with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    have hx₀ : x ≠ x₀ := h₀ (x, v) (List.mem_cons_self)
    have hx₁ : x ≠ x₁ := h₁ (x, v) (List.mem_cons_self)
    have hbs₀ : ∀ b ∈ bs, b.1 ≠ x₀ := fun b hb => h₀ b (List.mem_cons_of_mem _ hb)
    have hbs₁ : ∀ b ∈ bs, b.1 ≠ x₁ := fun b hb => h₁ b (List.mem_cons_of_mem _ hb)
    rw [Expr.substMany_cons, Expr.substMany_cons, Expr.substMany_cons, Expr.substMany_cons]
    dsimp [HLLC.Expr.subst]
    have hx₀_eq : (x₀ == x) = false := beq_false_of_ne (Ne.symm hx₀)
    have hx₁_eq : (x₁ == x) = false := beq_false_of_ne (Ne.symm hx₁)
    rw [hx₀_eq, hx₁_eq]
    exact ih (e.subst x v) (e₀.subst x v) (e₁.subst x v) hbs₀ hbs₁

/-- Substitution distributes over letIn when the bound variable is not in the environment. -/
theorem Expr.substMany_letIn (x : Var) (e₁ e₂ : HLLC.Expr) (bs : List (Var × HLLC.Val))
    (hx : ∀ b ∈ bs, b.1 ≠ x) :
    (HLLC.Expr.letIn x e₁ e₂).substMany bs =
      HLLC.Expr.letIn x (e₁.substMany bs) (e₂.substMany bs) := by
  induction bs generalizing e₁ e₂ with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨y, v⟩
    have hy : y ≠ x := hx (y, v) (List.mem_cons_self)
    have hbs : ∀ b ∈ bs, b.1 ≠ x := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    rw [Expr.substMany_cons, Expr.substMany_cons, Expr.substMany_cons]
    dsimp [HLLC.Expr.subst]
    have hy_eq : (x == y) = false := beq_false_of_ne (Ne.symm hy)
    rw [hy_eq]
    exact ih (e₁.subst y v) (e₂.subst y v) hbs

/-! ## Evaluation Lemmas for Basic Constructs -/

/-- Conditional evaluation when condition evaluates to true. -/
theorem stepEval_ite_true {prog : HLLC.Prog} {n : Nat}
    {ec et ee : HLLC.Expr} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hc : HLLC.StepEval prog (n + 1) (ec.substMany ρ) (.val (.lit (.bool true))))
    (ht : HLLC.StepEval prog (n + 1) (et.substMany ρ) res) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.ite ec et ee).substMany ρ) res := by
  rw [Expr.substMany_ite]
  exact HLLC.StepEval.iteTrue hc ht

/-- Conditional evaluation when condition evaluates to false. -/
theorem stepEval_ite_false {prog : HLLC.Prog} {n : Nat}
    {ec et ee : HLLC.Expr} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hc : HLLC.StepEval prog (n + 1) (ec.substMany ρ) (.val (.lit (.bool false))))
    (he : HLLC.StepEval prog (n + 1) (ee.substMany ρ) res) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.ite ec et ee).substMany ρ) res := by
  rw [Expr.substMany_ite]
  exact HLLC.StepEval.iteFalse hc he

/-- Conditional evaluation matching an operand condition evaluating to true. -/
theorem stepEval_ite_operand_true {prog : HLLC.Prog} {n : Nat}
    {op : Operand} {e₀ e₁ : HLLC.Expr} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hop : HLLC.StepEval prog (n + 1) ((translateOperand op).substMany ρ) (.val (.lit (.bool true))))
    (ht : HLLC.StepEval prog (n + 1) (e₀.substMany ρ) res) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.ite (translateOperand op) e₀ e₁).substMany ρ) res :=
  stepEval_ite_true hop ht

/-- Conditional evaluation matching an operand condition evaluating to false. -/
theorem stepEval_ite_operand_false {prog : HLLC.Prog} {n : Nat}
    {op : Operand} {e₀ e₁ : HLLC.Expr} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hop : HLLC.StepEval prog (n + 1) ((translateOperand op).substMany ρ) (.val (.lit (.bool false))))
    (he : HLLC.StepEval prog (n + 1) (e₁.substMany ρ) res) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.ite (translateOperand op) e₀ e₁).substMany ρ) res :=
  stepEval_ite_false hop he

/-- Evaluating a literal boolean operand under substitution. -/
theorem stepEval_translateOperand_lit_bool {prog : HLLC.Prog} (n : Nat) (b : Bool) (ρ : List (Var × HLLC.Val)) :
    HLLC.StepEval prog (n + 1) ((translateOperand (.lit (.bool b))).substMany ρ) (.val (.lit (.bool b))) := by
  dsimp [translateOperand]
  rw [Expr.substMany_val]
  exact HLLC.StepEval.val n (.lit (.bool b))

/-- Sum match evaluation when scrutinee evaluates to `inl v`. -/
theorem stepEval_matchSum_inl {prog : HLLC.Prog} {n : Nat}
    {ep : HLLC.Expr} {x₀ : Var} {e₀ : HLLC.Expr} {x₁ : Var} {e₁ : HLLC.Expr}
    {v : HLLC.Val} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hp : HLLC.StepEval prog (n + 1) (ep.substMany ρ) (.val (.inl v)))
    (hbranch : HLLC.StepEval prog (n + 1) ((e₀.substMany ρ).subst x₀ v) res)
    (h₀ : ∀ b ∈ ρ, b.1 ≠ x₀) (h₁ : ∀ b ∈ ρ, b.1 ≠ x₁) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.matchSum ep x₀ e₀ x₁ e₁).substMany ρ) res := by
  rw [Expr.substMany_matchSum ep x₀ e₀ x₁ e₁ ρ h₀ h₁]
  exact HLLC.StepEval.matchInl hp hbranch

/-- Sum match evaluation when scrutinee evaluates to `inr v`. -/
theorem stepEval_matchSum_inr {prog : HLLC.Prog} {n : Nat}
    {ep : HLLC.Expr} {x₀ : Var} {e₀ : HLLC.Expr} {x₁ : Var} {e₁ : HLLC.Expr}
    {v : HLLC.Val} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hp : HLLC.StepEval prog (n + 1) (ep.substMany ρ) (.val (.inr v)))
    (hbranch : HLLC.StepEval prog (n + 1) ((e₁.substMany ρ).subst x₁ v) res)
    (h₀ : ∀ b ∈ ρ, b.1 ≠ x₀) (h₁ : ∀ b ∈ ρ, b.1 ≠ x₁) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.matchSum ep x₀ e₀ x₁ e₁).substMany ρ) res := by
  rw [Expr.substMany_matchSum ep x₀ e₀ x₁ e₁ ρ h₀ h₁]
  exact HLLC.StepEval.matchInr hp hbranch

/-- Sum match evaluation for translated place scrutinee on `inl` branch. -/
theorem stepEval_matchSum_place_inl {prog : HLLC.Prog} {n : Nat}
    {p : Place} {x₀ : Var} {e₀ : HLLC.Expr} {x₁ : Var} {e₁ : HLLC.Expr}
    {v : HLLC.Val} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hp : HLLC.StepEval prog (n + 1) ((translatePlace p).substMany ρ) (.val (.inl v)))
    (hbranch : HLLC.StepEval prog (n + 1) ((e₀.substMany ρ).subst x₀ v) res)
    (h₀ : ∀ b ∈ ρ, b.1 ≠ x₀) (h₁ : ∀ b ∈ ρ, b.1 ≠ x₁) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.matchSum (translatePlace p) x₀ e₀ x₁ e₁).substMany ρ) res :=
  stepEval_matchSum_inl hp hbranch h₀ h₁

/-- Sum match evaluation for translated place scrutinee on `inr` branch. -/
theorem stepEval_matchSum_place_inr {prog : HLLC.Prog} {n : Nat}
    {p : Place} {x₀ : Var} {e₀ : HLLC.Expr} {x₁ : Var} {e₁ : HLLC.Expr}
    {v : HLLC.Val} {res : HLLC.Result} {ρ : List (Var × HLLC.Val)}
    (hp : HLLC.StepEval prog (n + 1) ((translatePlace p).substMany ρ) (.val (.inr v)))
    (hbranch : HLLC.StepEval prog (n + 1) ((e₁.substMany ρ).subst x₁ v) res)
    (h₀ : ∀ b ∈ ρ, b.1 ≠ x₀) (h₁ : ∀ b ∈ ρ, b.1 ≠ x₁) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.matchSum (translatePlace p) x₀ e₀ x₁ e₁).substMany ρ) res :=
  stepEval_matchSum_inr hp hbranch h₀ h₁

/-- Let-binding evaluation when rhs evaluates to a value. -/
theorem stepEval_letIn {prog : HLLC.Prog} {n : Nat}
    {x : Var} {rhs e' : HLLC.Expr} {w : HLLC.Val} {res : HLLC.Result}
    {ρ : List (Var × HLLC.Val)}
    (hrhs : HLLC.StepEval prog (n + 1) (rhs.substMany ρ) (.val w))
    (hbody : HLLC.StepEval prog (n + 1) ((e'.substMany ρ).subst x w) res)
    (hx : ∀ b ∈ ρ, b.1 ≠ x) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.letIn x rhs e').substMany ρ) res := by
  rw [Expr.substMany_letIn x rhs e' ρ hx]
  exact HLLC.StepEval.letVal hrhs hbody

/-- Let-binding evaluation connecting to substitution with extended environment `(x, w) :: ρ`. -/
theorem stepEval_letIn_cons {prog : HLLC.Prog} {n : Nat}
    {x : Var} {rhs e' : HLLC.Expr} {w : HLLC.Val} {res : HLLC.Result}
    {ρ : List (Var × HLLC.Val)}
    (hrhs : HLLC.StepEval prog (n + 1) (rhs.substMany ρ) (.val w))
    (hbody : HLLC.StepEval prog (n + 1) (e'.substMany ((x, w) :: ρ)) res)
    (hsubst : (e'.substMany ρ).subst x w = e'.substMany ((x, w) :: ρ))
    (hx : ∀ b ∈ ρ, b.1 ≠ x) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.letIn x rhs e').substMany ρ) res := by
  rw [Expr.substMany_letIn x rhs e' ρ hx]
  have hbody' : HLLC.StepEval prog (n + 1) ((e'.substMany ρ).subst x w) res := by
    rw [hsubst]
    exact hbody
  exact HLLC.StepEval.letVal hrhs hbody'

/-- Let-binding evaluation under empty substitution environment. -/
theorem stepEval_letIn_nil {prog : HLLC.Prog} {n : Nat}
    {x : Var} {rhs e' : HLLC.Expr} {w : HLLC.Val} {res : HLLC.Result}
    (hrhs : HLLC.StepEval prog (n + 1) rhs (.val w))
    (hbody : HLLC.StepEval prog (n + 1) (e'.substMany [(x, w)]) res) :
    HLLC.StepEval prog (n + 1) (HLLC.Expr.letIn x rhs e') res := by
  have hbody' : HLLC.StepEval prog (n + 1) (e'.subst x w) res := hbody
  exact HLLC.StepEval.letVal hrhs hbody'

/-- Stepping sequence continuation `k_unit` for unit branches in `SymEvalContHLLC`. -/
theorem SymEvalContHLLC.step_k_unit_head {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (j : Nat) (hj : j < S₁.length) (hj_k : j < K₁.length) :
    ∃ (j' : Nat) (hj' : j' < (S₁ ++ S_rest).length)
      (hj'_k : j' < (K₁ ++ K_rest).length),
      (S₁ ++ S_rest).get ⟨j', hj'⟩ = S₁.get ⟨j, hj⟩ ∧
      (K₁ ++ K_rest).get ⟨j', hj'_k⟩ = K₁.get ⟨j, hj_k⟩ := by
  obtain ⟨j', hj', hj'_k, _, hS, hK⟩ := SymEvalContHLLC.index_consUnit_head heval₁ hrest j hj
  exact ⟨j', hj', hj'_k, hS, hK⟩

/-! ## Continuation Indexing Lemmas -/

/-- Substitution on left branch continuation from appended continuation list. -/
theorem substMany_get_append_left {K₀ K₁ : List HLLC.Expr} (i : Nat)
    (hi : i < K₀.length) (h : i < (K₀ ++ K₁).length) (ρ : List (Var × HLLC.Val)) :
    ((K₀ ++ K₁).get ⟨i, h⟩).substMany ρ = (K₀.get ⟨i, hi⟩).substMany ρ := by
  rw [list_get_append_left K₀ K₁ i hi h]

/-- Substitution on right branch continuation from appended continuation list. -/
theorem substMany_get_append_right_add {K₀ K₁ : List HLLC.Expr} (j : Nat)
    (hj : j < K₁.length) (h : j + K₀.length < (K₀ ++ K₁).length) (ρ : List (Var × HLLC.Val)) :
    ((K₀ ++ K₁).get ⟨j + K₀.length, h⟩).substMany ρ = (K₁.get ⟨j, hj⟩).substMany ρ := by
  rw [list_get_append_right_add K₀ K₁ j hj h]

/-- Substitution on singleton continuation list. -/
theorem substMany_get_singleton (k : HLLC.Expr) (h : 0 < [k].length) (ρ : List (Var × HLLC.Val)) :
    ([k].get ⟨0, h⟩).substMany ρ = k.substMany ρ := rfl

/-- Substitution on head of cons continuation list. -/
theorem substMany_get_cons_head (k : HLLC.Expr) (ks : List HLLC.Expr)
    (h : 0 < (k :: ks).length) (ρ : List (Var × HLLC.Val)) :
    ((k :: ks).get ⟨0, h⟩).substMany ρ = k.substMany ρ := rfl

/-- Substitution on tail of cons continuation list. -/
theorem substMany_get_cons_succ (k : HLLC.Expr) (ks : List HLLC.Expr) (i : Nat)
    (h : i + 1 < (k :: ks).length) (ρ : List (Var × HLLC.Val)) :
    ((k :: ks).get ⟨i + 1, h⟩).substMany ρ = (ks.get ⟨i, Nat.lt_of_succ_lt_succ h⟩).substMany ρ := rfl

/-- Branch indexing for head continuation under substitution in `SymEvalContHLLC.consUnit`. -/
theorem SymEvalContHLLC.substMany_consUnit_head {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (j : Nat) (hj : j < S₁.length) (hj_k : j < K₁.length) (ρ : List (Var × HLLC.Val)) :
    ∃ (j' : Nat) (hj' : j' < (S₁ ++ S_rest).length)
      (hj'_k : j' < (K₁ ++ K_rest).length),
      (S₁ ++ S_rest).get ⟨j', hj'⟩ = S₁.get ⟨j, hj⟩ ∧
      ((K₁ ++ K_rest).get ⟨j', hj'_k⟩).substMany ρ = (K₁.get ⟨j, hj_k⟩).substMany ρ := by
  obtain ⟨j', hj', hj'_k, hS, hK⟩ := SymEvalContHLLC.step_k_unit_head heval₁ hrest j hj hj_k
  refine ⟨j', hj', hj'_k, hS, ?_⟩
  rw [hK]

/-- Branch indexing for tail continuation under substitution in `SymEvalContHLLC.consUnit`. -/
theorem SymEvalContHLLC.substMany_consUnit_tail {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (j_rest : Nat) (hj_rest : j_rest < S_rest.length) (hj_k_rest : j_rest < K_rest.length)
    (ρ : List (Var × HLLC.Val)) :
    ∃ (j' : Nat) (hj' : j' < (S₁ ++ S_rest).length)
      (hj'_k : j' < (K₁ ++ K_rest).length),
      (S₁ ++ S_rest).get ⟨j', hj'⟩ = S_rest.get ⟨j_rest, hj_rest⟩ ∧
      ((K₁ ++ K_rest).get ⟨j', hj'_k⟩).substMany ρ = (K_rest.get ⟨j_rest, hj_k_rest⟩).substMany ρ := by
  obtain ⟨j', hj', hj'_k, hS, hK⟩ := SymEvalContHLLC.index_consUnit_tail heval₁ hrest j_rest hj_rest hj_k_rest
  refine ⟨j', hj', hj'_k, hS, ?_⟩
  rw [hK]

/-- Branch indexing for head non-unit continuation under substitution in `SymEvalContHLLC.consNonUnit`. -/
theorem SymEvalContHLLC.substMany_consNonUnit_head {prog : Prog} {prog_hllc : HLLC.Prog}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr}
    (hr : r ≠ .unit)
    (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (ρ : List (Var × HLLC.Val)) :
    ∃ (j' : Nat) (hj' : j' < ((r, Ω) :: S_rest).length)
      (hj'_k : j' < (k :: K_rest).length),
      ((r, Ω) :: S_rest).get ⟨j', hj'⟩ = (r, Ω) ∧
      ((k :: K_rest).get ⟨j', hj'_k⟩).substMany ρ = k.substMany ρ := by
  obtain ⟨j', hj', hj'_k, hS, hK⟩ := SymEvalContHLLC.index_consNonUnit_head hr hrest
  refine ⟨j', hj', hj'_k, hS, ?_⟩
  rw [hK]

/-- Branch indexing for tail non-unit continuation under substitution in `SymEvalContHLLC.consNonUnit`. -/
theorem SymEvalContHLLC.substMany_consNonUnit_tail {prog : Prog} {prog_hllc : HLLC.Prog}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr}
    (hr : r ≠ .unit)
    (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (j_rest : Nat) (hj_rest : j_rest < S_rest.length) (hj_k_rest : j_rest < K_rest.length)
    (ρ : List (Var × HLLC.Val)) :
    ∃ (j' : Nat) (hj' : j' < ((r, Ω) :: S_rest).length)
      (hj'_k : j' < (k :: K_rest).length),
      ((r, Ω) :: S_rest).get ⟨j', hj'⟩ = S_rest.get ⟨j_rest, hj_rest⟩ ∧
      ((k :: K_rest).get ⟨j', hj'_k⟩).substMany ρ = (K_rest.get ⟨j_rest, hj_k_rest⟩).substMany ρ := by
  obtain ⟨j', hj', hj'_k, hS, hK⟩ := SymEvalContHLLC.index_consNonUnit_tail hr hrest j_rest hj_rest hj_k_rest
  refine ⟨j', hj', hj'_k, hS, ?_⟩
  rw [hK]

/-- Connecting true conditional evaluation to left branch continuation under substitution. -/
theorem stepEval_ite_operand_true_continuation {prog : HLLC.Prog} {n : Nat}
    {op : Operand} {e₀ e₁ : HLLC.Expr} {K₀ K₁ : List HLLC.Expr}
    {i : Nat} (hi₀ : i < K₀.length) (hi : i < (K₀ ++ K₁).length)
    {res : HLLC.Result} {ρ ρ₁ : List (Var × HLLC.Val)}
    (hop : HLLC.StepEval prog (n + 1) ((translateOperand op).substMany ρ) (.val (.lit (.bool true))))
    (he₀ : HLLC.StepEval prog (n + 1) (e₀.substMany ρ) res) :
    ((K₀ ++ K₁).get ⟨i, hi⟩).substMany ρ₁ = (K₀.get ⟨i, hi₀⟩).substMany ρ₁ ∧
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.ite (translateOperand op) e₀ e₁).substMany ρ) res :=
  ⟨substMany_get_append_left i hi₀ hi ρ₁, stepEval_ite_operand_true hop he₀⟩

/-- Connecting false conditional evaluation to right branch continuation under substitution. -/
theorem stepEval_ite_operand_false_continuation {prog : HLLC.Prog} {n : Nat}
    {op : Operand} {e₀ e₁ : HLLC.Expr} {K₀ K₁ : List HLLC.Expr}
    {j : Nat} (hj₁ : j < K₁.length) (h : j + K₀.length < (K₀ ++ K₁).length)
    {res : HLLC.Result} {ρ ρ₁ : List (Var × HLLC.Val)}
    (hop : HLLC.StepEval prog (n + 1) ((translateOperand op).substMany ρ) (.val (.lit (.bool false))))
    (he₁ : HLLC.StepEval prog (n + 1) (e₁.substMany ρ) res) :
    ((K₀ ++ K₁).get ⟨j + K₀.length, h⟩).substMany ρ₁ = (K₁.get ⟨j, hj₁⟩).substMany ρ₁ ∧
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.ite (translateOperand op) e₀ e₁).substMany ρ) res :=
  ⟨substMany_get_append_right_add j hj₁ h ρ₁, stepEval_ite_operand_false hop he₁⟩

/-- Connecting sum match `inl` branch evaluation to left continuation under substitution. -/
theorem stepEval_matchSum_place_inl_continuation {prog : HLLC.Prog} {n : Nat}
    {p : Place} {x₀ : Var} {e₀ : HLLC.Expr} {x₁ : Var} {e₁ : HLLC.Expr}
    {K₀ K₁ : List HLLC.Expr} {i : Nat} (hi₀ : i < K₀.length) (hi : i < (K₀ ++ K₁).length)
    {v : HLLC.Val} {res : HLLC.Result} {ρ ρ₁ : List (Var × HLLC.Val)}
    (hp : HLLC.StepEval prog (n + 1) ((translatePlace p).substMany ρ) (.val (.inl v)))
    (hbranch : HLLC.StepEval prog (n + 1) ((e₀.substMany ρ).subst x₀ v) res)
    (h₀ : ∀ b ∈ ρ, b.1 ≠ x₀) (h₁ : ∀ b ∈ ρ, b.1 ≠ x₁) :
    ((K₀ ++ K₁).get ⟨i, hi⟩).substMany ρ₁ = (K₀.get ⟨i, hi₀⟩).substMany ρ₁ ∧
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.matchSum (translatePlace p) x₀ e₀ x₁ e₁).substMany ρ) res :=
  ⟨substMany_get_append_left i hi₀ hi ρ₁, stepEval_matchSum_place_inl hp hbranch h₀ h₁⟩

/-- Connecting sum match `inr` branch evaluation to right continuation under substitution. -/
theorem stepEval_matchSum_place_inr_continuation {prog : HLLC.Prog} {n : Nat}
    {p : Place} {x₀ : Var} {e₀ : HLLC.Expr} {x₁ : Var} {e₁ : HLLC.Expr}
    {K₀ K₁ : List HLLC.Expr} {j : Nat} (hj₁ : j < K₁.length) (h : j + K₀.length < (K₀ ++ K₁).length)
    {v : HLLC.Val} {res : HLLC.Result} {ρ ρ₁ : List (Var × HLLC.Val)}
    (hp : HLLC.StepEval prog (n + 1) ((translatePlace p).substMany ρ) (.val (.inr v)))
    (hbranch : HLLC.StepEval prog (n + 1) ((e₁.substMany ρ).subst x₁ v) res)
    (h₀ : ∀ b ∈ ρ, b.1 ≠ x₀) (h₁ : ∀ b ∈ ρ, b.1 ≠ x₁) :
    ((K₀ ++ K₁).get ⟨j + K₀.length, h⟩).substMany ρ₁ = (K₁.get ⟨j, hj₁⟩).substMany ρ₁ ∧
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.matchSum (translatePlace p) x₀ e₀ x₁ e₁).substMany ρ) res :=
  ⟨substMany_get_append_right_add j hj₁ h ρ₁, stepEval_matchSum_place_inr hp hbranch h₀ h₁⟩

/-- Inversion for sequential composition when result is panic. -/
theorem stepEval_seq_panic_cases {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State} {s₀ s₁ : Stmt}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.seq s₀ s₁) (.done .panic Ω₁_l)) :
    (StepEvalStmt .llbcPlus prog n Ω_l s₀ (.done .panic Ω₁_l)) ∨
    (∃ Ω'_l, StepEvalStmt .llbcPlus prog n Ω_l s₀ (.done .unit Ω'_l) ∧
      StepEvalStmt .llbcPlus prog n Ω'_l s₁ (.done .panic Ω₁_l)) := by
  generalize hs : Stmt.seq s₀ s₁ = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg hreorg _ ih =>
    subst hs hres
    rcases ih rfl rfl with h₀ | ⟨Ω'_l, h₀, h₁⟩
    · exact Or.inl (.reorg hreorg h₀)
    · exact Or.inr ⟨Ω'_l, .reorg hreorg h₀, h₁⟩
  | seqUnit heval₀ heval₁ =>
    cases hs; cases hres
    exact Or.inr ⟨_, heval₀, heval₁⟩
  | seqPropagate hr heval₀ =>
    cases hs; cases hres
    exact Or.inl heval₀
  | _ => cases hs <;> cases hres

/-- Inversion for conditional when result is panic. -/
theorem stepEval_ite_panic_cases {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State} {op : Operand} {s₀ s₁ : Stmt}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.ite op s₀ s₁) (.done .panic Ω₁_l)) :
    (∃ Ω'_l, StepEvalStmt .llbcPlus prog n Ω'_l s₀ (.done .panic Ω₁_l)) ∨
    (∃ Ω'_l, StepEvalStmt .llbcPlus prog n Ω'_l s₁ (.done .panic Ω₁_l)) := by
  generalize hs : Stmt.ite op s₀ s₁ = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg hreorg _ ih =>
    subst hs hres
    rcases ih rfl rfl with ⟨Ω'_l, h₀⟩ | ⟨Ω'_l, h₁⟩
    · exact Or.inl ⟨Ω'_l, h₀⟩
    · exact Or.inr ⟨Ω'_l, h₁⟩
  | ifTrue _ heval =>
    cases hs; cases hres
    exact Or.inl ⟨_, heval⟩
  | ifFalse _ heval =>
    cases hs; cases hres
    exact Or.inr ⟨_, heval⟩
  | _ => cases hs <;> cases hres

/-- Inversion for sum match when result is panic. -/
theorem stepEval_matchSum_panic_cases {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State} {p : Place} {s₀ s₁ : Stmt}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.matchSum p s₀ s₁) (.done .panic Ω₁_l)) :
    (∃ Ω'_l, StepEvalStmt .llbcPlus prog n Ω'_l s₀ (.done .panic Ω₁_l)) ∨
    (∃ Ω'_l, StepEvalStmt .llbcPlus prog n Ω'_l s₁ (.done .panic Ω₁_l)) := by
  generalize hs : Stmt.matchSum p s₀ s₁ = s at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg hreorg _ ih =>
    subst hs hres
    rcases ih rfl rfl with ⟨Ω'_l, h₀⟩ | ⟨Ω'_l, h₁⟩
    · exact Or.inl ⟨Ω'_l, h₀⟩
    · exact Or.inr ⟨Ω'_l, h₁⟩
  | matchSum _ hbranch heval =>
    cases hs; cases hres
    rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact Or.inl ⟨_, heval⟩
    · exact Or.inr ⟨_, heval⟩
  | _ => cases hs <;> cases hres

/-- Inversion for loop when result is panic: some execution of loop body panics. -/
theorem stepEval_loop_panic_cases {prog : Prog} {n : Nat} {Ω_l Ω₁_l : State} {s : Stmt}
    (h : StepEvalStmt .llbcPlus prog n Ω_l (.loop s) (.done .panic Ω₁_l)) :
    ∃ n' Ω'_l, StepEvalStmt .llbcPlus prog n' Ω'_l s (.done .panic Ω₁_l) := by
  generalize hs : Stmt.loop s = s_loop at h
  generalize hres : StepResult.done Outcome.panic Ω₁_l = res at h
  induction h with
  | reorg hreorg _ ih =>
    subst hs hres
    exact ih rfl rfl
  | loopPanic heval =>
    cases hs; cases hres
    exact ⟨_, _, heval⟩
  | loopContinueInner _ _ _ ih₂ =>
    cases hs; cases hres
    exact ih₂ rfl rfl
  | _ => cases hs <;> cases hres

end LeanDev.LLBCSharp
