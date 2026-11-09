import LeanDev.LLBCSharp.HLLC.BridgeFrameRel

/-!
# Pure HLLC Loop-Combinator Reduction and `StepEval` Bridges

This module provides the pure HLLC metatheory for `SymEvalStmtHLLC.loopFixpoint`
(`accTupleExpr`, `letTuple`, `sumInj` / `valInj`, `matchExit` / `bindExitVars`, and `buildLoopExpr`),
both unframed and call-framed via `applySubst sub` + `substMany ρ`.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. `HLLCEnv.setList`, `accTupleVal`, and `accTupleExpr` Evaluation -/

theorem HLLCEnv.lookup?_setList_zip_of_forall₂ {ρ_src : HLLCEnv} {xs : List Var} {vs : List HLLC.Val}
    (h : List.Forall₂ (fun x v => ρ_src.lookup? x = some v) xs vs) (ρ_base : HLLCEnv)
    {y : Var} (hy : y ∈ xs) :
    (ρ_base.setList (xs.zip vs)).lookup? y = ρ_src.lookup? y := by
  induction h generalizing ρ_base with
  | nil => cases hy
  | @cons x v xs vs hxv _ ih =>
    dsimp [HLLCEnv.setList]
    by_cases hy_tl : y ∈ xs
    · exact ih (ρ_base.set x v) hy_tl
    · rcases List.mem_cons.mp hy with rfl | hm
      · have hnot : y ∉ (xs.zip vs).map Prod.fst := fun hm' => by
          obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.mp hm'
          exact hy_tl (List.of_mem_zip hz).1
        rw [HLLCEnv.lookup?_setList_of_not_mem _ _ hnot, HLLCEnv.lookup?_set, hxv]; simp
      · exact False.elim (hy_tl hm)

/-- Canonical tuple value packing the values of `accVars` looked up in `ρ`. -/
def accTupleVal (accVars : List Var) (ρ : HLLCEnv) : HLLC.Val :=
  mkTupleVal (accVars.map (fun x => (ρ.lookup? x).getD (.lit .unit)))

theorem forall₂_lookup?_of_bound {accVars : List Var} {ρ : HLLCEnv}
    (hbound : ∀ x ∈ accVars, ∃ hv, ρ.lookup? x = some hv) :
    List.Forall₂ (fun x v => ρ.lookup? x = some v) accVars
      (accVars.map (fun x => (ρ.lookup? x).getD (.lit .unit))) := by
  induction accVars with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hv, hxv⟩ := hbound x (.head _)
    refine .cons ?_ (ih (fun y hy => hbound y (.tail _ hy)))
    simp [hxv]

theorem accTupleVal_eq_mkTupleVal_of_forall₂ {accVars : List Var} {vs : List HLLC.Val} {ρ : HLLCEnv}
    (h : List.Forall₂ (fun x v => ρ.lookup? x = some v) accVars vs) :
    accTupleVal accVars ρ = mkTupleVal vs := by
  unfold accTupleVal
  congr 1
  induction h with
  | nil => rfl
  | @cons x v xs vs hxv _ ih => simp [hxv, ih]

theorem stepEval_accTupleExpr_substMany_of_forall₂ (prog : HLLC.Prog) (n : Nat)
    {accVars : List Var} {vs : List HLLC.Val} {ρ : HLLCEnv}
    (h : List.Forall₂ (fun x v => ρ.lookup? x = some v) accVars vs) :
    HLLC.StepEval prog (n + 1) ((accTupleExpr accVars).substMany ρ) (.val (mkTupleVal vs)) := by
  unfold accTupleExpr
  rw [substMany_mkTupleExpr, List.map_map]
  refine stepEval_mkTupleExpr ?_
  induction h with
  | nil => exact .nil
  | @cons x v xs vs hxv _ ih =>
    refine .cons ?_ ih
    simpa [Function.comp_def, Expr.substMany_var_of_lookup?_some hxv] using HLLC.StepEval.val n v

theorem stepEval_accTupleExpr_substMany (prog : HLLC.Prog) (n : Nat)
    {accVars : List Var} {ρ : HLLCEnv}
    (hbound : ∀ x ∈ accVars, ∃ hv, ρ.lookup? x = some hv) :
    HLLC.StepEval prog (n + 1) ((accTupleExpr accVars).substMany ρ)
      (.val (accTupleVal accVars ρ)) :=
  stepEval_accTupleExpr_substMany_of_forall₂ prog n (forall₂_lookup?_of_bound hbound)

theorem stepEval_accTupleExpr_applySubst_substMany (prog : HLLC.Prog) (n : Nat)
    (sub : IdSubst) {accVars : List Var} {ρ : HLLCEnv}
    (hbound : ∀ x ∈ accVars.map sub.applyHLLCVar, ∃ hv, ρ.lookup? x = some hv) :
    HLLC.StepEval prog (n + 1) (((accTupleExpr accVars).applySubst sub).substMany ρ)
      (.val (accTupleVal (accVars.map sub.applyHLLCVar) ρ)) := by
  rw [accTupleExpr_applySubst]
  exact stepEval_accTupleExpr_substMany prog n hbound

/-! ## 2. Exact-Fuel `letTuple` Equivalence & `accTupleExpr` Round-Trip -/

private theorem IdSubst.applyHLLCVar_eq_tmpVar_iff (sub : IdSubst) (s : Var) (idx : Nat) :
    sub.applyHLLCVar s = tmpVar idx ↔ s = tmpVar idx := by
  constructor
  · dsimp only [IdSubst.applyHLLCVar]
    split
    · exact fun h => False.elim (progVar_ne_tmpVar _ idx h)
    · split
      · exact fun h => False.elim (anonVar_ne_tmpVar _ idx h)
      · split
        · exact fun h => False.elim (symVar_ne_tmpVar _ idx h)
        · split
          · exact fun h => False.elim (backVar_ne_tmpVar _ idx h)
          · exact id
  · rintro rfl; exact IdSubst.applyHLLCVar_tmpVar sub idx

theorem stepEval_letIn_val_iff {prog : HLLC.Prog} {n : Nat} {x : Var} {e₁ k : HLLC.Expr}
    {hv : HLLC.Val} {res : HLLC.Result}
    (he₁ : HLLC.StepEval prog (n + 1) e₁ (.val hv)) :
    HLLC.StepEval prog (n + 1) (.letIn x e₁ k) res ↔
      HLLC.StepEval prog (n + 1) (k.subst x hv) res := by
  constructor
  · intro hev
    cases hev with
    | letVal he₁' he₂ =>
      have heq := HLLC.StepEval.deterministic he₁' he₁
      injection heq with hv_eq; subst hv_eq; exact he₂
    | letAbort he₁' habort =>
      rw [HLLC.StepEval.deterministic he₁' he₁] at habort; cases habort
  · exact .letVal he₁

theorem stepEval_substMany_letIn_val_iff {prog : HLLC.Prog} {n : Nat} {x : Var} {e₁ k : HLLC.Expr}
    {ρ : HLLCEnv} {hv : HLLC.Val} {res : HLLC.Result}
    (he₁ : HLLC.StepEval prog (n + 1) (e₁.substMany ρ) (.val hv)) :
    HLLC.StepEval prog (n + 1) ((HLLC.Expr.letIn x e₁ k).substMany ρ) res ↔
      HLLC.StepEval prog (n + 1) (k.substMany (ρ.set x hv)) res := by
  rw [Expr.substMany_letIn, ← Expr.subst_substMany_erase]
  exact stepEval_letIn_val_iff he₁

theorem stepEval_substMany_letTuple_iff {prog : HLLC.Prog} :
    ∀ (xs : List Var) (vs : List HLLC.Val) {n : Nat} {e_tup body : HLLC.Expr}
      {ρ : HLLCEnv} {tmpBase : Nat} {res : HLLC.Result},
      HLLC.StepEval prog (n + 1) (e_tup.substMany ρ) (.val (mkTupleVal vs)) →
      xs.length = vs.length →
      (∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j) →
      (∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false) →
      (HLLC.StepEval prog (n + 1) ((letTuple xs e_tup body tmpBase).substMany ρ) res ↔
        HLLC.StepEval prog (n + 1) (body.substMany (ρ.setList (xs.zip vs))) res)
  | [], [], _, _, body, ρ, tmpBase, res, he_tup, _, _, hbody => by
    dsimp [letTuple, HLLCEnv.setList]
    have h₁ := stepEval_substMany_letIn_val_iff (x := tmpVar tmpBase) (k := body) (res := res) he_tup
    rwa [Expr.substMany_set_of_hasVar_false (hbody tmpBase (Nat.le_refl _))] at h₁
  | [x], [v], _, _, body, ρ, tmpBase, _, he_tup, _, _, _ => by
    dsimp [letTuple, mkTupleVal, HLLCEnv.setList] at he_tup ⊢
    exact stepEval_substMany_letIn_val_iff he_tup
  | x :: x₁ :: rx, v :: v₁ :: rv, n, e_tup, body, ρ, tmpBase, res, he_tup, hlen, hxs, hbody => by
    dsimp [letTuple, mkTupleVal] at he_tup ⊢
    let t := tmpVar tmpBase
    let v_tl := mkTupleVal (v₁ :: rv)
    have h₁ := stepEval_substMany_letIn_val_iff (x := t)
      (k := .letIn x (.fst (.var t)) (letTuple (x₁ :: rx) (.snd (.var t)) body (tmpBase + 1)))
      (res := res) he_tup
    have hfst : HLLC.StepEval prog (n + 1)
        (((HLLC.Expr.fst (.var t)).substMany (ρ.set t (.pair v v_tl)))) (.val v) := by
      rw [Expr.substMany_fst, Expr.substMany_var_of_lookup?_some (hv := .pair v v_tl) (by simp)]
      exact .fstVal (.val n _)
    have h₂ := stepEval_substMany_letIn_val_iff (x := x)
      (k := letTuple (x₁ :: rx) (.snd (.var t)) body (tmpBase + 1)) (res := res) hfst
    let ρ₁ := (ρ.set t (.pair v v_tl)).set x v
    have hxt : t ≠ x := (hxs x (.head _) tmpBase (Nat.le_refl _)).symm
    have hsnd : HLLC.StepEval prog (n + 1) (((HLLC.Expr.snd (.var t)).substMany ρ₁)) (.val v_tl) := by
      rw [Expr.substMany_snd, Expr.substMany_var_of_lookup?_some (hv := .pair v v_tl) (by simp [ρ₁, hxt])]
      exact .sndVal (.val n _)
    have h₃ := stepEval_substMany_letTuple_iff (x₁ :: rx) (v₁ :: rv) (tmpBase := tmpBase + 1)
      (res := res) hsnd (Nat.succ.inj hlen)
      (fun y hy j hj => hxs y (.tail _ hy) j (by omega)) (fun j hj => hbody j (by omega))
    have heq_body : body.substMany (ρ₁.setList ((x₁ :: rx).zip (v₁ :: rv))) =
        body.substMany ((ρ.set x v).setList ((x₁ :: rx).zip (v₁ :: rv))) := by
      refine Expr.substMany_congr_lookup (fun y hy => HLLCEnv.lookup?_setList_congr ?_)
      have hyt : y ≠ t := fun h => by subst h; rw [hbody tmpBase (Nat.le_refl _)] at hy; cases hy
      simp [ρ₁, hyt]
    rw [heq_body] at h₃
    exact (h₁.trans h₂).trans h₃
  | [], _ :: _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen

theorem stepEval_letTuple_accTupleVal_set_iff (prog : HLLC.Prog) (n : Nat)
    {accVars : List Var} {body : HLLC.Expr} {ρ_outer ρ_iter : HLLCEnv} {res : HLLC.Result}
    (hvars : ∀ x ∈ accVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hbound : ∀ x ∈ accVars, ∃ hv, ρ_iter.lookup? x = some hv)
    (hnotmp : ExprNoTmpVars body)
    (hagree : ∀ y, body.hasVar y = Bool.true → y ∉ accVars → ρ_outer.lookup? y = ρ_iter.lookup? y) :
    HLLC.StepEval prog (n + 1)
      ((letTuple accVars (.var (tmpVar 0)) body 1).substMany
        (ρ_outer.set (tmpVar 0) (accTupleVal accVars ρ_iter))) res ↔
      HLLC.StepEval prog (n + 1) (body.substMany ρ_iter) res := by
  let vs := accVars.map (fun x => (ρ_iter.lookup? x).getD (.lit .unit))
  let ρ₀ := ρ_outer.set (tmpVar 0) (mkTupleVal vs)
  have hf₂ := forall₂_lookup?_of_bound hbound
  have he_tup : HLLC.StepEval prog (n + 1)
      ((HLLC.Expr.var (tmpVar 0)).substMany ρ₀) (.val (mkTupleVal vs)) := by
    rw [Expr.substMany_var_of_lookup?_some (hv := mkTupleVal vs) (by simp [ρ₀])]
    exact .val n _
  have hiff := stepEval_substMany_letTuple_iff accVars vs (body := body) (tmpBase := 1)
    (res := res) he_tup (by simp [vs]) hvars (fun j _ => hnotmp j)
  have heq : body.substMany (ρ₀.setList (accVars.zip vs)) = body.substMany ρ_iter := by
    refine Expr.substMany_congr_lookup (fun y hy => ?_)
    by_cases hmem : y ∈ accVars
    · exact HLLCEnv.lookup?_setList_zip_of_forall₂ hf₂ ρ₀ hmem
    · have hnot : y ∉ (accVars.zip vs).map Prod.fst := fun hm => by
        obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.mp hm
        exact hmem (List.of_mem_zip hz).1
      have hne0 : y ≠ tmpVar 0 := fun h => by subst h; rw [hnotmp 0] at hy; cases hy
      rw [HLLCEnv.lookup?_setList_of_not_mem _ _ hnot]
      simp only [ρ₀, HLLCEnv.lookup?_set, hne0, ↓reduceIte]
      exact hagree y hy hmem
  rw [heq] at hiff
  exact hiff

theorem stepEval_letTuple_accTupleVal_erase_iff (prog : HLLC.Prog) (n : Nat)
    {accVars : List Var} {body : HLLC.Expr} {ρ_outer ρ_iter : HLLCEnv} {res : HLLC.Result}
    (hvars : ∀ x ∈ accVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hbound : ∀ x ∈ accVars, ∃ hv, ρ_iter.lookup? x = some hv)
    (hnotmp : ExprNoTmpVars body)
    (hagree : ∀ y, body.hasVar y = Bool.true → y ∉ accVars → ρ_outer.lookup? y = ρ_iter.lookup? y) :
    HLLC.StepEval prog (n + 1)
      (((letTuple accVars (.var (tmpVar 0)) body 1).substMany (ρ_outer.erase (tmpVar 0))).subst
        (tmpVar 0) (accTupleVal accVars ρ_iter)) res ↔
      HLLC.StepEval prog (n + 1) (body.substMany ρ_iter) res := by
  rw [Expr.subst_substMany_erase]
  exact stepEval_letTuple_accTupleVal_set_iff prog n hvars hbound hnotmp hagree

mutual
theorem Expr.hasVar_renameVars_imp {f : Var → Var} {y : Var} :
    ∀ {e : HLLC.Expr}, (e.renameVars f).hasVar y = Bool.true →
      ∃ x, f x = y ∧ e.hasVar x = Bool.true
  | .val _, h | .panic, h => by cases h
  | .var x, h => by
    simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, beq_iff_eq] at h
    exact ⟨x, h, by simp [HLLC.Expr.hasVar]⟩
  | .unop _ e, h | .fst e, h | .snd e, h | .inl e, h | .inr e, h =>
    Expr.hasVar_renameVars_imp (e := e) h
  | .binop _ e₀ e₁, h | .pair e₀ e₁, h | .app e₀ e₁, h => by
    simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e₀) h₀
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e₁) h₁
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
  | .ite ec et ee, h => by
    simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, Bool.or_eq_true] at h
    rcases h with (hc | ht) | he
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := ec) hc
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := et) ht
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := ee) he
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
  | .letIn z e₁ e₂, h | .loop e₁ z e₂, h => by
    simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h₁ | ⟨hne, hb⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e₁) h₁
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e₂) hb
      have hzx : z ≠ x := fun h => by subst h; simp at hne
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, hzx]⟩
  | .lam z body, h => by
    simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, Bool.and_eq_true] at h
    rcases h with ⟨hne, hb⟩
    obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := body) hb
    have hzx : z ≠ x := fun h => by subst h; simp at hne
    exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, hzx]⟩
  | .matchSum e x₀ e₀ x₁ e₁, h => by
    simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (he | ⟨hne, hb⟩) | ⟨hne, hb⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e) he
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e₀) hb
      have hzx : x₀ ≠ x := fun h => by subst h; simp at hne
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, hzx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e₁) hb
      have hzx : x₁ ≠ x := fun h => by subst h; simp at hne
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVar, hx, bne_iff_ne, hzx]⟩
  | .call _ args, h =>
    Expr.hasVarList_renameVars_imp (es := args) h

theorem Expr.hasVarList_renameVars_imp {f : Var → Var} {y : Var} :
    ∀ {es : List HLLC.Expr},
      HLLC.Expr.hasVarList y (HLLC.Expr.renameVarsList f es) = Bool.true →
      ∃ x, f x = y ∧ HLLC.Expr.hasVarList x es = Bool.true
  | [], h => by cases h
  | e :: es, h => by
    simp only [HLLC.Expr.renameVarsList, HLLC.Expr.hasVarList, Bool.or_eq_true] at h
    rcases h with he | hes
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVar_renameVars_imp (e := e) he
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVarList, hx]⟩
    · obtain ⟨x, rfl, hx⟩ := Expr.hasVarList_renameVars_imp (es := es) hes
      exact ⟨x, rfl, by simp [HLLC.Expr.hasVarList, hx]⟩
end

theorem Expr.hasVar_applySubst_imp {sub : IdSubst} {e : HLLC.Expr} {y : Var}
    (h : (e.applySubst sub).hasVar y = Bool.true) :
    ∃ x, sub.applyHLLCVar x = y ∧ e.hasVar x = Bool.true :=
  Expr.hasVar_renameVars_imp h

private theorem ExprNoTmpVars.applySubst {e : HLLC.Expr} (h : ExprNoTmpVars e) (sub : IdSubst) :
    ExprNoTmpVars (e.applySubst sub) := by
  intro idx
  cases hvar : (e.applySubst sub).hasVar (tmpVar idx) with
  | false => rfl
  | true =>
    obtain ⟨x, hfx, hx⟩ := Expr.hasVar_applySubst_imp hvar
    rw [(IdSubst.applyHLLCVar_eq_tmpVar_iff sub x idx).mp hfx, h idx] at hx
    cases hx

/-! ## 3. `State.loopAccVars` Boundness & `ContWellTyped` Free-Variable Containment -/

theorem State.loopAccVars_ne_tmpVar (Ω : State) {x : Var}
    (hx : x ∈ Ω.loopAccVars) (idx : Nat) : x ≠ tmpVar idx := by
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hx
  rcases hx with (⟨⟨id, v⟩, _, hopt⟩ | ⟨σ, _, rfl⟩) | ⟨A, _, rfl⟩
  · cases hb : v.isBot <;> simp [hb] at hopt
    subst hopt; exact identToHLLC_ne_tmpVar id idx
  · exact symVar_ne_tmpVar σ idx
  · exact backVar_ne_tmpVar A.absId idx

theorem EnvState.WF.lookup?_loopAccVars_applySubst_some {S_fr : EnvState} {Ω_f Ω : State}
    {sub : IdSubst} (hS : S_fr.WF) (hinj : sub.Injective)
    (hΩ : S_fr.Ω = Ω_f.union (Ω.applySubst sub))
    {y : Var} (hy : y ∈ Ω.loopAccVars.map sub.applyHLLCVar) :
    ∃ hv, S_fr.ρ.lookup? y = some hv := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hx
  rcases hx with (⟨⟨id, v⟩, hm, hopt⟩ | ⟨σ, hσ, rfl⟩) | ⟨A, hA, rfl⟩
  · cases hb : v.isBot <;> simp [hb] at hopt
    subst hopt
    have hget : Ω id = some v := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env)).mp hm
    have hget_fr : S_fr.Ω (sub.applyIdent id) = some (v.applySubst sub) := by
      rw [hΩ]; exact State.union_apply_of_right_some (by rw [State.applySubst_apply hinj, hget]; rfl)
    obtain ⟨hv, hlook, _⟩ := hS.val_coherent _ _ hget_fr (by simpa using hb)
    exact ⟨hv, by simpa using hlook⟩
  · simp only [IdSubst.applyHLLCVar_symVar]
    rcases State.containsSym_iff_mem_allSyms.mpr hσ with ⟨id, v, hget, hcs⟩ | ⟨A, hA, hcs⟩
    · have hget_fr : S_fr.Ω (sub.applyIdent id) = some (v.applySubst sub) := by
        rw [hΩ]; exact State.union_apply_of_right_some (by rw [State.applySubst_apply hinj, hget]; rfl)
      have hcs' : (v.applySubst sub).containsSym (sub.sym σ) = Bool.true :=
        Val.containsSym_iff_mem_allSyms.mpr
          (by rw [Val.allSyms_applySubst]; exact List.mem_map_of_mem (Val.containsSym_iff_mem_allSyms.mp hcs))
      exact hS.toRhoWF.sym_bound (sub.sym σ) (fun hf => hf (.inl ⟨_, _, hget_fr, hcs'⟩))
    · have hA_fr : A.applySubst sub ∈ S_fr.Ω.abs := by
        rw [hΩ]; exact List.mem_append_right _ (List.mem_map_of_mem hA)
      have hcs' : (A.applySubst sub).containsSym (sub.sym σ) = Bool.true :=
        RegionAbs.containsSym_iff_mem_allSyms.mpr
          (by rw [RegionAbs.allSyms_applySubst]; exact List.mem_map_of_mem (RegionAbs.containsSym_iff_mem_allSyms.mp hcs))
      exact hS.toRhoWF.sym_bound (sub.sym σ) (fun hf => hf (.inr ⟨_, hA_fr, hcs'⟩))
  · have hA_fr : A.applySubst sub ∈ S_fr.Ω.abs := by
      rw [hΩ]; exact List.mem_append_right _ (List.mem_map_of_mem hA)
    obtain ⟨x₀, b₀, hlook⟩ := hS.toRhoWF.abs_bound _ hA_fr
    exact ⟨.lam x₀ b₀, by simpa [RegionAbs.applySubst] using hlook⟩

private def filterTyEnv (xs : List Var) (f : Var → Option HLLC.Ty) : HLLC.TyEnv :=
  xs.filterMap (fun z => (f z).map (fun τ => (z, τ)))

private theorem filterTyEnv_lookup?_of_not_mem {xs : List Var} {f : Var → Option HLLC.Ty}
    {x : Var} (hnot : x ∉ xs) : HLLC.TyEnv.lookup? (filterTyEnv xs f) x = none := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have hzx : z ≠ x := fun h => hnot (h ▸ .head _)
    have hzs : x ∉ zs := fun hm => hnot (.tail _ hm)
    cases hfz : f z with
    | none => simpa [filterTyEnv, hfz] using ih hzs
    | some _ =>
      simp only [filterTyEnv, List.filterMap_cons, hfz, Option.map_some,
        HLLC.TyEnv.lookup?_cons_ne hzx]
      exact ih hzs

private theorem filterTyEnv_lookup?_of_mem {xs : List Var} {f : Var → Option HLLC.Ty}
    {x : Var} {τ : HLLC.Ty} (hmem : x ∈ xs) (hfx : f x = some τ) :
    HLLC.TyEnv.lookup? (filterTyEnv xs f) x = some τ := by
  induction xs with
  | nil => cases hmem
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx; simp [filterTyEnv, hfx]
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact False.elim (hzx rfl)
      · cases hfz : f z with
        | none => simpa [filterTyEnv, hfz] using ih hmem'
        | some _ =>
          simp only [filterTyEnv, List.filterMap_cons, hfz, Option.map_some,
            HLLC.TyEnv.lookup?_cons_ne hzx]
          exact ih hmem'

private theorem EnvWellTypedWith.restrict_loopAccVars {Ω : State} {Γ : HLLC.TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat} (hw : EnvWellTypedWith Ω Γ L rank) :
    EnvWellTypedWith Ω (filterTyEnv Ω.loopAccVars Γ.lookup?) L rank where
  env_wt id v hg hb := by
    have hm := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env)).mpr hg
    have hacc : identToHLLC id ∈ Ω.loopAccVars :=
      List.mem_append_left _ (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨(id, v), hm, by simp [hb]⟩))
    exact filterTyEnv_lookup?_of_mem hacc (hw.env_wt id v hg hb)
  sym_wt σ τ hsym := by
    have hcs : Ω.containsSym σ := by
      rcases hsym with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
      · exact .inl ⟨id, v, hg, Val.containsSym_of_containsSymWithTy hc⟩
      · exact .inr ⟨A, hA, RegionAbs.containsSym_iff_mem_allSyms.mpr
          (List.mem_flatMap.mpr ⟨v, hv,
            Val.containsSym_iff_mem_allSyms.mp (Val.containsSym_of_containsSymWithTy hc)⟩)⟩
    have hacc : symVar σ ∈ Ω.loopAccVars :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (State.containsSym_iff_mem_allSyms.mp hcs)))
    exact filterTyEnv_lookup?_of_mem hacc (hw.sym_wt σ τ hsym)
  abs_wt A hA :=
    filterTyEnv_lookup?_of_mem
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun B => backVar B.absId) hA))
      (hw.abs_wt A hA)
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

theorem ContWellTyped.hasVar_mem_loopAccVars {prog_hllc : HLLC.Prog} {Ω : State}
    {k : HLLC.Expr} {τ : HLLC.Ty} (hk : ContWellTyped prog_hllc Ω k τ)
    (hwt : ∃ Γ, EnvWellTyped Ω Γ) {x : Var} (hx : k.hasVar x = Bool.true) :
    x ∈ Ω.loopAccVars := by
  obtain ⟨Γ, L, rank, hw⟩ := hwt
  by_cases hmem : x ∈ Ω.loopAccVars
  · exact hmem
  · have hfalse := HasType.hasVar_false_of_lookup?_none
      (hk _ ⟨L, rank, hw.restrict_loopAccVars⟩) (filterTyEnv_lookup?_of_not_mem hmem)
    rw [hfalse] at hx; cases hx

theorem ContWellTyped.applySubst_hasVar_mem_loopAccVars {prog_hllc : HLLC.Prog} {Ω : State}
    {k : HLLC.Expr} {τ : HLLC.Ty} (hk : ContWellTyped prog_hllc Ω k τ)
    (hwt : ∃ Γ, EnvWellTyped Ω Γ) (sub : IdSubst)
    {y : Var} (hy : (k.applySubst sub).hasVar y = Bool.true) :
    y ∈ Ω.loopAccVars.map sub.applyHLLCVar := by
  obtain ⟨x, rfl, hx⟩ := Expr.hasVar_applySubst_imp hy
  exact List.mem_map_of_mem (hk.hasVar_mem_loopAccVars hwt hx)

theorem ContWellTyped.exprNoTmpVars {prog_hllc : HLLC.Prog} {Ω : State}
    {k : HLLC.Expr} {τ : HLLC.Ty} (hk : ContWellTyped prog_hllc Ω k τ)
    (hwt : ∃ Γ, EnvWellTyped Ω Γ) : ExprNoTmpVars k :=
  exprNoTmpVars_of_forall_envWellTyped_hasType hwt hk

/-! ## 4. `sumInj`, `valInj`, and `matchExit` + `bindExitVars` Dispatch -/

@[simp]
theorem substMany_sumInj (j m : Nat) (e : HLLC.Expr) (ρ : HLLCEnv) :
    (sumInj j m e).substMany ρ = sumInj j m (e.substMany ρ) := by
  induction j generalizing m with
  | zero => unfold sumInj; by_cases hm : m ≤ 1 <;> simp [hm]
  | succ j ih => unfold sumInj; by_cases hm : m ≤ 1 <;> simp [hm, ih (m - 1)]

theorem stepEval_sumInj_of_stepEval_val {prog : HLLC.Prog} {n : Nat}
    (j m : Nat) {e : HLLC.Expr} {v : HLLC.Val}
    (he : HLLC.StepEval prog (n + 1) e (.val v)) :
    HLLC.StepEval prog (n + 1) (sumInj j m e) (.val (valInj j m v)) := by
  induction j generalizing m with
  | zero =>
    unfold sumInj valInj
    by_cases hm : m ≤ 1 <;> simp [hm]
    · exact he
    · exact .inlVal he
  | succ j ih =>
    unfold sumInj valInj
    by_cases hm : m ≤ 1 <;> simp [hm]
    · exact he
    · exact .inrVal (ih (m - 1))

theorem stepEval_sumInj_accTupleExpr_applySubst_substMany (prog : HLLC.Prog) (n j m : Nat)
    (sub : IdSubst) {exitVars : List Var} {ρ_exit : HLLCEnv}
    (hbound : ∀ x ∈ exitVars.map sub.applyHLLCVar, ∃ hv, ρ_exit.lookup? x = some hv) :
    HLLC.StepEval prog (n + 1)
      (((sumInj j m (accTupleExpr exitVars)).applySubst sub).substMany ρ_exit)
      (.val (valInj j m (accTupleVal (exitVars.map sub.applyHLLCVar) ρ_exit))) := by
  rw [sumInj_applySubst, substMany_sumInj]
  exact stepEval_sumInj_of_stepEval_val j m
    (stepEval_accTupleExpr_applySubst_substMany prog n sub hbound)

private theorem exitScrutVar_eq_tmpVar (d : Nat) : ∃ idx, exitScrutVar d = tmpVar idx := by
  cases d with
  | zero => exact ⟨99, rfl⟩
  | succ d₀ => exact ⟨100 + 2 * d₀ + 1, rfl⟩

theorem stepEval_matchSum_inl_iff {prog : HLLC.Prog} {n : Nat} {e e₀ e₁ : HLLC.Expr}
    {x₀ x₁ : Var} {v : HLLC.Val} {res : HLLC.Result}
    (he : HLLC.StepEval prog (n + 1) e (.val (.inl v))) :
    HLLC.StepEval prog (n + 1) (.matchSum e x₀ e₀ x₁ e₁) res ↔
      HLLC.StepEval prog (n + 1) (e₀.subst x₀ v) res := by
  constructor
  · intro hev
    cases hev with
    | matchInl he' hb =>
      have heq := HLLC.StepEval.deterministic he' he
      injection heq with h₁; injection h₁ with hv; subst hv; exact hb
    | matchInr he' _ =>
      have heq := HLLC.StepEval.deterministic he' he
      injection heq with h₁; cases h₁
    | matchAbort he' habort =>
      rw [HLLC.StepEval.deterministic he' he] at habort; cases habort
  · exact .matchInl he

theorem stepEval_matchSum_inr_iff {prog : HLLC.Prog} {n : Nat} {e e₀ e₁ : HLLC.Expr}
    {x₀ x₁ : Var} {v : HLLC.Val} {res : HLLC.Result}
    (he : HLLC.StepEval prog (n + 1) e (.val (.inr v))) :
    HLLC.StepEval prog (n + 1) (.matchSum e x₀ e₀ x₁ e₁) res ↔
      HLLC.StepEval prog (n + 1) (e₁.subst x₁ v) res := by
  constructor
  · intro hev
    cases hev with
    | matchInl he' _ =>
      have heq := HLLC.StepEval.deterministic he' he
      injection heq with h₁; cases h₁
    | matchInr he' hb =>
      have heq := HLLC.StepEval.deterministic he' he
      injection heq with h₁; injection h₁ with hv; subst hv; exact hb
    | matchAbort he' habort =>
      rw [HLLC.StepEval.deterministic he' he] at habort; cases habort
  · exact .matchInr he

private theorem stepEval_letTuple_tmpVar_set_iff (prog : HLLC.Prog) (n : Nat)
    {t_scrut : Var} (ht : ∃ idx, t_scrut = tmpVar idx)
    {ev : List Var} {k : HLLC.Expr} {ρ_acc ρ_outer ρ_exit : HLLCEnv} {res : HLLC.Result}
    (hvars : ∀ x ∈ ev, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound : ∀ x ∈ ev, ∃ hv, ρ_exit.lookup? x = some hv)
    (hnotmp : ExprNoTmpVars k)
    (hagree_acc : ∀ y, (∀ idx, y ≠ tmpVar idx) → ρ_acc.lookup? y = ρ_outer.lookup? y)
    (hagree_out : ∀ y, k.hasVar y = Bool.true → y ∉ ev → ρ_outer.lookup? y = ρ_exit.lookup? y) :
    HLLC.StepEval prog (n + 1)
      ((letTuple ev (.var t_scrut) k 1).substMany (ρ_acc.set t_scrut (accTupleVal ev ρ_exit))) res ↔
      HLLC.StepEval prog (n + 1) (k.substMany ρ_exit) res := by
  obtain ⟨tIdx, rfl⟩ := ht
  let vs := ev.map (fun x => (ρ_exit.lookup? x).getD (.lit .unit))
  let ρ₁ := ρ_acc.set (tmpVar tIdx) (mkTupleVal vs)
  have hf₂ := forall₂_lookup?_of_bound hbound
  have he_tup : HLLC.StepEval prog (n + 1)
      ((HLLC.Expr.var (tmpVar tIdx)).substMany ρ₁) (.val (mkTupleVal vs)) := by
    rw [Expr.substMany_var_of_lookup?_some (hv := mkTupleVal vs) (by simp [ρ₁])]
    exact .val n _
  have hiff := stepEval_substMany_letTuple_iff ev vs (body := k) (tmpBase := 1)
    (res := res) he_tup (by simp [vs]) hvars (fun idx _ => hnotmp idx)
  have heq : k.substMany (ρ₁.setList (ev.zip vs)) = k.substMany ρ_exit := by
    refine Expr.substMany_congr_lookup (fun y hy => ?_)
    by_cases hmem : y ∈ ev
    · exact HLLCEnv.lookup?_setList_zip_of_forall₂ hf₂ ρ₁ hmem
    · have hnot : y ∉ (ev.zip vs).map Prod.fst := fun hm => by
        obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.mp hm
        exact hmem (List.of_mem_zip hz).1
      have hnt_y : ∀ idx, y ≠ tmpVar idx := fun idx h => by
        subst h; rw [hnotmp idx] at hy; cases hy
      rw [HLLCEnv.lookup?_setList_of_not_mem _ _ hnot]
      simp only [ρ₁, HLLCEnv.lookup?_set, hnt_y tIdx, ↓reduceIte]
      exact (hagree_acc y hnt_y).trans (hagree_out y hy hmem)
  rwa [heq] at hiff

private theorem matchExit_cons_of_ne_nil (e_exit a : HLLC.Expr)
    {bs : List HLLC.Expr} (hne : bs ≠ []) (d : Nat) :
    matchExit e_exit (a :: bs) d =
      .matchSum e_exit (tmpVar (100 + 2 * d)) a
        (tmpVar (100 + 2 * d + 1)) (matchExit (.var (tmpVar (100 + 2 * d + 1))) bs (d + 1)) := by
  cases bs with
  | nil => contradiction
  | cons _ _ => rfl

private theorem bindExitVars_cons_ne_nil (evs : List (List Var))
    (k : HLLC.Expr) (ks : List HLLC.Expr) (d : Nat) :
    bindExitVars evs (k :: ks) d ≠ [] := by
  cases ks <;> simp [bindExitVars]

theorem stepEval_matchExit_bindExitVars_set_iff (prog : HLLC.Prog) (n : Nat) :
    ∀ {K_exit : List HLLC.Expr} {exitVarsList : List (List Var)} {j d : Nat}
      {ρ_acc ρ_outer ρ_exit : HLLCEnv} {res : HLLC.Result}
      (hj : j < K_exit.length) (hlen : exitVarsList.length = K_exit.length),
      (∀ x ∈ exitVarsList[j]'(by omega), ∀ idx, 1 ≤ idx → x ≠ tmpVar idx) →
      (∀ x ∈ exitVarsList[j]'(by omega), ∃ hv, ρ_exit.lookup? x = some hv) →
      ExprNoTmpVars (K_exit[j]'hj) →
      (∀ y, (∀ idx, y ≠ tmpVar idx) → ρ_acc.lookup? y = ρ_outer.lookup? y) →
      (∀ y, (K_exit[j]'hj).hasVar y = Bool.true →
        y ∉ exitVarsList[j]'(by omega) → ρ_outer.lookup? y = ρ_exit.lookup? y) →
      (HLLC.StepEval prog (n + 1)
        ((matchExit (.var (exitScrutVar d)) (bindExitVars exitVarsList K_exit d) d).substMany
          (ρ_acc.set (exitScrutVar d)
            (valInj j K_exit.length (accTupleVal (exitVarsList[j]'(by omega)) ρ_exit)))) res ↔
        HLLC.StepEval prog (n + 1) ((K_exit[j]'hj).substMany ρ_exit) res)
  | [], _, _, _, _, _, _, _, hj, _, _, _, _, _, _ => by cases hj
  | [k], exitVarsList, j, d, ρ_acc, ρ_outer, ρ_exit, res, hj, hlen,
      hvars, hbound, hnotmp, hagree_acc, hagree_out => by
    rcases exitVarsList with _ | ⟨ev, _ | _⟩
    · simp at hlen
    · have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      dsimp [bindExitVars, matchExit, valInj] at hvars hbound hnotmp hagree_out ⊢
      exact stepEval_letTuple_tmpVar_set_iff prog n (exitScrutVar_eq_tmpVar d)
        hvars hbound hnotmp hagree_acc hagree_out
    · simp at hlen
  | k₀ :: k₁ :: ks, exitVarsList, j, d, ρ_acc, ρ_outer, ρ_exit, res, hj, hlen,
      hvars, hbound, hnotmp, hagree_acc, hagree_out => by
    rcases exitVarsList with _ | ⟨ev₀, _ | ⟨ev₁, evs⟩⟩
    · simp at hlen
    · simp at hlen
    · let t_d := exitScrutVar d
      let v_inj := valInj j (k₀ :: k₁ :: ks).length
        (accTupleVal ((ev₀ :: ev₁ :: evs)[j]'(by omega)) ρ_exit)
      let ρ₁ := ρ_acc.set t_d v_inj
      have hagree_ρ₁ : ∀ y, (∀ idx, y ≠ tmpVar idx) → ρ₁.lookup? y = ρ_outer.lookup? y := by
        intro y hy
        obtain ⟨idx_d, hd⟩ := exitScrutVar_eq_tmpVar d
        simp [ρ₁, t_d, hd, hy idx_d, hagree_acc y hy]
      have he_scrut : HLLC.StepEval prog (n + 1)
          ((HLLC.Expr.var t_d).substMany ρ₁) (.val v_inj) := by
        rw [Expr.substMany_var_of_lookup?_some (hv := v_inj) (by simp [ρ₁])]
        exact .val n _
      dsimp only [bindExitVars, List.headD_cons, List.tailD_cons]
      rw [matchExit_cons_of_ne_nil _ _ (bindExitVars_cons_ne_nil _ _ _ _), Expr.substMany_matchSum]
      cases j with
      | zero =>
        have hscrut : HLLC.StepEval prog (n + 1)
            ((HLLC.Expr.var t_d).substMany ρ₁) (.val (.inl (accTupleVal ev₀ ρ_exit))) :=
          he_scrut
        refine (stepEval_matchSum_inl_iff hscrut).trans ?_
        rw [Expr.subst_substMany_erase]
        exact stepEval_letTuple_tmpVar_set_iff prog n ⟨100 + 2 * d, rfl⟩
          hvars hbound hnotmp hagree_ρ₁ hagree_out
      | succ j' =>
        have hj' : j' < (k₁ :: ks).length := Nat.lt_of_succ_lt_succ hj
        have hlen' : (ev₁ :: evs).length = (k₁ :: ks).length := Nat.succ.inj hlen
        have hscrut : HLLC.StepEval prog (n + 1)
            ((HLLC.Expr.var t_d).substMany ρ₁)
            (.val (.inr (valInj j' (k₁ :: ks).length
              (accTupleVal ((ev₁ :: evs)[j']'(by omega)) ρ_exit)))) :=
          he_scrut
        refine (stepEval_matchSum_inr_iff hscrut).trans ?_
        rw [Expr.subst_substMany_erase]
        exact stepEval_matchExit_bindExitVars_set_iff prog n
          (j := j') (exitVarsList := ev₁ :: evs) (d := d + 1) (ρ_acc := ρ₁)
          hj' hlen' hvars hbound hnotmp hagree_ρ₁ hagree_out

theorem stepEval_matchExit_bindExitVars_erase_iff (prog : HLLC.Prog) (n : Nat)
    {K_exit : List HLLC.Expr} {exitVarsList : List (List Var)} {j : Nat}
    {ρ_outer ρ_exit : HLLCEnv} {res : HLLC.Result}
    (hj : j < K_exit.length) (hlen : exitVarsList.length = K_exit.length)
    (hvars : ∀ x ∈ exitVarsList[j]'(by omega), ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound : ∀ x ∈ exitVarsList[j]'(by omega), ∃ hv, ρ_exit.lookup? x = some hv)
    (hnotmp : ExprNoTmpVars (K_exit[j]'hj))
    (hagree : ∀ y, (K_exit[j]'hj).hasVar y = Bool.true →
      y ∉ exitVarsList[j]'(by omega) → ρ_outer.lookup? y = ρ_exit.lookup? y) :
    HLLC.StepEval prog (n + 1)
      (((matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0).substMany
        (ρ_outer.erase (tmpVar 99))).subst (tmpVar 99)
        (valInj j K_exit.length (accTupleVal (exitVarsList[j]'(by omega)) ρ_exit))) res ↔
      HLLC.StepEval prog (n + 1) ((K_exit[j]'hj).substMany ρ_exit) res := by
  rw [Expr.subst_substMany_erase]
  exact stepEval_matchExit_bindExitVars_set_iff prog n (d := 0) (ρ_acc := ρ_outer)
    hj hlen hvars hbound hnotmp (fun _ _ => rfl) hagree

/-! ## 5. `buildLoopExpr` Outer-`ρ` Independence and Step / Induction Bridges -/

theorem letTuple_hasVar_imp :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) {y : Var},
      (letTuple xs e_tup body tmpBase).hasVar y = Bool.true →
      (∀ x ∈ xs, ∀ idx, tmpBase ≤ idx → x ≠ tmpVar idx) →
      (∀ idx, tmpBase ≤ idx → body.hasVar (tmpVar idx) = Bool.false) →
      e_tup.hasVar y = Bool.true ∨ (body.hasVar y = Bool.true ∧ y ∉ xs)
  | [], e_tup, body, tmpBase, _, h, _, _ => by
    simp only [letTuple, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.imp id fun ⟨_, hb⟩ => ⟨hb, List.not_mem_nil⟩
  | [x], e_tup, body, _, _, h, _, _ => by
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

theorem substMany_letTuple_erase_congr {xs : List Var} {body : HLLC.Expr} {ρ₀ ρ₁ : HLLCEnv}
    (hvars : ∀ x ∈ xs, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hnotmp : ExprNoTmpVars body)
    (hagree : ∀ y, body.hasVar y = Bool.true → y ∉ xs → ρ₀.lookup? y = ρ₁.lookup? y) :
    (letTuple xs (.var (tmpVar 0)) body 1).substMany (ρ₀.erase (tmpVar 0)) =
      (letTuple xs (.var (tmpVar 0)) body 1).substMany (ρ₁.erase (tmpVar 0)) := by
  refine Expr.substMany_congr_lookup fun y hy => ?_
  rcases letTuple_hasVar_imp xs (.var (tmpVar 0)) body 1 hy hvars (fun idx _ => hnotmp idx) with
    h0 | ⟨hb, hnot⟩
  · simp only [HLLC.Expr.hasVar, beq_iff_eq] at h0; subst h0; simp
  · have hne0 : y ≠ tmpVar 0 := fun h => by subst h; rw [hnotmp 0] at hb; cases hb
    simp [HLLCEnv.lookup?_erase, hne0, hagree y hb hnot]

theorem matchExit_bindExitVars_hasVar_imp :
    ∀ (K_exit : List HLLC.Expr) (exitVarsList : List (List Var)) (d : Nat) {y : Var}
      (hlen : exitVarsList.length = K_exit.length),
      (∀ (j : Nat) (hj : j < exitVarsList.length),
        ∀ x ∈ exitVarsList[j]'hj, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx) →
      (∀ (j : Nat) (hj : j < K_exit.length), ExprNoTmpVars (K_exit[j]'hj)) →
      (matchExit (.var (exitScrutVar d)) (bindExitVars exitVarsList K_exit d) d).hasVar y = Bool.true →
      y = exitScrutVar d ∨
        ∃ (j : Nat) (hj : j < K_exit.length), (K_exit[j]'hj).hasVar y = Bool.true ∧
          y ∉ exitVarsList[j]'(by omega)
  | [], _, _, _, _, _, _, h => by simp [bindExitVars, matchExit, HLLC.Expr.hasVar] at h
  | [k], exitVarsList, d, y, hlen, hvars, hnotmp, h => by
    rcases exitVarsList with _ | ⟨ev, _ | _⟩ <;> try (simp at hlen)
    dsimp [bindExitVars, matchExit] at h
    rcases letTuple_hasVar_imp ev (.var (exitScrutVar d)) k 1 h
      (hvars 0 (by simp)) (fun idx _ => hnotmp 0 (by simp) idx) with hscrut | ⟨hk, hnot⟩
    · simp only [HLLC.Expr.hasVar, beq_iff_eq] at hscrut; exact .inl hscrut.symm
    · exact .inr ⟨0, by simp, hk, hnot⟩
  | k₀ :: k₁ :: ks, exitVarsList, d, y, hlen, hvars, hnotmp, h => by
    rcases exitVarsList with _ | ⟨ev₀, _ | ⟨ev₁, evs⟩⟩ <;> try (simp at hlen)
    have hcons : bindExitVars (ev₀ :: ev₁ :: evs) (k₀ :: k₁ :: ks) d =
        letTuple ev₀ (.var (tmpVar (100 + 2 * d))) k₀ 1 ::
          bindExitVars (ev₁ :: evs) (k₁ :: ks) (d + 1) := rfl
    rw [hcons, matchExit_cons_of_ne_nil _ _ (bindExitVars_cons_ne_nil _ _ _ _) d] at h
    simp only [HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with (hscrut | ⟨hne₀, hleft⟩) | ⟨hne₁, hright⟩
    · exact .inl hscrut.symm
    · rcases letTuple_hasVar_imp ev₀ (.var (tmpVar (100 + 2 * d))) k₀ 1 hleft
        (hvars 0 (by simp)) (fun idx _ => hnotmp 0 (by simp) idx) with hx₀ | ⟨hk₀, hnot⟩
      · simp only [HLLC.Expr.hasVar, beq_iff_eq] at hx₀; exact False.elim (hne₀ hx₀)
      · exact .inr ⟨0, by simp, hk₀, hnot⟩
    · rcases matchExit_bindExitVars_hasVar_imp (k₁ :: ks) (ev₁ :: evs) (d + 1)
        (by simp [hlen]) (fun j hj => hvars (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hnotmp (j + 1) (Nat.succ_lt_succ hj)) hright with hx₁ | ⟨j', hj', hkj, hnot⟩
      · exact False.elim (hne₁ hx₁.symm)
      · exact .inr ⟨j' + 1, Nat.succ_lt_succ hj', hkj, hnot⟩

theorem substMany_matchExit_bindExitVars_erase_congr
    {K_exit : List HLLC.Expr} {exitVarsList : List (List Var)} {ρ₀ ρ₁ : HLLCEnv}
    (hlen : exitVarsList.length = K_exit.length)
    (hvars : ∀ (j : Nat) (hj : j < exitVarsList.length),
      ∀ x ∈ exitVarsList[j]'hj, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hnotmp : ∀ (j : Nat) (hj : j < K_exit.length), ExprNoTmpVars (K_exit[j]'hj))
    (hagree : ∀ (j : Nat) (hj : j < K_exit.length) y, (K_exit[j]'hj).hasVar y = Bool.true →
      y ∉ exitVarsList[j]'(by omega) → ρ₀.lookup? y = ρ₁.lookup? y) :
    (matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0).substMany
        (ρ₀.erase (tmpVar 99)) =
      (matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0).substMany
        (ρ₁.erase (tmpVar 99)) := by
  refine Expr.substMany_congr_lookup fun y hy => ?_
  rcases matchExit_bindExitVars_hasVar_imp K_exit exitVarsList 0 hlen hvars hnotmp hy with
    rfl | ⟨j, hj, hkj, hnot⟩
  · simp [exitScrutVar]
  · have hne99 : y ≠ tmpVar 99 := fun h => by subst h; rw [hnotmp j hj 99] at hkj; cases hkj
    simp [HLLCEnv.lookup?_erase, hne99, hagree j hj y hkj hnot]

theorem stepEval_loop_init_val_iff {prog : HLLC.Prog} {n : Nat}
    {e_init eb : HLLC.Expr} {x : Var} {v_init : HLLC.Val} {res : HLLC.Result}
    (hinit : HLLC.StepEval prog (n + 1) e_init (.val v_init)) :
    HLLC.StepEval prog (n + 1) (.loop e_init x eb) res ↔
      HLLC.StepEval prog (n + 1) (.loop (.val v_init) x eb) res := by
  constructor
  · intro hev
    cases hev with
    | loopBreak hi hb =>
      have heq := HLLC.StepEval.deterministic hi hinit
      injection heq with hv; subst hv; exact .loopBreak (.val n _) hb
    | loopContinue hi hb hrest =>
      have heq := HLLC.StepEval.deterministic hi hinit
      injection heq with hv; subst hv; exact .loopContinue (.val n _) hb hrest
    | loopInitAbort hi habort =>
      rw [HLLC.StepEval.deterministic hi hinit] at habort; cases habort
    | loopBodyAbort hi hb habort =>
      have heq := HLLC.StepEval.deterministic hi hinit
      injection heq with hv; subst hv; exact .loopBodyAbort (.val n _) hb habort
  · intro hev
    cases hev with
    | loopBreak hi hb => cases hi; exact .loopBreak hinit hb
    | loopContinue hi hb hrest => cases hi; exact .loopContinue hinit hb hrest
    | loopInitAbort hi habort => cases hi; cases habort
    | loopBodyAbort hi hb habort => cases hi; exact .loopBodyAbort hinit hb habort

theorem stepEval_letIn_loop_body_panic {prog : HLLC.Prog} {m₁ m₂ : Nat}
    {x_exit x : Var} {e_init eb k_exit : HLLC.Expr} {v_init : HLLC.Val}
    (hinit : HLLC.StepEval prog m₁ e_init (.val v_init))
    (hbody : HLLC.StepEval prog m₂ (eb.subst x v_init) .panic) :
    HLLC.StepEval prog (max m₁ m₂ + 1) (.letIn x_exit (.loop e_init x eb) k_exit) .panic :=
  .letAbort (.loopBodyAbort
    (HLLC.StepEval.mono_fuel (by omega) hinit nofun)
    (HLLC.StepEval.mono_fuel (by omega) hbody nofun) trivial) trivial

theorem stepEval_loop_break_val {prog : HLLC.Prog} {m₁ m₂ : Nat}
    {x : Var} {e_init eb : HLLC.Expr} {v_init v_out : HLLC.Val}
    (hinit : HLLC.StepEval prog m₁ e_init (.val v_init))
    (hbody : HLLC.StepEval prog m₂ (eb.subst x v_init) (.val (.inr v_out))) :
    HLLC.StepEval prog (max m₁ m₂ + 1) (.loop e_init x eb) (.val v_out) :=
  .loopBreak (HLLC.StepEval.mono_fuel (by omega) hinit nofun)
    (HLLC.StepEval.mono_fuel (by omega) hbody nofun)

theorem stepEval_loop_continue_nondiv_iff {prog : HLLC.Prog} {m₁ m₂ : Nat}
    {x : Var} {e_init eb : HLLC.Expr} {v_init v_next : HLLC.Val} {res : HLLC.Result}
    (hne : res ≠ .div)
    (hinit : HLLC.StepEval prog m₁ e_init (.val v_init))
    (hbody : HLLC.StepEval prog m₂ (eb.subst x v_init) (.val (.inl v_next))) :
    (∃ m, HLLC.StepEval prog m (.loop e_init x eb) res) ↔
      (∃ m', HLLC.StepEval prog m' (.loop (.val v_next) x eb) res) := by
  constructor
  · rintro ⟨m, hev⟩
    cases hev with
    | zero => exact False.elim (hne rfl)
    | loopBreak hi hb =>
      injection stepEval_det_nondiv hi hinit nofun nofun with hv; subst hv
      injection stepEval_det_nondiv hb hbody nofun nofun with hs; cases hs
    | loopContinue hi hb hrest =>
      injection stepEval_det_nondiv hi hinit nofun nofun with hv; subst hv
      injection stepEval_det_nondiv hb hbody nofun nofun with hs
      injection hs with hvn; subst hvn
      exact ⟨_, hrest⟩
    | loopInitAbort hi habort =>
      have heq := stepEval_det_nondiv hi hinit hne nofun
      subst heq; cases habort
    | loopBodyAbort hi hb habort =>
      injection stepEval_det_nondiv hi hinit nofun nofun with hv; subst hv
      have heq := stepEval_det_nondiv hb hbody hne nofun
      subst heq; cases habort
  · rintro ⟨m', hrest⟩
    exact ⟨max (max m₁ m₂) m' + 1, .loopContinue
      (HLLC.StepEval.mono_fuel (by omega) hinit nofun)
      (HLLC.StepEval.mono_fuel (by omega) hbody nofun)
      (HLLC.StepEval.mono_fuel (by omega) hrest hne)⟩

theorem stepEval_letIn_loop_init_val_iff {prog : HLLC.Prog} {n : Nat}
    {x_exit x : Var} {e_init eb k_exit : HLLC.Expr} {v_init : HLLC.Val} {res : HLLC.Result}
    (hinit : HLLC.StepEval prog (n + 1) e_init (.val v_init)) :
    HLLC.StepEval prog (n + 1) (.letIn x_exit (.loop e_init x eb) k_exit) res ↔
      HLLC.StepEval prog (n + 1) (.letIn x_exit (.loop (.val v_init) x eb) k_exit) res := by
  constructor
  · intro hev; cases hev with
    | letVal hloop hk => exact .letVal ((stepEval_loop_init_val_iff hinit).mp hloop) hk
    | letAbort hloop habort => exact .letAbort ((stepEval_loop_init_val_iff hinit).mp hloop) habort
  · intro hev; cases hev with
    | letVal hloop hk => exact .letVal ((stepEval_loop_init_val_iff hinit).mpr hloop) hk
    | letAbort hloop habort => exact .letAbort ((stepEval_loop_init_val_iff hinit).mpr hloop) habort

theorem stepEval_letIn_loop_continue_nondiv_iff {prog : HLLC.Prog} {m₁ m₂ : Nat}
    {x_exit x : Var} {e_init eb k_exit : HLLC.Expr} {v_init v_next : HLLC.Val} {res : HLLC.Result}
    (hne : res ≠ .div)
    (hinit : HLLC.StepEval prog m₁ e_init (.val v_init))
    (hbody : HLLC.StepEval prog m₂ (eb.subst x v_init) (.val (.inl v_next))) :
    (∃ m, HLLC.StepEval prog m (.letIn x_exit (.loop e_init x eb) k_exit) res) ↔
      (∃ m', HLLC.StepEval prog m' (.letIn x_exit (.loop (.val v_next) x eb) k_exit) res) := by
  constructor
  · rintro ⟨m, hev⟩
    cases hev with
    | zero => exact False.elim (hne rfl)
    | @letVal n _ _ _ v_out _ hloop hk =>
      obtain ⟨ml, hloop'⟩ :=
        (stepEval_loop_continue_nondiv_iff (res := .val v_out) nofun hinit hbody).mp ⟨_, hloop⟩
      exact ⟨max ml (n + 1) + 1, .letVal
        (HLLC.StepEval.mono_fuel (n' := max ml (n + 1) + 1) (by omega) hloop' nofun)
        (HLLC.StepEval.mono_fuel (n' := max ml (n + 1) + 1) (by omega) hk hne)⟩
    | letAbort hloop habort =>
      obtain ⟨ml, hloop'⟩ := (stepEval_loop_continue_nondiv_iff hne hinit hbody).mp ⟨_, hloop⟩
      exact ⟨ml + 1, .letAbort
        (HLLC.StepEval.mono_fuel (n' := ml + 1) (by omega) hloop' hne) habort⟩
  · rintro ⟨m', hev⟩
    cases hev with
    | zero => exact False.elim (hne rfl)
    | @letVal n _ _ _ v_out _ hloop hk =>
      obtain ⟨ml, hloop'⟩ :=
        (stepEval_loop_continue_nondiv_iff (res := .val v_out) nofun hinit hbody).mpr ⟨_, hloop⟩
      exact ⟨max ml (n + 1) + 1, .letVal
        (HLLC.StepEval.mono_fuel (n' := max ml (n + 1) + 1) (by omega) hloop' nofun)
        (HLLC.StepEval.mono_fuel (n' := max ml (n + 1) + 1) (by omega) hk hne)⟩
    | letAbort hloop habort =>
      obtain ⟨ml, hloop'⟩ := (stepEval_loop_continue_nondiv_iff hne hinit hbody).mpr ⟨_, hloop⟩
      exact ⟨ml + 1, .letAbort
        (HLLC.StepEval.mono_fuel (n' := ml + 1) (by omega) hloop' hne) habort⟩

theorem buildLoopExpr_applySubst_eq (sub : IdSubst) (accVars : List Var)
    (exitVarsList : List (List Var)) (e_body : HLLC.Expr) (K_exit : List HLLC.Expr) :
    (buildLoopExpr accVars exitVarsList e_body K_exit).applySubst sub =
      buildLoopExpr (accVars.map sub.applyHLLCVar) (exitVarsList.map (List.map sub.applyHLLCVar))
        (e_body.applySubst sub) (K_exit.map (HLLC.Expr.applySubst sub)) := by
  unfold buildLoopExpr
  change HLLC.Expr.letIn (sub.applyHLLCVar (tmpVar 99))
    (.loop ((accTupleExpr accVars).applySubst sub) (sub.applyHLLCVar (tmpVar 0))
      ((letTuple accVars (.var (tmpVar 0)) e_body 1).applySubst sub))
    ((matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0).applySubst sub) = _
  rw [accTupleExpr_applySubst, letTuple_applySubst, matchExit_applySubst, bindExitVars_applySubst]
  simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem stepEval_buildLoopExpr_panic {prog : HLLC.Prog} {m_b : Nat}
    {accVars : List Var} (exitVarsList : List (List Var))
    {e_body : HLLC.Expr} (K_exit : List HLLC.Expr) {ρ_iter : HLLCEnv}
    (hvars : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound : ∀ x ∈ accVars, ∃ hv, ρ_iter.lookup? x = some hv)
    (hnotmp : ExprNoTmpVars e_body)
    (hbody : HLLC.StepEval prog m_b (e_body.substMany ρ_iter) .panic) :
    ∃ m, HLLC.StepEval prog m
      ((buildLoopExpr accVars exitVarsList e_body K_exit).substMany ρ_iter) .panic := by
  cases m_b with
  | zero => cases hbody
  | succ nb =>
    have hinit := stepEval_accTupleExpr_substMany prog 0 hbound
    have hb := (stepEval_letTuple_accTupleVal_erase_iff prog nb hvars hbound hnotmp
      (fun _ _ _ => rfl)).mpr hbody
    unfold buildLoopExpr
    rw [Expr.substMany_letIn, Expr.substMany_loop]
    exact ⟨_, stepEval_letIn_loop_body_panic hinit hb⟩

theorem stepEval_buildLoopExpr_exit_nondiv_iff {prog : HLLC.Prog} {m_b j : Nat}
    {accVars : List Var} {exitVarsList : List (List Var)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr}
    {ρ_iter ρ_exit : HLLCEnv} {res : HLLC.Result}
    (hne : res ≠ .div) (hj : j < K_exit.length) (hlen : exitVarsList.length = K_exit.length)
    (hvars_acc : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound_iter : ∀ x ∈ accVars, ∃ hv, ρ_iter.lookup? x = some hv)
    (hnotmp_body : ExprNoTmpVars e_body)
    (hvars_exit : ∀ x ∈ exitVarsList[j]'(by omega), ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound_exit : ∀ x ∈ exitVarsList[j]'(by omega), ∃ hv, ρ_exit.lookup? x = some hv)
    (hnotmp_exit : ExprNoTmpVars (K_exit[j]'hj))
    (hagree_exit : ∀ y, (K_exit[j]'hj).hasVar y = Bool.true →
      y ∉ exitVarsList[j]'(by omega) → ρ_iter.lookup? y = ρ_exit.lookup? y)
    (hbody : HLLC.StepEval prog m_b (e_body.substMany ρ_iter)
      (.val (.inr (valInj j K_exit.length (accTupleVal (exitVarsList[j]'(by omega)) ρ_exit))))) :
    (∃ m, HLLC.StepEval prog m
      ((buildLoopExpr accVars exitVarsList e_body K_exit).substMany ρ_iter) res) ↔
      (∃ m', HLLC.StepEval prog m' ((K_exit[j]'hj).substMany ρ_exit) res) := by
  cases m_b with
  | zero => cases hbody
  | succ nb =>
    have hinit := stepEval_accTupleExpr_substMany prog 0 hbound_iter
    have hb := (stepEval_letTuple_accTupleVal_erase_iff prog nb hvars_acc hbound_iter hnotmp_body
      (fun _ _ _ => rfl)).mpr hbody
    have hloop := stepEval_loop_break_val hinit hb
    unfold buildLoopExpr
    rw [Expr.substMany_letIn, Expr.substMany_loop]
    constructor
    · rintro ⟨m, hev⟩
      cases hev with
      | zero => exact False.elim (hne rfl)
      | @letVal n _ _ _ _ _ hl hk =>
        injection stepEval_det_nondiv hl hloop nofun nofun with hv; subst hv
        exact ⟨n + 1, (stepEval_matchExit_bindExitVars_erase_iff prog n hj hlen
          hvars_exit hbound_exit hnotmp_exit hagree_exit).mp hk⟩
      | letAbort hl habort =>
        have heq := stepEval_det_nondiv hl hloop hne nofun; subst heq; cases habort
    · rintro ⟨m', hk'⟩
      cases m' with
      | zero => cases hk'; exact False.elim (hne rfl)
      | succ n' =>
        have hk_m := (stepEval_matchExit_bindExitVars_erase_iff prog n' hj hlen
          hvars_exit hbound_exit hnotmp_exit hagree_exit).mpr hk'
        exact ⟨max (max 1 (nb + 1) + 1) (n' + 1) + 1, .letVal
          (HLLC.StepEval.mono_fuel (by omega) hloop nofun)
          (HLLC.StepEval.mono_fuel (by omega) hk_m hne)⟩

theorem stepEval_buildLoopExpr_continue_nondiv_iff {prog : HLLC.Prog} {m_b : Nat}
    {accVars : List Var} {exitVarsList : List (List Var)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr}
    {ρ_iter ρ_next : HLLCEnv} {res : HLLC.Result}
    (hne : res ≠ .div) (hlen : exitVarsList.length = K_exit.length)
    (hvars_acc : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound_iter : ∀ x ∈ accVars, ∃ hv, ρ_iter.lookup? x = some hv)
    (hbound_next : ∀ x ∈ accVars, ∃ hv, ρ_next.lookup? x = some hv)
    (hnotmp_body : ExprNoTmpVars e_body)
    (hvars_exit : ∀ (j : Nat) (hj : j < exitVarsList.length),
      ∀ x ∈ exitVarsList[j]'hj, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hnotmp_exit : ∀ (j : Nat) (hj : j < K_exit.length), ExprNoTmpVars (K_exit[j]'hj))
    (hagree_body : ∀ y, e_body.hasVar y = Bool.true → y ∉ accVars →
      ρ_iter.lookup? y = ρ_next.lookup? y)
    (hagree_exit : ∀ (j : Nat) (hj : j < K_exit.length) y, (K_exit[j]'hj).hasVar y = Bool.true →
      y ∉ exitVarsList[j]'(by omega) → ρ_iter.lookup? y = ρ_next.lookup? y)
    (hbody : HLLC.StepEval prog m_b (e_body.substMany ρ_iter)
      (.val (.inl (accTupleVal accVars ρ_next)))) :
    (∃ m, HLLC.StepEval prog m
      ((buildLoopExpr accVars exitVarsList e_body K_exit).substMany ρ_iter) res) ↔
      (∃ m', HLLC.StepEval prog m'
        ((buildLoopExpr accVars exitVarsList e_body K_exit).substMany ρ_next) res) := by
  cases m_b with
  | zero => cases hbody
  | succ nb =>
    have hinit_iter := stepEval_accTupleExpr_substMany prog 0 hbound_iter
    have hinit_next := stepEval_accTupleExpr_substMany prog 0 hbound_next
    have hb := (stepEval_letTuple_accTupleVal_erase_iff prog nb hvars_acc hbound_iter hnotmp_body
      (fun _ _ _ => rfl)).mpr hbody
    have hcongr_b := substMany_letTuple_erase_congr hvars_acc hnotmp_body hagree_body
    have hcongr_k := substMany_matchExit_bindExitVars_erase_congr hlen hvars_exit hnotmp_exit
      hagree_exit
    unfold buildLoopExpr
    rw [Expr.substMany_letIn, Expr.substMany_loop, Expr.substMany_letIn, Expr.substMany_loop]
    refine (stepEval_letIn_loop_continue_nondiv_iff hne hinit_iter hb).trans ?_
    rw [hcongr_b, hcongr_k]
    constructor
    · rintro ⟨m', hm'⟩
      cases m' with
      | zero => cases hm'; exact False.elim (hne rfl)
      | succ n' =>
        exact ⟨n' + 1, (stepEval_letIn_loop_init_val_iff
          (HLLC.StepEval.mono_fuel (by omega) hinit_next nofun)).mpr hm'⟩
    · rintro ⟨m', hm'⟩
      cases m' with
      | zero => cases hm'; exact False.elim (hne rfl)
      | succ n' =>
        exact ⟨n' + 1, (stepEval_letIn_loop_init_val_iff
          (HLLC.StepEval.mono_fuel (by omega) hinit_next nofun)).mp hm'⟩

theorem stepEval_buildLoopExpr_applySubst_panic {prog : HLLC.Prog} {m_b : Nat}
    (sub : IdSubst) {accVars : List Var} (exitVarsList : List (List Var))
    {e_body : HLLC.Expr} (K_exit : List HLLC.Expr) {ρ_iter : HLLCEnv}
    (hvars : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound : ∀ x ∈ accVars.map sub.applyHLLCVar, ∃ hv, ρ_iter.lookup? x = some hv)
    (hnotmp : ExprNoTmpVars (e_body.applySubst sub))
    (hbody : HLLC.StepEval prog m_b ((e_body.applySubst sub).substMany ρ_iter) .panic) :
    ∃ m, HLLC.StepEval prog m
      (((buildLoopExpr accVars exitVarsList e_body K_exit).applySubst sub).substMany ρ_iter) .panic := by
  rw [buildLoopExpr_applySubst_eq]
  refine stepEval_buildLoopExpr_panic _ _ ?_ hbound hnotmp hbody
  intro y hy idx hidx
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact fun hc => hvars x hx idx hidx ((IdSubst.applyHLLCVar_eq_tmpVar_iff sub x idx).mp hc)

theorem stepEval_buildLoopExpr_applySubst_exit_nondiv_iff {prog : HLLC.Prog} {m_b j : Nat}
    (sub : IdSubst) {accVars : List Var} {exitVarsList : List (List Var)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr}
    {ρ_iter ρ_exit : HLLCEnv} {res : HLLC.Result}
    (hne : res ≠ .div) (hj : j < K_exit.length) (hlen : exitVarsList.length = K_exit.length)
    (hvars_acc : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound_iter : ∀ x ∈ accVars.map sub.applyHLLCVar, ∃ hv, ρ_iter.lookup? x = some hv)
    (hnotmp_body : ExprNoTmpVars (e_body.applySubst sub))
    (hvars_exit : ∀ x ∈ exitVarsList[j]'(by omega), ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound_exit : ∀ x ∈ (exitVarsList[j]'(by omega)).map sub.applyHLLCVar,
      ∃ hv, ρ_exit.lookup? x = some hv)
    (hnotmp_exit : ExprNoTmpVars ((K_exit[j]'hj).applySubst sub))
    (hagree_exit : ∀ y, ((K_exit[j]'hj).applySubst sub).hasVar y = Bool.true →
      y ∉ (exitVarsList[j]'(by omega)).map sub.applyHLLCVar →
      ρ_iter.lookup? y = ρ_exit.lookup? y)
    (hbody : HLLC.StepEval prog m_b ((e_body.applySubst sub).substMany ρ_iter)
      (.val (.inr (valInj j K_exit.length
        (accTupleVal ((exitVarsList[j]'(by omega)).map sub.applyHLLCVar) ρ_exit))))) :
    (∃ m, HLLC.StepEval prog m
      (((buildLoopExpr accVars exitVarsList e_body K_exit).applySubst sub).substMany ρ_iter) res) ↔
      (∃ m', HLLC.StepEval prog m' (((K_exit[j]'hj).applySubst sub).substMany ρ_exit) res) := by
  rw [buildLoopExpr_applySubst_eq]
  have hj_m : j < (K_exit.map (HLLC.Expr.applySubst sub)).length := by simp [hj]
  have hlen_m : (exitVarsList.map (List.map sub.applyHLLCVar)).length =
      (K_exit.map (HLLC.Expr.applySubst sub)).length := by simp [hlen]
  simpa using stepEval_buildLoopExpr_exit_nondiv_iff hne hj_m hlen_m
    (fun y hy idx hidx => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact fun hc => hvars_acc x hx idx hidx ((IdSubst.applyHLLCVar_eq_tmpVar_iff sub x idx).mp hc))
    hbound_iter hnotmp_body
    (fun y hy idx hidx => by
      simp only [List.getElem_map] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact fun hc => hvars_exit x hx idx hidx ((IdSubst.applyHLLCVar_eq_tmpVar_iff sub x idx).mp hc))
    (by simpa using hbound_exit) (by simpa using hnotmp_exit)
    (by simpa using hagree_exit) (by simpa using hbody)

theorem stepEval_buildLoopExpr_applySubst_continue_nondiv_iff {prog : HLLC.Prog} {m_b : Nat}
    (sub : IdSubst) {accVars : List Var} {exitVarsList : List (List Var)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr}
    {ρ_iter ρ_next : HLLCEnv} {res : HLLC.Result}
    (hne : res ≠ .div) (hlen : exitVarsList.length = K_exit.length)
    (hvars_acc : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hbound_iter : ∀ x ∈ accVars.map sub.applyHLLCVar, ∃ hv, ρ_iter.lookup? x = some hv)
    (hbound_next : ∀ x ∈ accVars.map sub.applyHLLCVar, ∃ hv, ρ_next.lookup? x = some hv)
    (hnotmp_body : ExprNoTmpVars (e_body.applySubst sub))
    (hvars_exit : ∀ (j : Nat) (hj : j < exitVarsList.length),
      ∀ x ∈ exitVarsList[j]'hj, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (hnotmp_exit : ∀ (j : Nat) (hj : j < K_exit.length),
      ExprNoTmpVars ((K_exit[j]'hj).applySubst sub))
    (hagree_body : ∀ y, (e_body.applySubst sub).hasVar y = Bool.true →
      y ∉ accVars.map sub.applyHLLCVar → ρ_iter.lookup? y = ρ_next.lookup? y)
    (hagree_exit : ∀ (j : Nat) (hj : j < K_exit.length) y,
      ((K_exit[j]'hj).applySubst sub).hasVar y = Bool.true →
      y ∉ (exitVarsList[j]'(by omega)).map sub.applyHLLCVar →
      ρ_iter.lookup? y = ρ_next.lookup? y)
    (hbody : HLLC.StepEval prog m_b ((e_body.applySubst sub).substMany ρ_iter)
      (.val (.inl (accTupleVal (accVars.map sub.applyHLLCVar) ρ_next)))) :
    (∃ m, HLLC.StepEval prog m
      (((buildLoopExpr accVars exitVarsList e_body K_exit).applySubst sub).substMany ρ_iter) res) ↔
      (∃ m', HLLC.StepEval prog m'
        (((buildLoopExpr accVars exitVarsList e_body K_exit).applySubst sub).substMany ρ_next) res) := by
  rw [buildLoopExpr_applySubst_eq]
  have hlen_m : (exitVarsList.map (List.map sub.applyHLLCVar)).length =
      (K_exit.map (HLLC.Expr.applySubst sub)).length := by simp [hlen]
  exact stepEval_buildLoopExpr_continue_nondiv_iff hne hlen_m
    (fun y hy idx hidx => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact fun hc => hvars_acc x hx idx hidx ((IdSubst.applyHLLCVar_eq_tmpVar_iff sub x idx).mp hc))
    hbound_iter hbound_next hnotmp_body
    (fun j hj y hy idx hidx => by
      have hj' : j < exitVarsList.length := by simpa using hj
      simp only [List.getElem_map] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact fun hc => hvars_exit j hj' x hx idx hidx
        ((IdSubst.applyHLLCVar_eq_tmpVar_iff sub x idx).mp hc))
    (fun j hj => by simpa using hnotmp_exit j (by simpa using hj))
    hagree_body
    (fun j hj y hy hnot => by
      have hj' : j < K_exit.length := by simpa using hj
      exact hagree_exit j hj' y (by simpa using hy) (by simpa using hnot))
    hbody

/-! ## 6. Arbitrary-Tuple (`mkTupleVal vs`) Unpack / Dispatch -/

end LeanDev.LLBCSharp
