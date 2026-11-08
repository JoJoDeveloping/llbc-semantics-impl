import LeanDev.LLBCSharp.HLLC.BridgeFrameRel

/-!
# HLLC Call-Entry, Call-Exit, and Caller-Unpacking Bridge Metatheory (`BridgeCall`)

This module provides the HLLC operational reduction, `EvalEquiv`, and panic-propagation
lemmas for modular function calls:
1. `initSymWrapHLLC` call-entry parameter/symbolic/backward-closure binding reduction.
2. `finalContHLLC` call-exit tuple evaluation (`hv_ret` + backward closures).
3. `buildCallExpr` and `applyCallSymbolicHLLC` caller reduction (both call-framed via
   `.applySubst sub` and unframed), covering panic propagation and value unpacking.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. Variable Hygiene & `translatePlace` / `translatePlaceUpdate` Substitution Helpers -/

theorem IdSubst.applyHLLCVar_eq_tmpVar_iff (sub : IdSubst) (s : Var) (idx : Nat) :
    sub.applyHLLCVar s = tmpVar idx ↔ s = tmpVar idx := by
  refine ⟨fun h => ?_, fun h => h ▸ IdSubst.applyHLLCVar_tmpVar sub idx⟩
  dsimp only [IdSubst.applyHLLCVar] at h
  split at h
  · exact False.elim (progVar_ne_tmpVar _ _ h)
  · split at h
    · exact False.elim (anonVar_ne_tmpVar _ _ h)
    · split at h
      · exact False.elim (symVar_ne_tmpVar _ _ h)
      · split at h
        · exact False.elim (backVar_ne_tmpVar _ _ h)
        · exact h

private theorem applyHLLCVar_beq_tmpVar (sub : IdSubst) (y : Var) (idx : Nat) :
    (sub.applyHLLCVar y == tmpVar idx) = (y == tmpVar idx) :=
  Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, IdSubst.applyHLLCVar_eq_tmpVar_iff])

private theorem applyHLLCVar_bne_tmpVar (sub : IdSubst) (y : Var) (idx : Nat) :
    (sub.applyHLLCVar y != tmpVar idx) = (y != tmpVar idx) :=
  Bool.eq_iff_iff.mpr (by simp [bne_iff_ne, IdSubst.applyHLLCVar_eq_tmpVar_iff])

mutual
  theorem hasVar_tmpVar_renameVars_applyHLLCVar (sub : IdSubst) (idx : Nat) :
      ∀ (e : HLLC.Expr), (e.renameVars sub.applyHLLCVar).hasVar (tmpVar idx) = e.hasVar (tmpVar idx)
    | .val _ | .panic => rfl
    | .var y => applyHLLCVar_beq_tmpVar sub y idx
    | .unop _ e | .fst e | .snd e | .inl e | .inr e =>
      hasVar_tmpVar_renameVars_applyHLLCVar sub idx e
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => by
      simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e₀,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e₁]
    | .ite ec et ee => by
      simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx ec,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx et,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx ee]
    | .matchSum e x₀ e₀ x₁ e₁ => by
      simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar,
        applyHLLCVar_bne_tmpVar sub x₀ idx, applyHLLCVar_bne_tmpVar sub x₁ idx,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e₀,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e₁]
    | .letIn y e₁ e₂ | .loop e₁ y e₂ => by
      simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, applyHLLCVar_bne_tmpVar sub y idx,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e₁,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e₂]
    | .lam y body => by
      simp only [HLLC.Expr.renameVars, HLLC.Expr.hasVar, applyHLLCVar_bne_tmpVar sub y idx,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx body]
    | .call _ args =>
      hasVarList_tmpVar_renameVars_applyHLLCVar sub idx args

  theorem hasVarList_tmpVar_renameVars_applyHLLCVar (sub : IdSubst) (idx : Nat) :
      ∀ (es : List HLLC.Expr),
        HLLC.Expr.hasVarList (tmpVar idx) (HLLC.Expr.renameVarsList sub.applyHLLCVar es) =
          HLLC.Expr.hasVarList (tmpVar idx) es
    | [] => rfl
    | e :: es => by
      simp only [HLLC.Expr.renameVarsList, HLLC.Expr.hasVarList,
        hasVar_tmpVar_renameVars_applyHLLCVar sub idx e,
        hasVarList_tmpVar_renameVars_applyHLLCVar sub idx es]
end

@[simp]
theorem hasVar_tmpVar_applySubst (sub : IdSubst) (e : HLLC.Expr) (idx : Nat) :
    (e.applySubst sub).hasVar (tmpVar idx) = e.hasVar (tmpVar idx) :=
  hasVar_tmpVar_renameVars_applyHLLCVar sub idx e

theorem ExprNoTmpVars.applySubst {e : HLLC.Expr} (h : ExprNoTmpVars e) (sub : IdSubst) :
    ExprNoTmpVars (e.applySubst sub) :=
  fun idx => (hasVar_tmpVar_applySubst sub e idx).trans (h idx)

theorem hasVar_tmpVar_translatePlace (Ω : State) (p : Place) (idx : Nat) :
    (translatePlace Ω p).hasVar (tmpVar idx) = Bool.false := by
  induction p with
  | var x _ => exact beq_false_of_ne (progVar_ne_tmpVar x idx)
  | deref _ ih => exact ih
  | proj p δ ih =>
    have hml : (HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).hasVar
        (tmpVar idx) = Bool.false := by
      by_cases h0 : tmpVar 0 = tmpVar idx
      · rw [← h0] at ih ⊢; simp [HLLC.Expr.hasVar, ih]
      · simp [HLLC.Expr.hasVar, ih, beq_false_of_ne h0]
    have hmr : (HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).hasVar
        (tmpVar idx) = Bool.false := by
      by_cases h0 : tmpVar 0 = tmpVar idx
      · rw [← h0] at ih ⊢; simp [HLLC.Expr.hasVar, ih]
      · simp [HLLC.Expr.hasVar, ih, beq_false_of_ne h0]
    cases δ with
    | fst | snd => exact ih
    | left =>
      dsimp only [translatePlace]
      split
      · split
        · exact beq_false_of_ne (symVar_ne_tmpVar _ idx)
        · exact hml
      · exact hml
    | right =>
      dsimp only [translatePlace]
      split
      · split
        · exact beq_false_of_ne (symVar_ne_tmpVar _ idx)
        · exact hmr
      · exact hmr

theorem hasVar_backVar_translatePlace_applySubst (sub : IdSubst) (Ω : State) (p : Place) (b : AbsId) :
    ((translatePlace Ω p).applySubst sub).hasVar (backVar b) = Bool.false := by
  have htb : (tmpVar 0 == backVar b) = Bool.false := beq_false_of_ne (backVar_ne_tmpVar b 0).symm
  induction p with
  | var x _ =>
    change (sub.applyHLLCVar (progVar x) == backVar b) = Bool.false
    rw [IdSubst.applyHLLCVar_progVar]
    exact beq_false_of_ne (progVar_ne_backVar (sub.var x) b)
  | deref _ ih => exact ih
  | proj p δ ih =>
    have hml : ((HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).applySubst sub).hasVar
        (backVar b) = Bool.false := by
      change HLLC.Expr.hasVar (backVar b)
        (.matchSum ((translatePlace Ω p).applySubst sub) (sub.applyHLLCVar (tmpVar 0))
          (.var (sub.applyHLLCVar (tmpVar 0))) (sub.applyHLLCVar (tmpVar 0)) .panic) = Bool.false
      simp [HLLC.Expr.hasVar, ih, htb]
    have hmr : ((HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).applySubst sub).hasVar
        (backVar b) = Bool.false := by
      change HLLC.Expr.hasVar (backVar b)
        (.matchSum ((translatePlace Ω p).applySubst sub) (sub.applyHLLCVar (tmpVar 0))
          .panic (sub.applyHLLCVar (tmpVar 0)) (.var (sub.applyHLLCVar (tmpVar 0)))) = Bool.false
      simp [HLLC.Expr.hasVar, ih, htb]
    cases δ with
    | fst | snd => exact ih
    | left =>
      dsimp only [translatePlace]
      split
      · split
        · rename_i σ _ _
          change (sub.applyHLLCVar (symVar σ) == backVar b) = Bool.false
          rw [IdSubst.applyHLLCVar_symVar]
          exact beq_false_of_ne (symVar_ne_backVar (sub.sym σ) b)
        · exact hml
      · exact hml
    | right =>
      dsimp only [translatePlace]
      split
      · split
        · rename_i σ _ _
          change (sub.applyHLLCVar (symVar σ) == backVar b) = Bool.false
          rw [IdSubst.applyHLLCVar_symVar]
          exact beq_false_of_ne (symVar_ne_backVar (sub.sym σ) b)
        · exact hmr
      · exact hmr

theorem hasVar_tmpVar_translatePlaceUpdate (Ω : State) (p : Place) {e : HLLC.Expr} {idx : Nat}
    (he : e.hasVar (tmpVar idx) = Bool.false) :
    (translatePlaceUpdate Ω p e).hasVar (tmpVar idx) = Bool.false := by
  induction p generalizing e with
  | var _ _ => exact he
  | deref _ ih => exact ih he
  | proj q δ ih =>
    cases δ <;> refine ih ?_ <;>
      simp [HLLC.Expr.hasVar, he, hasVar_tmpVar_translatePlace Ω q idx]

theorem hasVar_tmpVar_succ_bindValSyms (v : Val) {e k : HLLC.Expr} {j : Nat} (hj : 1 ≤ j)
    (he : e.hasVar (tmpVar j) = Bool.false) (hk : k.hasVar (tmpVar j) = Bool.false) :
    (bindValSyms v e k).hasVar (tmpVar j) = Bool.false := by
  have hne : tmpVar 0 ≠ tmpVar j := mt tmpVar_inj.mp (by omega)
  have hbeq : (tmpVar 0 == tmpVar j) = Bool.false := beq_false_of_ne hne
  induction v generalizing e k with
  | sym σ _ =>
    simp [bindValSyms, HLLC.Expr.hasVar, he, hk]
  | pair v₀ v₁ ih₀ ih₁ =>
    exact ih₀ (by simpa [HLLC.Expr.hasVar] using he) (ih₁ (by simpa [HLLC.Expr.hasVar] using he) hk)
  | left v _ ih =>
    exact ih (by simp [HLLC.Expr.hasVar, he, hbeq]) hk
  | right v _ ih =>
    exact ih (by simp [HLLC.Expr.hasVar, he, hbeq]) hk
  | borrowMut _ v ih | loanShr _ v ih => exact ih he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hk

theorem HLLC.Val.applySubst_eq_self_of_hasNoLam (sub : IdSubst) :
    ∀ {hv : HLLC.Val}, hllcValHasNoLam hv = Bool.true → hv.applySubst sub = hv
  | .lit _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [hllcValHasNoLam, Bool.and_eq_true] at h
    have ih₀ := HLLC.Val.applySubst_eq_self_of_hasNoLam sub h.1
    have ih₁ := HLLC.Val.applySubst_eq_self_of_hasNoLam sub h.2
    change HLLC.Val.pair (v₀.applySubst sub) (v₁.applySubst sub) = HLLC.Val.pair v₀ v₁
    rw [ih₀, ih₁]
  | .inl _, h => congrArg HLLC.Val.inl (HLLC.Val.applySubst_eq_self_of_hasNoLam sub h)
  | .inr _, h => congrArg HLLC.Val.inr (HLLC.Val.applySubst_eq_self_of_hasNoLam sub h)
  | .lam _ _, h => by cases h

theorem substMany_translatePlaceUpdate_applySubst_eq_of_eq (sub : IdSubst) (Ω : State) (p : Place)
    {e₁ e₂ : HLLC.Expr} {ρ₁ ρ₂ : HLLCEnv}
    (he : (e₁.applySubst sub).substMany ρ₁ = (e₂.applySubst sub).substMany ρ₂)
    (hpl : ∀ q : Place, ((translatePlace Ω q).applySubst sub).substMany ρ₁ =
      ((translatePlace Ω q).applySubst sub).substMany ρ₂) :
    ((translatePlaceUpdate Ω p e₁).applySubst sub).substMany ρ₁ =
      ((translatePlaceUpdate Ω p e₂).applySubst sub).substMany ρ₂ := by
  induction p generalizing e₁ e₂ with
  | var _ _ => exact he
  | deref _ ih => exact ih he
  | proj q δ ih =>
    cases δ with
    | fst =>
      apply ih
      change HLLC.Expr.substMany (.pair (e₁.applySubst sub) (.snd ((translatePlace Ω q).applySubst sub))) ρ₁ =
        HLLC.Expr.substMany (.pair (e₂.applySubst sub) (.snd ((translatePlace Ω q).applySubst sub))) ρ₂
      simp [he, hpl q]
    | snd =>
      apply ih
      change HLLC.Expr.substMany (.pair (.fst ((translatePlace Ω q).applySubst sub)) (e₁.applySubst sub)) ρ₁ =
        HLLC.Expr.substMany (.pair (.fst ((translatePlace Ω q).applySubst sub)) (e₂.applySubst sub)) ρ₂
      simp [he, hpl q]
    | left =>
      apply ih
      change HLLC.Expr.substMany (.inl (e₁.applySubst sub)) ρ₁ =
        HLLC.Expr.substMany (.inl (e₂.applySubst sub)) ρ₂
      simp [he]
    | right =>
      apply ih
      change HLLC.Expr.substMany (.inr (e₁.applySubst sub)) ρ₁ =
        HLLC.Expr.substMany (.inr (e₂.applySubst sub)) ρ₂
      simp [he]

theorem substMany_set_tmpVar_translatePlaceUpdate_applySubst (sub : IdSubst) (Ω : State) (p : Place)
    {hv : HLLC.Val} (ρ : HLLCEnv) (hhv : hv.applySubst sub = hv) :
    ((translatePlaceUpdate Ω p (.var (tmpVar 0))).applySubst sub).substMany (ρ.set (tmpVar 0) hv) =
      ((translatePlaceUpdate Ω p (.val hv)).applySubst sub).substMany ρ := by
  refine substMany_translatePlaceUpdate_applySubst_eq_of_eq sub Ω p ?_ (fun q => ?_)
  · change HLLC.Expr.substMany (.var (sub.applyHLLCVar (tmpVar 0))) (ρ.set (tmpVar 0) hv) =
      HLLC.Expr.substMany (.val (hv.applySubst sub)) ρ
    rw [IdSubst.applyHLLCVar_tmpVar, hhv, Expr.substMany_val]
    exact Expr.substMany_var_of_lookup?_some (by simp)
  · exact Expr.substMany_set_of_hasVar_false
      ((hasVar_tmpVar_applySubst sub (translatePlace Ω q) 0).trans (hasVar_tmpVar_translatePlace Ω q 0)) ρ hv

theorem substMany_set_tmpVar_translatePlaceUpdate (Ω : State) (p : Place)
    (hv : HLLC.Val) (ρ : HLLCEnv) :
    (translatePlaceUpdate Ω p (.var (tmpVar 0))).substMany (ρ.set (tmpVar 0) hv) =
      (translatePlaceUpdate Ω p (.val hv)).substMany ρ := by
  simpa using substMany_set_tmpVar_translatePlaceUpdate_applySubst IdSubst.idSubst Ω p ρ
    (HLLC.Val.applySubst_idSubst hv)

/-! ## 2. `initSymWrapHLLC` Call-Entry Reduction -/

/-- Parameter-list substitution shorthand matching `HLLC.StepEval.callVal`. -/
abbrev HLLC.substParams (xs : List Var) (vs : List HLLC.Val) (e : HLLC.Expr) : HLLC.Expr :=
  e.substMany (xs.zip vs)

/-- Initial HLLC parameter binding list `(progVar x_i, hv_i)` for `fd`. -/
def initSymParamsEnv (fd : FunDecl) (hvs : List HLLC.Val) : HLLCEnv :=
  (fd.params.map (fun p => progVar p.1)).zip hvs

/-- Left-to-right environment binding of symbolic values across `(paramVals.zip hvs)`. -/
def bindParamSymsEnv : List (Val × HLLC.Val) → List RegionAbs → HLLCEnv → HLLCEnv
  | [], _, ρ => ρ
  | (v_param, hv) :: rest, As, ρ =>
    bindParamSymsEnv rest As (bindValSymsEnv (v_param.expandShrLoans As) hv ρ)

/-- Left-to-right environment binding of initial identity closures `λ z => z` for `absIds`. -/
def bindInitAbsEnv : List AbsId → HLLCEnv → HLLCEnv
  | [], ρ => ρ
  | a :: rest, ρ =>
    bindInitAbsEnv rest (ρ.set (backVar a) (.lam (tmpVar 0) (.var (tmpVar 0))))

/-- Full initial HLLC environment `ρ_init` produced by stepping through `initSymWrapHLLC`. -/
def initSymHLLCEnv (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val)
    (As : List RegionAbs) (hvs : List HLLC.Val) : HLLCEnv :=
  bindInitAbsEnv absIds (bindParamSymsEnv (paramVals.zip hvs) As (initSymParamsEnv fd hvs))

theorem lookup?_zip_of_not_mem {xs : List Var} {vs : List HLLC.Val} {y : Var}
    (hnot : y ∉ xs) : HLLCEnv.lookup? (xs.zip vs) y = none := by
  induction xs generalizing vs with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have hne : x ≠ y := fun h => hnot (h ▸ .head _)
      simp [HLLCEnv.lookup?, hne, ih (fun hm => hnot (.tail _ hm))]

theorem lookup?_zip_forall₂ {xs : List Var} {vs : List HLLC.Val}
    (hnodup : xs.Nodup) (hlen : xs.length = vs.length) :
    List.Forall₂ (fun x v => HLLCEnv.lookup? (xs.zip vs) x = some v) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp at hlen ⊢
  | cons x xs ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨hx_not_mem, hnodup_xs⟩ := List.nodup_cons.mp hnodup
      refine .cons (by simp [HLLCEnv.lookup?]) ?_
      refine List.Forall₂.imp (fun {y w} hlook => ?_) (ih hnodup_xs (Nat.succ.inj hlen))
      have hne : x ≠ y := fun heq => by
        subst heq
        have hnone := lookup?_zip_of_not_mem (vs := vs) hx_not_mem
        rw [hnone] at hlook; cases hlook
      simp [HLLCEnv.lookup?, hne, hlook]

theorem noTmpVars_initSymParamsEnv (fd : FunDecl) (hvs : List HLLC.Val) :
    (initSymParamsEnv fd hvs).NoTmpVars := by
  intro idx
  refine lookup?_zip_of_not_mem (fun hmem => ?_)
  obtain ⟨⟨x, _⟩, _, hEq⟩ := List.mem_map.mp hmem
  exact progVar_ne_tmpVar x idx hEq

theorem noTmpVars_bindParamSymsEnv (ps : List (Val × HLLC.Val)) (As : List RegionAbs)
    {ρ : HLLCEnv} (hno : ρ.NoTmpVars) :
    (bindParamSymsEnv ps As ρ).NoTmpVars := by
  induction ps generalizing ρ with
  | nil => exact hno
  | cons p ps ih => exact ih (HLLCEnv.noTmpVars_bindValSymsEnv _ p.2 hno)

theorem noTmpVars_bindInitAbsEnv (absIds : List AbsId) {ρ : HLLCEnv} (hno : ρ.NoTmpVars) :
    (bindInitAbsEnv absIds ρ).NoTmpVars := by
  induction absIds generalizing ρ with
  | nil => exact hno
  | cons a rest ih => exact ih (HLLCEnv.noTmpVars_set hno (backVar_ne_tmpVar a) _)

theorem noTmpVars_initSymHLLCEnv (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val)
    (As : List RegionAbs) (hvs : List HLLC.Val) :
    (initSymHLLCEnv fd absIds paramVals As hvs).NoTmpVars :=
  noTmpVars_bindInitAbsEnv absIds
    (noTmpVars_bindParamSymsEnv _ As (noTmpVars_initSymParamsEnv fd hvs))

theorem lookup?_bindParamSymsEnv_of_ne_symVar (ps : List (Val × HLLC.Val)) (As : List RegionAbs)
    (ρ : HLLCEnv) {y : Var} (hy : ∀ σ, y ≠ symVar σ) :
    (bindParamSymsEnv ps As ρ).lookup? y = ρ.lookup? y := by
  induction ps generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    exact (ih _).trans (lookup?_bindValSymsEnv_of_not_mem_allSyms _ p.2 ρ (fun σ _ => hy σ))

theorem lookup?_bindInitAbsEnv_of_ne_backVar (absIds : List AbsId) (ρ : HLLCEnv) {y : Var}
    (hy : ∀ a, y ≠ backVar a) :
    (bindInitAbsEnv absIds ρ).lookup? y = ρ.lookup? y := by
  induction absIds generalizing ρ with
  | nil => rfl
  | cons a rest ih =>
    exact (ih _).trans (by simp [hy a])

theorem lookup?_bindInitAbsEnv_of_not_mem {absIds : List AbsId} (ρ : HLLCEnv) {id : AbsId}
    (hnot : id ∉ absIds) :
    (bindInitAbsEnv absIds ρ).lookup? (backVar id) = ρ.lookup? (backVar id) := by
  induction absIds generalizing ρ with
  | nil => rfl
  | cons a rest ih =>
    have hne : backVar id ≠ backVar a := mt backVar_inj.mp (fun h => hnot (h ▸ .head _))
    exact (ih _ (fun hm => hnot (.tail _ hm))).trans (by simp [hne])

theorem lookup?_bindInitAbsEnv_mem {absIds : List AbsId} (ρ : HLLCEnv) {id : AbsId}
    (hmem : id ∈ absIds) :
    (bindInitAbsEnv absIds ρ).lookup? (backVar id) = some (.lam (tmpVar 0) (.var (tmpVar 0))) := by
  induction absIds generalizing ρ with
  | nil => cases hmem
  | cons a rest ih =>
    by_cases hin : id ∈ rest
    · exact ih _ hin
    · rcases List.mem_cons.mp hmem with rfl | hr
      · rw [bindInitAbsEnv, lookup?_bindInitAbsEnv_of_not_mem _ hin]; simp
      · exact False.elim (hin hr)

theorem lookup?_initSymHLLCEnv_backVar (fd : FunDecl) {absIds : List AbsId}
    (paramVals : List Val) (As : List RegionAbs) (hvs : List HLLC.Val) {id : AbsId}
    (hmem : id ∈ absIds) :
    (initSymHLLCEnv fd absIds paramVals As hvs).lookup? (backVar id) =
      some (.lam (tmpVar 0) (.var (tmpVar 0))) :=
  lookup?_bindInitAbsEnv_mem _ hmem

theorem lookup?_initSymHLLCEnv_anonVar (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (hvs : List HLLC.Val) (u : Unnamed) :
    (initSymHLLCEnv fd absIds paramVals As hvs).lookup? (anonVar u) = none := by
  unfold initSymHLLCEnv
  rw [lookup?_bindInitAbsEnv_of_ne_backVar _ _ (anonVar_ne_backVar u),
    lookup?_bindParamSymsEnv_of_ne_symVar _ _ _ (anonVar_ne_symVar u)]
  refine lookup?_zip_of_not_mem (fun hmem => ?_)
  obtain ⟨⟨x, _⟩, _, hEq⟩ := List.mem_map.mp hmem
  exact progVar_ne_anonVar x u hEq

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hf : List.Forall₂ R xs ys) :
    ∀ (i : Nat) (hi : i < xs.length), R xs[i] (ys[i]'(hf.length_eq ▸ hi)) := by
  induction hf with
  | nil => intro i hi; cases hi
  | cons hr _ ih =>
    intro i hi
    cases i with
    | zero => exact hr
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem lookup?_initSymHLLCEnv_progVar_forall₂ (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (hvs : List HLLC.Val)
    (hnodup : (fd.params.map Prod.fst).Nodup) (hlen : fd.params.length = hvs.length) :
    List.Forall₂ (fun x hv =>
      (initSymHLLCEnv fd absIds paramVals As hvs).lookup? (progVar x) = some hv)
      (fd.params.map Prod.fst) hvs := by
  have hbase : ∀ (ps : List (Var × Ty)) (vs : List HLLC.Val),
      (ps.map Prod.fst).Nodup → ps.length = vs.length →
      List.Forall₂ (fun x hv => HLLCEnv.lookup? ((ps.map (fun p => progVar p.1)).zip vs) (progVar x) = some hv)
        (ps.map Prod.fst) vs := by
    intro ps vs hnd hl
    induction ps generalizing vs with
    | nil => cases vs <;> simp at hl ⊢
    | cons p ps ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        obtain ⟨hnot, hnd_ps⟩ := List.nodup_cons.mp hnd
        refine .cons (by simp [HLLCEnv.lookup?]) ?_
        refine List.Forall₂.imp (fun {y w} hlook => ?_) (ih vs hnd_ps (Nat.succ.inj hl))
        have hne : progVar p.1 ≠ progVar y := mt progVar_inj.mp (fun heq => by
          subst heq
          have hnone : HLLCEnv.lookup? ((ps.map (fun q => progVar q.1)).zip vs) (progVar p.1) = none :=
            lookup?_zip_of_not_mem (fun hm => by
              obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
              exact hnot (progVar_inj.mp he ▸ List.mem_map_of_mem (f := Prod.fst) hq))
          rw [hnone] at hlook; cases hlook)
        simp [HLLCEnv.lookup?, hne, hlook]
  refine List.Forall₂.imp (fun {x hv} hlook => ?_) (hbase fd.params hvs hnodup hlen)
  unfold initSymHLLCEnv initSymParamsEnv
  rw [lookup?_bindInitAbsEnv_of_ne_backVar _ _ (progVar_ne_backVar x),
    lookup?_bindParamSymsEnv_of_ne_symVar _ _ _ (progVar_ne_symVar x)]
  exact hlook

theorem lookup?_initSymHLLCEnv_progVar_getElem (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (hvs : List HLLC.Val)
    (hnodup : (fd.params.map Prod.fst).Nodup) (hlen : fd.params.length = hvs.length)
    (i : Nat) (hi : i < fd.params.length) :
    (initSymHLLCEnv fd absIds paramVals As hvs).lookup? (progVar fd.params[i].1) =
      some (hvs[i]'(by omega)) := by
  have hf := lookup?_initSymHLLCEnv_progVar_forall₂ fd absIds paramVals As hvs hnodup hlen
  have hget := forall₂_getElem hf i (by simpa using hi)
  simpa [List.getElem_map] using hget

theorem lookup?_initSymHLLCEnv_progVar_not_mem (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (hvs : List HLLC.Val) {x : Var}
    (hnot : x ∉ fd.params.map Prod.fst) :
    (initSymHLLCEnv fd absIds paramVals As hvs).lookup? (progVar x) = none := by
  unfold initSymHLLCEnv
  rw [lookup?_bindInitAbsEnv_of_ne_backVar _ _ (progVar_ne_backVar x),
    lookup?_bindParamSymsEnv_of_ne_symVar _ _ _ (progVar_ne_symVar x)]
  refine lookup?_zip_of_not_mem (fun hmem => ?_)
  obtain ⟨⟨y, τ⟩, hy, hEq⟩ := List.mem_map.mp hmem
  exact hnot (progVar_inj.mp hEq ▸ List.mem_map_of_mem (f := Prod.fst) hy)

theorem evalEquiv_substMany_foldr_bindParamSyms (prog_hllc : HLLC.Prog)
    (As : List RegionAbs) (k : HLLC.Expr) :
    ∀ (xs : List Var) (paramVals : List Val) (hvs : List HLLC.Val) (ρ : HLLCEnv),
      List.Forall₂ (fun x hv => ρ.lookup? (progVar x) = some hv) xs hvs →
      List.Forall₂ (fun v_p hv => ValLiveAgree (v_p.expandShrLoans As) hv hv) paramVals hvs →
      EvalEquiv prog_hllc
        (((xs.zip paramVals).foldr (fun (x, v_param) acc =>
          bindValSyms (v_param.expandShrLoans As) (.var (progVar x)) acc) k).substMany ρ)
        (k.substMany (bindParamSymsEnv (paramVals.zip hvs) As ρ))
  | [], [], [], ρ, _, _ => .refl prog_hllc _
  | _ :: _, _, [], _, hx, _ => by cases hx
  | [], _, _ :: _, _, hx, _ => by cases hx
  | _ :: _, [], _ :: _, _, _, hv => by cases hv
  | [], _ :: _, [], _, _, hv => by cases hv
  | x :: xs, v_p :: paramVals, hv :: hvs, ρ, .cons hlook hxs, .cons hagree hpvs => by
    dsimp only [List.zip_cons_cons, List.foldr_cons, bindParamSymsEnv]
    have he_x : HLLC.StepEval prog_hllc 1 (((HLLC.Expr.var (progVar x)).substMany ρ)) (.val hv) := by
      rw [Expr.substMany_var_of_lookup?_some hlook]
      exact .val 0 hv
    have hxs' : List.Forall₂
        (fun y w => (bindValSymsEnv (v_p.expandShrLoans As) hv ρ).lookup? (progVar y) = some w)
        xs hvs :=
      List.Forall₂.imp (fun {y w} hl => by
        rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv ρ (fun σ _ => progVar_ne_symVar y σ)]
        exact hl) hxs
    refine (EvalEquiv.substMany_bindValSyms he_x hagree
      (fun σ _ => beq_false_of_ne (progVar_ne_symVar x σ))).trans ?_
    exact evalEquiv_substMany_foldr_bindParamSyms prog_hllc As k xs paramVals hvs _ hxs' hpvs

theorem evalEquiv_substMany_foldr_bindInitAbs (prog_hllc : HLLC.Prog)
    (absIds : List AbsId) (e_body : HLLC.Expr) (ρ : HLLCEnv) :
    EvalEquiv prog_hllc
      ((absIds.foldr (fun absId acc =>
        HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body).substMany ρ)
      (e_body.substMany (bindInitAbsEnv absIds ρ)) := by
  induction absIds generalizing ρ with
  | nil => exact .refl prog_hllc _
  | cons a rest ih =>
    dsimp only [List.foldr_cons, bindInitAbsEnv]
    have hval : HLLC.StepEval prog_hllc 1
        (((HLLC.Expr.val (.lam (tmpVar 0) (.var (tmpVar 0)))).substMany ρ))
        (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) := by
      rw [Expr.substMany_val]
      exact .val 0 _
    exact (EvalEquiv.substMany_letIn_of_stepEval_val hval).trans (ih _)

theorem evalEquiv_substMany_initSymWrapHLLC (prog_hllc : HLLC.Prog)
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (As : List RegionAbs)
    (hvs : List HLLC.Val) (e_body : HLLC.Expr)
    (hlen : fd.params.length = hvs.length)
    (hnodup : (fd.params.map Prod.fst).Nodup)
    (hagree : List.Forall₂ (fun v_p hv => ValLiveAgree (v_p.expandShrLoans As) hv hv) paramVals hvs) :
    EvalEquiv prog_hllc
      ((initSymWrapHLLC fd absIds paramVals As e_body).substMany
        ((fd.params.map (fun p => progVar p.1)).zip hvs))
      (e_body.substMany (initSymHLLCEnv fd absIds paramVals As hvs)) := by
  unfold initSymWrapHLLC initSymHLLCEnv
  have hxs : List.Forall₂
      (fun x hv => (initSymParamsEnv fd hvs).lookup? (progVar x) = some hv)
      (fd.params.map Prod.fst) hvs := by
    have hf := lookup?_initSymHLLCEnv_progVar_forall₂ fd [] [] As hvs hnodup hlen
    exact hf
  exact (evalEquiv_substMany_foldr_bindParamSyms prog_hllc As _
    (fd.params.map Prod.fst) paramVals hvs (initSymParamsEnv fd hvs) hxs hagree).trans
    (evalEquiv_substMany_foldr_bindInitAbs prog_hllc absIds e_body _)

/-- Exact structural correspondence between a direct (borrowShr/bot/loanMut-free) LLBC# value `v`
    and an HLLC value `hv`, ensuring `bindValSymsEnv v hv ρ` evaluates `v` to `some hv`. -/
inductive ValBindExact : Val → HLLC.Val → Prop where
  | lit (l : Lit) : ValBindExact (.lit l) (.lit (evalLit l))
  | sym (σ : SymId) (τ : Ty) (hv : HLLC.Val) : ValBindExact (.sym σ τ) hv
  | pair {v₀ v₁ : Val} {hv₀ hv₁ : HLLC.Val}
      (h₀ : ValBindExact v₀ hv₀) (h₁ : ValBindExact v₁ hv₁) :
      ValBindExact (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {v : Val} (τ : Ty) {hv : HLLC.Val} (h : ValBindExact v hv) :
      ValBindExact (.left v τ) (.inl hv)
  | right {v : Val} (τ : Ty) {hv : HLLC.Val} (h : ValBindExact v hv) :
      ValBindExact (.right v τ) (.inr hv)
  | borrowMut (ℓ : Loan) {v : Val} {hv : HLLC.Val} (h : ValBindExact v hv) :
      ValBindExact (.borrowMut ℓ v) hv
  | loanShr (ℓ : Loan) {v : Val} {hv : HLLC.Val} (h : ValBindExact v hv) :
      ValBindExact (.loanShr ℓ v) hv

theorem ValBindExact.toValLiveAgree {v : Val} {hv : HLLC.Val} (h : ValBindExact v hv) :
    ValLiveAgree v hv hv := by
  induction h with
  | lit l => exact .lit l _
  | sym σ τ hv => exact .sym σ τ hv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem nodup_append_split {α : Type} {xs ys : List α} (h : (xs ++ ys).Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ (∀ a ∈ xs, a ∉ ys) := by
  induction xs with
  | nil => exact ⟨.nil, h, fun _ hm => by cases hm⟩
  | cons x xs ih =>
    obtain ⟨hx, hrest⟩ := List.nodup_cons.mp h
    obtain ⟨hxs, hys, hdisj⟩ := ih hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hx (List.mem_append_left _ hm), hxs⟩, hys, ?_⟩
    intro a ha hy
    rcases List.mem_cons.mp ha with rfl | hax
    · exact hx (List.mem_append_right _ hy)
    · exact hdisj a hax hy

theorem ValBindExact.congr_evalVal {v : Val} {hv : HLLC.Val} (hb : ValBindExact v hv)
    {Ω : State} {ρ₁ ρ₂ : HLLCEnv} {out : Option HLLC.Val}
    (heval : EvalVal Ω ρ₁ v out)
    (hsym : ∀ σ ∈ v.allSyms, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω ρ₂ v out := by
  induction hb generalizing out with
  | lit l => cases heval; exact .lit l
  | sym σ τ _ =>
    cases heval
    rw [← hsym σ (by simp [Val.allSyms])]
    exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    cases heval with | pair g₀ g₁ =>
    exact .pair
      (ih₀ g₀ (fun σ h => hsym σ (by simp [Val.allSyms, h])))
      (ih₁ g₁ (fun σ h => hsym σ (by simp [Val.allSyms, h])))
  | left τ _ ih =>
    cases heval with | left _ g =>
    exact .left τ (ih g (fun σ h => hsym σ (by simpa [Val.allSyms] using h)))
  | right τ _ ih =>
    cases heval with | right _ g =>
    exact .right τ (ih g (fun σ h => hsym σ (by simpa [Val.allSyms] using h)))
  | borrowMut ℓ _ ih =>
    cases heval with | borrowMut _ g =>
    exact .borrowMut ℓ (ih g (fun σ h => hsym σ (by simpa [Val.allSyms] using h)))
  | loanShr ℓ _ ih =>
    cases heval with | loanShr _ g =>
    exact .loanShr ℓ (ih g (fun σ h => hsym σ (by simpa [Val.allSyms] using h)))

theorem ValBindExact.evalVal_bindValSymsEnv (Ω : State) (ρ : HLLCEnv) {v : Val} {hv : HLLC.Val}
    (hb : ValBindExact v hv) (hnodup : v.allSyms.Nodup) :
    EvalVal Ω (bindValSymsEnv v hv ρ) v (some hv) := by
  induction hb generalizing ρ with
  | lit l => exact .lit l
  | sym σ τ hv =>
    have hlook : (bindValSymsEnv (.sym σ τ) hv ρ).lookup? (symVar σ) = some hv := by
      simp [bindValSymsEnv]
    exact hlook ▸ .sym σ τ
  | @pair v₀ v₁ hv₀ hv₁ hb₀ hb₁ ih₀ ih₁ =>
    obtain ⟨hnd₀, hnd₁, hdisj⟩ := nodup_append_split (by simpa [Val.allSyms] using hnodup)
    dsimp only [bindValSymsEnv]
    have he₀ := ih₀ ρ hnd₀
    have he₀' := hb₀.congr_evalVal he₀ (ρ₂ := bindValSymsEnv v₁ hv₁ (bindValSymsEnv v₀ hv₀ ρ))
      (fun σ hσ => lookup?_bindValSymsEnv_of_not_mem_allSyms v₁ hv₁ _
        (fun σ' hσ' heq => hdisj σ hσ (symVar_inj.mp heq ▸ hσ')))
    exact .pair he₀' (ih₁ (bindValSymsEnv v₀ hv₀ ρ) hnd₁)
  | left τ _ ih => exact .left τ (ih ρ hnodup)
  | right τ _ ih => exact .right τ (ih ρ hnodup)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih ρ hnodup)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih ρ hnodup)

theorem EvalVal.of_expandShrLoans {Ω : State} {ρ : HLLCEnv} {As : List RegionAbs}
    (hshr : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      Ω.findSharedLoanVal? ℓ = some w) :
    ∀ {v : Val} {hv? : Option HLLC.Val},
      EvalVal Ω ρ (v.expandShrLoans As) hv? → EvalVal Ω ρ v hv?
  | .lit _, _, h | .sym _ _, _, h | .bot _, _, h | .loanMut _ _, _, h
  | .borrowRes _ _, _, h | .ignored _, _, h => h
  | .pair _ _, _, .pair h₀ h₁ =>
    .pair (EvalVal.of_expandShrLoans hshr h₀) (EvalVal.of_expandShrLoans hshr h₁)
  | .left _ τ, _, .left _ h => .left τ (EvalVal.of_expandShrLoans hshr h)
  | .right _ τ, _, .right _ h => .right τ (EvalVal.of_expandShrLoans hshr h)
  | .borrowMut ℓ _, _, .borrowMut _ h => .borrowMut ℓ (EvalVal.of_expandShrLoans hshr h)
  | .loanShr ℓ _, _, .loanShr _ h => .loanShr ℓ (EvalVal.of_expandShrLoans hshr h)
  | .borrowShr ℓ τ, _, h => by
    dsimp only [Val.expandShrLoans] at h
    cases hf : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
    | none => rw [hf] at h; exact h
    | some w => rw [hf] at h; exact .borrowShr τ (hshr ℓ w hf) h

theorem EvalVal.toEvalValWithPrev_some {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (prev? : Option HLLC.Val) (h : EvalVal Ω ρ v (some hv)) :
    EvalValWithPrev Ω ρ v prev? (some hv) :=
  EvalValWithPrev.of_evalVal_some h prev?

theorem lookup?_bindParamSymsEnv_of_not_mem (ps : List (Val × HLLC.Val)) (As : List RegionAbs)
    (ρ : HLLCEnv) {σ : SymId}
    (hnot : ∀ p ∈ ps, σ ∉ (p.1.expandShrLoans As).allSyms) :
    (bindParamSymsEnv ps As ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction ps generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    rw [bindParamSymsEnv, ih _ (fun q hq => hnot q (.tail _ hq))]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ p.2 ρ
      (fun σ' hσ' heq => hnot p (.head _) (symVar_inj.mp heq ▸ hσ'))

theorem evalVal_initSymHLLCEnv_expandShrLoans_forall₂ (Ω : State)
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (As : List RegionAbs)
    (hvs : List HLLC.Val)
    (hexact : List.Forall₂ (fun v_p hv => ValBindExact (v_p.expandShrLoans As) hv) paramVals hvs)
    (hnodup : (paramVals.flatMap (fun v_p => (v_p.expandShrLoans As).allSyms)).Nodup) :
    List.Forall₂
      (fun v_p hv => EvalVal Ω (initSymHLLCEnv fd absIds paramVals As hvs) (v_p.expandShrLoans As) (some hv))
      paramVals hvs := by
  have hstep : ∀ (pvs : List Val) (ws : List HLLC.Val) (ρ : HLLCEnv),
      List.Forall₂ (fun v_p hv => ValBindExact (v_p.expandShrLoans As) hv) pvs ws →
      (pvs.flatMap (fun v_p => (v_p.expandShrLoans As).allSyms)).Nodup →
      List.Forall₂
        (fun v_p hv => EvalVal Ω (bindParamSymsEnv (pvs.zip ws) As ρ) (v_p.expandShrLoans As) (some hv))
        pvs ws := by
    intro pvs ws ρ hex hnd
    induction hex generalizing ρ with
    | nil => exact .nil
    | @cons v_p hv pvs' ws' hb hrest ih =>
      obtain ⟨hnd₀, hnd_rest, hdisj⟩ := nodup_append_split (by simpa using hnd)
      dsimp only [List.zip_cons_cons, bindParamSymsEnv]
      have he₀ := hb.evalVal_bindValSymsEnv Ω ρ hnd₀
      have he₀' := hb.congr_evalVal he₀
        (fun σ hσ => lookup?_bindParamSymsEnv_of_not_mem (pvs'.zip ws') As _
          (fun q hq hσ_q => hdisj σ hσ (List.mem_flatMap.mpr ⟨q.1, (List.of_mem_zip hq).1, hσ_q⟩)))
      exact .cons he₀' (ih _ hnd_rest)
  have hparams := hstep paramVals hvs (initSymParamsEnv fd hvs) hexact hnodup
  refine List.Forall₂.imp (fun {v_p hv} hev => ?_) hparams
  exact hev.congr_find_and_sym (fun _ => rfl)
    (fun σ _ => lookup?_bindInitAbsEnv_of_ne_backVar absIds _ (symVar_ne_backVar σ))
    (fun _ _ σ _ _ => lookup?_bindInitAbsEnv_of_ne_backVar absIds _ (symVar_ne_backVar σ))

theorem evalVal_initSymHLLCEnv_forall₂ {Ω₀ : State}
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (As : List RegionAbs)
    (hvs : List HLLC.Val)
    (hexact : List.Forall₂ (fun v_p hv => ValBindExact (v_p.expandShrLoans As) hv) paramVals hvs)
    (hnodup : (paramVals.flatMap (fun v_p => (v_p.expandShrLoans As).allSyms)).Nodup)
    (hshr : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      Ω₀.findSharedLoanVal? ℓ = some w) :
    List.Forall₂
      (fun v_p hv => EvalVal Ω₀ (initSymHLLCEnv fd absIds paramVals As hvs) v_p (some hv))
      paramVals hvs :=
  List.Forall₂.imp (fun {_ _} hev => EvalVal.of_expandShrLoans hshr hev)
    (evalVal_initSymHLLCEnv_expandShrLoans_forall₂ Ω₀ fd absIds paramVals As hvs hexact hnodup)

/-! ## 3. `finalContHLLC` Call-Exit Evaluation -/

/-- Canonical HLLC value produced by `(finalContHLLC fd absIds).substMany ρ`:
    packs `hv_ret` with `backClosures` when `fd.params` contains mutable borrows
    (collapsing to `hv_ret` when `hasMut = false` or `backClosures = []`). -/
def finalContVal (fd : FunDecl) (hv_ret : HLLC.Val) (backClosures : List HLLC.Val) : HLLC.Val :=
  mkTupleVal (hv_ret :: (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then backClosures else []))

@[simp]
theorem finalContVal_nil (fd : FunDecl) (hv_ret : HLLC.Val) :
    finalContVal fd hv_ret [] = hv_ret := by
  simp [finalContVal, mkTupleVal]

theorem finalContVal_of_hasMut_false {fd : FunDecl} (hv_ret : HLLC.Val)
    (backClosures : List HLLC.Val)
    (hmut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false) :
    finalContVal fd hv_ret backClosures = hv_ret := by
  simp [finalContVal, hmut, mkTupleVal]

theorem finalContVal_eq_ret {fd : FunDecl} {hv_ret : HLLC.Val} {backClosures : List HLLC.Val}
    (h : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false ∨ backClosures = []) :
    finalContVal fd hv_ret backClosures = hv_ret := by
  rcases h with hmut | rfl
  · exact finalContVal_of_hasMut_false hv_ret backClosures hmut
  · exact finalContVal_nil fd hv_ret

theorem finalContVal_eq_pair {fd : FunDecl} {hv_ret : HLLC.Val} {backClosures : List HLLC.Val}
    (hmut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true)
    (hne : backClosures ≠ []) :
    finalContVal fd hv_ret backClosures = .pair hv_ret (mkTupleVal backClosures) := by
  cases backClosures with
  | nil => exact False.elim (hne rfl)
  | cons f fs => simp [finalContVal, hmut, mkTupleVal]

theorem stepEval_substMany_mkTupleExpr_vars (prog_hllc : HLLC.Prog) {ρ : HLLCEnv}
    {xs : List Var} {vs : List HLLC.Val}
    (hvars : List.Forall₂ (fun x v => ρ.lookup? x = some v) xs vs) :
    HLLC.StepEval prog_hllc 1 ((mkTupleExpr (xs.map HLLC.Expr.var)).substMany ρ)
      (.val (mkTupleVal vs)) := by
  rw [substMany_mkTupleExpr]
  refine stepEval_mkTupleExpr (n := 0) ?_
  induction hvars with
  | nil => exact .nil
  | @cons x v _ _ hlook _ ih =>
    simp only [List.map_cons, Expr.substMany_var_of_lookup?_some hlook]
    exact .cons (.val 0 v) ih

theorem stepEval_substMany_finalContHLLC_of_lookup (prog_hllc : HLLC.Prog)
    (fd : FunDecl) (absIds : List AbsId) (ρ : HLLCEnv)
    (hv_ret : HLLC.Val) (backClosures : List HLLC.Val)
    (hret : (if fd.retTy == .unit then some (.lit .unit) else ρ.lookup? (progVar fd.retVar)) =
      some hv_ret)
    (hbacks : List.Forall₂ (fun id f => ρ.lookup? (backVar id) = some f) absIds backClosures) :
    HLLC.StepEval prog_hllc 1 ((finalContHLLC fd absIds).substMany ρ)
      (.val (finalContVal fd hv_ret backClosures)) := by
  have he_ret : HLLC.StepEval prog_hllc 1
      ((if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
        else HLLC.Expr.var (progVar fd.retVar)).substMany ρ) (.val hv_ret) := by
    cases hu : fd.retTy == .unit
    · rw [hu] at hret; simp only [Bool.false_eq_true, ↓reduceIte] at hret ⊢
      rw [Expr.substMany_var_of_lookup?_some hret]; exact .val 0 hv_ret
    · rw [hu] at hret; simp only [↓reduceIte, Option.some.injEq] at hret ⊢
      subst hret; rw [Expr.substMany_val]; exact .val 0 _
  unfold finalContHLLC
  cases hmut : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simpa [hmut, finalContVal_of_hasMut_false hv_ret backClosures hmut] using he_ret
  · cases hbacks with
    | nil => simpa [hmut] using he_ret
    | @cons id₀ f₀ ids fs h₀ hrest =>
      simp only [↓reduceIte, List.map_cons, Expr.substMany_pair,
        finalContVal_eq_pair hmut (List.cons_ne_nil f₀ fs)]
      have hvars : List.Forall₂ (fun x v => ρ.lookup? x = some v)
          ((id₀ :: ids).map backVar) (f₀ :: fs) := by
        refine .cons h₀ ?_
        clear h₀
        induction hrest with
        | nil => exact .nil
        | cons h _ ih => exact .cons h ih
      have htup := stepEval_substMany_mkTupleExpr_vars prog_hllc hvars
      simp only [List.map_cons, List.map_map, Function.comp_def] at htup
      exact .pairVal he_ret htup

private theorem exists_backClosures_of_abs_bound {S : EnvState} (hwf : S.RhoWF) :
    ∀ (ids : List AbsId), (∀ id ∈ ids, ∃ A ∈ S.Ω.abs, A.absId = id) →
      ∃ fs : List HLLC.Val,
        List.Forall₂ (fun id f => S.ρ.lookup? (backVar id) = some f ∧ ∃ x body, f = .lam x body)
          ids fs
  | [], _ => ⟨[], .nil⟩
  | id :: ids, habs => by
    obtain ⟨A, hA, rfl⟩ := habs id (.head _)
    obtain ⟨x, body, hlook⟩ := hwf.abs_bound A hA
    obtain ⟨fs, hfs⟩ := exists_backClosures_of_abs_bound hwf ids (fun i hi => habs i (.tail _ hi))
    exact ⟨.lam x body :: fs, .cons ⟨hlook, x, body, rfl⟩ hfs⟩

theorem stepEval_substMany_finalContHLLC (prog_hllc : HLLC.Prog)
    {S_end : EnvState} (hWF : S_end.WF) (fd : FunDecl) (absIds : List AbsId)
    (hret_live : (fd.retTy == .unit) = Bool.true ∨
      ∃ v_ret, S_end.Ω (.var fd.retVar) = some v_ret ∧ v_ret.isBot = Bool.false)
    (habs : ∀ id ∈ absIds, ∃ A ∈ S_end.Ω.abs, A.absId = id) :
    ∃ (hv_ret : HLLC.Val) (backClosures : List HLLC.Val),
      (((fd.retTy == .unit) = Bool.true ∧ hv_ret = .lit .unit) ∨
        ((fd.retTy == .unit) = Bool.false ∧
          ∃ v_ret, S_end.Ω (.var fd.retVar) = some v_ret ∧ v_ret.isBot = Bool.false ∧
            S_end.ρ.lookup? (progVar fd.retVar) = some hv_ret ∧
            EvalValWithPrev S_end.Ω S_end.ρ v_ret (some hv_ret) (some hv_ret))) ∧
      List.Forall₂
        (fun id f => S_end.ρ.lookup? (backVar id) = some f ∧ ∃ x body, f = .lam x body)
        absIds backClosures ∧
      HLLC.StepEval prog_hllc 1 ((finalContHLLC fd absIds).substMany S_end.ρ)
        (.val (finalContVal fd hv_ret backClosures)) := by
  obtain ⟨backClosures, hbacks⟩ := exists_backClosures_of_abs_bound hWF.toRhoWF absIds habs
  have hbacks' : List.Forall₂ (fun id f => S_end.ρ.lookup? (backVar id) = some f) absIds backClosures :=
    List.Forall₂.imp (fun {_ _} h => h.1) hbacks
  cases hu : fd.retTy == .unit
  · rcases hret_live with hu_true | ⟨v_ret, hg, hnb⟩
    · rw [hu] at hu_true; cases hu_true
    · obtain ⟨hv_ret, hlook_ret, hev_ret⟩ := hWF.val_coherent (.var fd.retVar) v_ret hg hnb
      change S_end.ρ.lookup? (progVar fd.retVar) = some hv_ret at hlook_ret
      refine ⟨hv_ret, backClosures, .inr ⟨rfl, v_ret, hg, hnb, hlook_ret, hev_ret⟩, hbacks, ?_⟩
      exact stepEval_substMany_finalContHLLC_of_lookup prog_hllc fd absIds S_end.ρ
        hv_ret backClosures (by simp [hu, hlook_ret]) hbacks'
  · refine ⟨.lit .unit, backClosures, .inl ⟨rfl, rfl⟩, hbacks, ?_⟩
    exact stepEval_substMany_finalContHLLC_of_lookup prog_hllc fd absIds S_end.ρ
      (.lit .unit) backClosures (by simp [hu]) hbacks'

/-! ## 4. `buildCallExpr` & `applyCallSymbolicHLLC` Caller Reduction -/

/-! ### 4a. Call-Site Panic Propagation (Framed & Unframed) -/

@[simp]
theorem HLLC.Expr.applySubst_call (sub : IdSubst) (fn : LeanDev.LLBC.FunName)
    (es : List HLLC.Expr) :
    (HLLC.Expr.call fn es).applySubst sub = .call fn (es.map (HLLC.Expr.applySubst sub)) := by
  simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars, HLLC.Expr.renameVarsList_eq_map]

theorem stepEval_letTuple_abort {prog : HLLC.Prog} {n : Nat} {xs : List Var}
    {e_tup body : HLLC.Expr} {tmpBase : Nat} {ρ : HLLCEnv} {res : HLLC.Result}
    (he : HLLC.StepEval prog (n + 1) (e_tup.substMany ρ) res)
    (habort : res.isAbort) :
    HLLC.StepEval prog (n + 1) ((letTuple xs e_tup body tmpBase).substMany ρ) res := by
  cases xs with
  | nil => dsimp [letTuple]; rw [Expr.substMany_letIn]; exact .letAbort he habort
  | cons x rest =>
    cases rest with
    | nil => dsimp [letTuple]; rw [Expr.substMany_letIn]; exact .letAbort he habort
    | cons y ys => dsimp [letTuple]; rw [Expr.substMany_letIn]; exact .letAbort he habort

theorem stepEval_panic_buildCallExpr_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) (ρ_arg : HLLCEnv)
    (hpanic :
      (∃ m_args, HLLC.StepEvalArgs prog_hllc m_args
        (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg))
        (.inl .panic)) ∨
      (∃ m_args m_body hvs fd_hllc,
        HLLC.StepEvalArgs prog_hllc m_args
          (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg))
          (.inr hvs) ∧
        prog_hllc.findFun? fnName = some fd_hllc ∧
        fd_hllc.params.length = hvs.length ∧
        HLLC.StepEval prog_hllc m_body
          (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) .panic)) :
    ∃ m, HLLC.StepEval prog_hllc (m + 1)
      (((buildCallExpr Ω₀ dest fnName args backVars k).applySubst sub).substMany ρ_arg) .panic := by
  unfold buildCallExpr
  rw [letTuple_applySubst]
  have hcall_eq : (((HLLC.Expr.call fnName (args.map (translateOperand Ω₀))).applySubst sub).substMany ρ_arg) =
      .call fnName (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg)) := by
    simp [List.map_map]
  rcases hpanic with ⟨m_args, hargs⟩ | ⟨m_args, m_body, hvs, fd_hllc, hargs, hfind, hlen, hbody⟩
  · cases m_args with
    | zero => cases hargs
    | succ n_args =>
      refine ⟨n_args, stepEval_letTuple_abort ?_ trivial⟩
      rw [hcall_eq]
      exact .callAbortArgs hargs
  · let N := max m_args m_body
    have hargs' : HLLC.StepEvalArgs prog_hllc (N + 1)
        (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg))
        (.inr hvs) :=
      HLLC.StepEvalArgs.mono_fuel (by omega) hargs nofun
    have hbody' : HLLC.StepEval prog_hllc N
        (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) .panic :=
      HLLC.StepEval.mono_fuel (Nat.le_max_right m_args m_body) hbody nofun
    refine ⟨N, stepEval_letTuple_abort ?_ trivial⟩
    rw [hcall_eq]
    exact .callVal hargs' hfind hlen hbody'

theorem stepEval_panic_buildCallExpr {prog_hllc : HLLC.Prog}
    (Ω₀ : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) (ρ_arg : HLLCEnv)
    (hpanic :
      (∃ m_args, HLLC.StepEvalArgs prog_hllc m_args
        (args.map (fun op => (translateOperand Ω₀ op).substMany ρ_arg)) (.inl .panic)) ∨
      (∃ m_args m_body hvs fd_hllc,
        HLLC.StepEvalArgs prog_hllc m_args
          (args.map (fun op => (translateOperand Ω₀ op).substMany ρ_arg)) (.inr hvs) ∧
        prog_hllc.findFun? fnName = some fd_hllc ∧
        fd_hllc.params.length = hvs.length ∧
        HLLC.StepEval prog_hllc m_body
          (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) .panic)) :
    ∃ m, HLLC.StepEval prog_hllc (m + 1)
      ((buildCallExpr Ω₀ dest fnName args backVars k).substMany ρ_arg) .panic := by
  simpa using stepEval_panic_buildCallExpr_applySubst IdSubst.idSubst Ω₀ dest fnName args
    backVars k ρ_arg (by simpa using hpanic)

/-- Caller environment after saving `translatePlace Ω₀ dest` into `anonVar (sub.unnamed u)`
    when `v_p.isBot = false`. -/
def applyCallSymbolicArgsEnv (sub : IdSubst) (v_p : Val) (u : Unnamed) (hv_p : HLLC.Val)
    (ρ_pre : HLLCEnv) : HLLCEnv :=
  if v_p.isBot then ρ_pre else ρ_pre.set (anonVar (sub.unnamed u)) hv_p

theorem stepEval_panic_applyCallSymbolicHLLC_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    (hpanic :
      (v_p.isBot = Bool.false ∧
        ∃ m_p, HLLC.StepEval prog_hllc m_p
          (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre) .panic) ∨
      (∃ ρ_arg : HLLCEnv,
        ((v_p.isBot = Bool.true ∧ ρ_arg = ρ_pre) ∨
          (v_p.isBot = Bool.false ∧
            ∃ m_p hv_p,
              HLLC.StepEval prog_hllc m_p
                (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre) (.val hv_p) ∧
              ρ_arg = ρ_pre.set (anonVar (sub.unnamed u)) hv_p)) ∧
        ((∃ m_args, HLLC.StepEvalArgs prog_hllc m_args
          (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg))
          (.inl .panic)) ∨
         (∃ m_args m_body hvs fd_hllc,
          HLLC.StepEvalArgs prog_hllc m_args
            (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg))
            (.inr hvs) ∧
          prog_hllc.findFun? fnName = some fd_hllc ∧
          fd_hllc.params.length = hvs.length ∧
          HLLC.StepEval prog_hllc m_body
            (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) .panic)))) :
    ∃ m, HLLC.StepEval prog_hllc (m + 1)
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany
        ρ_pre) .panic := by
  unfold applyCallSymbolicHLLC
  rcases hpanic with ⟨hbot, m_p, hp⟩ | ⟨ρ_arg, hp, hcall_p⟩
  · cases m_p with
    | zero => cases hp
    | succ n_p =>
      simp only [hbot, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.applySubst_letIn,
        IdSubst.applyHLLCVar_anonVar, Expr.substMany_letIn]
      exact ⟨n_p, .letAbort hp trivial⟩
  · obtain ⟨m_c, hc⟩ := stepEval_panic_buildCallExpr_applySubst sub Ω₀ (tmpVar 0) fnName args _ _
      ρ_arg hcall_p
    rcases hp with ⟨hbot, rfl⟩ | ⟨hbot, m_p, hv_p, hp_ev, rfl⟩
    · simp only [hbot, ↓reduceIte]
      exact ⟨m_c, hc⟩
    · simp only [hbot, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.applySubst_letIn,
        IdSubst.applyHLLCVar_anonVar, Expr.substMany_letIn]
      let N := max m_p (m_c + 1)
      have hp' : HLLC.StepEval prog_hllc (N + 1)
          (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre) (.val hv_p) :=
        HLLC.StepEval.mono_fuel (by omega) hp_ev nofun
      refine ⟨N, .letVal hp' ?_⟩
      rw [Expr.subst_substMany_erase]
      exact HLLC.StepEval.mono_fuel (by omega) hc nofun

@[simp] private theorem idSubst_unnamed (u : Unnamed) : IdSubst.idSubst.unnamed u = u := rfl
@[simp] private theorem idSubst_var (x : Var) : IdSubst.idSubst.var x = x := rfl
@[simp] private theorem idSubst_absId (a : AbsId) : IdSubst.idSubst.absId a = a := rfl

theorem stepEval_panic_applyCallSymbolicHLLC {prog_hllc : HLLC.Prog}
    (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    (hpanic :
      (v_p.isBot = Bool.false ∧
        ∃ m_p, HLLC.StepEval prog_hllc m_p ((translatePlace Ω₀ dest).substMany ρ_pre) .panic) ∨
      (∃ ρ_arg : HLLCEnv,
        ((v_p.isBot = Bool.true ∧ ρ_arg = ρ_pre) ∨
          (v_p.isBot = Bool.false ∧
            ∃ m_p hv_p,
              HLLC.StepEval prog_hllc m_p
                ((translatePlace Ω₀ dest).substMany ρ_pre) (.val hv_p) ∧
              ρ_arg = ρ_pre.set (anonVar u) hv_p)) ∧
        ((∃ m_args, HLLC.StepEvalArgs prog_hllc m_args
          (args.map (fun op => (translateOperand Ω₀ op).substMany ρ_arg)) (.inl .panic)) ∨
         (∃ m_args m_body hvs fd_hllc,
          HLLC.StepEvalArgs prog_hllc m_args
            (args.map (fun op => (translateOperand Ω₀ op).substMany ρ_arg)) (.inr hvs) ∧
          prog_hllc.findFun? fnName = some fd_hllc ∧
          fd_hllc.params.length = hvs.length ∧
          HLLC.StepEval prog_hllc m_body
            (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) .panic)))) :
    ∃ m, HLLC.StepEval prog_hllc (m + 1)
      ((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).substMany ρ_pre) .panic := by
  simpa using stepEval_panic_applyCallSymbolicHLLC_applySubst (prog_hllc := prog_hllc)
    IdSubst.idSubst Ω₀ dest fnName args fd As v_out v_p u k ρ_pre (by simpa using hpanic)

/-! ### 4b. Post-Call Environments & Lookup / `NoTmpVars` Characterizations -/

/-- Default trivial backward closures `λ z => default` bound when `hasMut = false`. -/
def defaultBackClosures (As : List RegionAbs) : List HLLC.Val :=
  As.map (fun A => .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))

/-- Post-call backward closures bound to `As.map (backVar ∘ sub.absId ∘ absId)`:
    either the callee-returned `backClosures` (when `hasMut = true`) or `defaultBackClosures As`. -/
def callPostBackClosures (fd : FunDecl) (As : List RegionAbs)
    (backClosures : List HLLC.Val) : List HLLC.Val :=
  if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then backClosures
  else defaultBackClosures As

/-- Caller environment after binding symbolic variables of `(v_out.expandShrLoans As).applySubst sub`
    from `hv_ret`. -/
def applyCallSymbolicSymsEnv (sub : IdSubst) (As : List RegionAbs) (v_out v_p : Val)
    (u : Unnamed) (hv_p hv_ret : HLLC.Val) (ρ_pre : HLLCEnv) : HLLCEnv :=
  bindValSymsEnv ((v_out.expandShrLoans As).applySubst sub) hv_ret
    (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)

/-- Full post-call HLLC environment produced by stepping through `applyCallSymbolicHLLC`
    under `.applySubst sub`. -/
def applyCallSymbolicPostEnv (sub : IdSubst) (dest : Place) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val)
    (ρ_pre : HLLCEnv) : HLLCEnv :=
  let ρ_upd := (applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set
    (progVar (sub.var dest.rootVar)) hv_upd
  ρ_upd.setList
    ((As.map (fun A => backVar (sub.absId A.absId))).zip
      (callPostBackClosures fd As backClosures))

/-- Unframed (`IdSubst.idSubst`) post-call HLLC environment. -/
abbrev applyCallSymbolicPostEnvUnframed := applyCallSymbolicPostEnv IdSubst.idSubst

theorem HLLCEnv.noTmpVars_setList {ρ : HLLCEnv} (hno : ρ.NoTmpVars)
    {bs : List (Var × HLLC.Val)} (hbs : ∀ p ∈ bs, ∀ idx, p.1 ≠ tmpVar idx) :
    (ρ.setList bs).NoTmpVars := by
  induction bs generalizing ρ with
  | nil => exact hno
  | cons p bs ih =>
    exact ih (HLLCEnv.noTmpVars_set hno (hbs p (.head _)) p.2) (fun q hq => hbs q (.tail _ hq))

theorem lookup?_setList_of_forall_ne (ρ : HLLCEnv) {bs : List (Var × HLLC.Val)} {y : Var}
    (hne : ∀ p ∈ bs, p.1 ≠ y) :
    (ρ.setList bs).lookup? y = ρ.lookup? y := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons p bs ih =>
    rcases p with ⟨x, v⟩
    have hxy : y ≠ x := (hne (x, v) (.head _)).symm
    exact (ih _ (fun q hq => hne q (.tail _ hq))).trans (by simp [hxy])

theorem lookup?_setList_forall₂ (ρ : HLLCEnv) {xs : List Var} {vs : List HLLC.Val}
    (hnodup : xs.Nodup) (hlen : xs.length = vs.length) :
    List.Forall₂ (fun x v => (ρ.setList (xs.zip vs)).lookup? x = some v) xs vs := by
  induction xs generalizing ρ vs with
  | nil => cases vs <;> simp at hlen ⊢
  | cons x xs ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnodup
      refine .cons ?_ (ih (ρ.set x v) hnd_xs (Nat.succ.inj hlen))
      dsimp only [List.zip_cons_cons, HLLCEnv.setList]
      rw [lookup?_setList_of_forall_ne _ (fun p hp heq => ?_)]
      · simp
      · exact hx_not (heq ▸ (List.of_mem_zip hp).1)

theorem noTmpVars_applyCallSymbolicPostEnv (sub : IdSubst) (dest : Place) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val)
    {ρ_pre : HLLCEnv} (hno : ρ_pre.NoTmpVars) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).NoTmpVars := by
  have hno_args : (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).NoTmpVars := by
    unfold applyCallSymbolicArgsEnv
    split
    · exact hno
    · exact HLLCEnv.noTmpVars_set hno (anonVar_ne_tmpVar _) hv_p
  have hno_upd : ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set
      (progVar (sub.var dest.rootVar)) hv_upd).NoTmpVars :=
    HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsEnv _ hv_ret hno_args)
      (progVar_ne_tmpVar _) hv_upd
  refine HLLCEnv.noTmpVars_setList hno_upd (fun p hp idx => ?_)
  obtain ⟨A, _, hEq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  exact hEq ▸ backVar_ne_tmpVar _ idx

theorem lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar (sub : IdSubst) (v_p : Val)
    (u : Unnamed) (hv_p : HLLC.Val) (ρ_pre : HLLCEnv) {y : Var}
    (hy : ∀ u', y ≠ anonVar u') :
    (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).lookup? y = ρ_pre.lookup? y := by
  unfold applyCallSymbolicArgsEnv
  split
  · rfl
  · simp [hy (sub.unnamed u)]

theorem lookup?_applyCallSymbolicSymsEnv_of_ne_symVar (sub : IdSubst) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (ρ_pre : HLLCEnv) {y : Var}
    (hy : ∀ σ, y ≠ symVar σ) :
    (applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).lookup? y =
      (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).lookup? y :=
  lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ (fun σ _ => hy σ)

theorem lookup?_applyCallSymbolicPostEnv_of_ne_backVar (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    {y : Var} (hy : ∀ b, y ≠ backVar b) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup? y =
      ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set
        (progVar (sub.var dest.rootVar)) hv_upd).lookup? y := by
  refine lookup?_setList_of_forall_ne _ (fun p hp heq => ?_)
  obtain ⟨A, _, hEq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  exact hy (sub.absId A.absId) (heq.symm.trans hEq.symm)

theorem lookup?_applyCallSymbolicPostEnv_progVar_self (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (progVar (sub.var dest.rootVar)) = some hv_upd := by
  rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ (progVar_ne_backVar _)]
  simp

theorem lookup?_applyCallSymbolicPostEnv_progVar_ne (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    {x : Var} (hne : x ≠ sub.var dest.rootVar) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (progVar x) = ρ_pre.lookup? (progVar x) := by
  have hne' : progVar x ≠ progVar (sub.var dest.rootVar) := mt progVar_inj.mp hne
  rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ (progVar_ne_backVar x)]
  simp only [HLLCEnv.lookup?_set, hne', ↓reduceIte]
  rw [lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _ (progVar_ne_symVar x),
    lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar _ _ _ _ _ (progVar_ne_anonVar x)]

theorem lookup?_applyCallSymbolicPostEnv_anonVar_self (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    (hnbot : v_p.isBot = Bool.false) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (anonVar (sub.unnamed u)) = some hv_p := by
  rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ (anonVar_ne_backVar _)]
  simp only [HLLCEnv.lookup?_set, (progVar_ne_anonVar _ _).symm, ↓reduceIte]
  rw [lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _ (anonVar_ne_symVar _)]
  simp [applyCallSymbolicArgsEnv, hnbot]

theorem lookup?_applyCallSymbolicPostEnv_anonVar_other (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    {u' : Unnamed} (h : v_p.isBot = Bool.true ∨ u' ≠ sub.unnamed u) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (anonVar u') = ρ_pre.lookup? (anonVar u') := by
  rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ (anonVar_ne_backVar u')]
  simp only [HLLCEnv.lookup?_set, (progVar_ne_anonVar _ _).symm, ↓reduceIte]
  rw [lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _ (anonVar_ne_symVar u')]
  unfold applyCallSymbolicArgsEnv
  rcases h with hbot | hne
  · simp [hbot]
  · split
    · rfl
    · have hne' : anonVar u' ≠ anonVar (sub.unnamed u) := mt anonVar_inj.mp hne
      simp [hne']

theorem lookup?_applyCallSymbolicPostEnv_symVar (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) (σ : SymId) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (symVar σ) =
      (applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).lookup? (symVar σ) := by
  rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ (symVar_ne_backVar σ)]
  simp [(progVar_ne_symVar _ σ).symm]

theorem lookup?_applyCallSymbolicPostEnv_symVar_not_mem (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    {σ' : SymId} (hnot : σ' ∉ ((v_out.expandShrLoans As).applySubst sub).allSyms) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (symVar σ') = ρ_pre.lookup? (symVar σ') := by
  rw [lookup?_applyCallSymbolicPostEnv_symVar, applyCallSymbolicSymsEnv,
    lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _
      (fun σ hσ heq => by have hss := symVar_inj.mp heq; exact hnot (hss ▸ hσ)),
    lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar _ _ _ _ _ (fun u' => (anonVar_ne_symVar u' σ').symm)]

theorem lookup?_applyCallSymbolicPostEnv_backVar_not_mem (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    {b : AbsId} (hnot : ∀ A ∈ As, sub.absId A.absId ≠ b) :
    (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (backVar b) = ρ_pre.lookup? (backVar b) := by
  have h1 : (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
      (backVar b) =
      ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set
        (progVar (sub.var dest.rootVar)) hv_upd).lookup? (backVar b) := by
    refine lookup?_setList_of_forall_ne _ (fun p hp heq => ?_)
    obtain ⟨A, hA, hEq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    exact hnot A hA (backVar_inj.mp (hEq.trans heq))
  rw [h1]
  simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar _ b).symm, ↓reduceIte]
  rw [lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _ (fun σ => (symVar_ne_backVar σ b).symm),
    lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar _ _ _ _ _ (fun u' => (anonVar_ne_backVar u' b).symm)]

private theorem forall₂_of_map_left {α β γ : Type} {f : α → β} {R : β → γ → Prop}
    {xs : List α} {ys : List γ} (h : List.Forall₂ R (xs.map f) ys) :
    List.Forall₂ (fun x y => R (f x) y) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih => cases h with | cons hr ht => exact .cons hr (ih ht)

theorem lookup?_applyCallSymbolicPostEnv_backVar_forall₂ (sub : IdSubst) (dest : Place)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    (hnodup : (As.map (fun A => backVar (sub.absId A.absId))).Nodup)
    (hlen : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length) :
    List.Forall₂ (fun A f =>
      (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre).lookup?
        (backVar (sub.absId A.absId)) = some f)
      As (callPostBackClosures fd As backClosures) := by
  refine forall₂_of_map_left (lookup?_setList_forall₂ _ hnodup ?_)
  unfold callPostBackClosures defaultBackClosures
  by_cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows) <;> simp [hm, hlen]

theorem evalVal_applyCallSymbolicPostEnv_expandShrLoans (Ω : State) (sub : IdSubst)
    (dest : Place) (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (hv_p hv_ret hv_upd : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv)
    (hexact : ValBindExact ((v_out.expandShrLoans As).applySubst sub) hv_ret)
    (hnodup : (((v_out.expandShrLoans As).applySubst sub).allSyms).Nodup) :
    EvalVal Ω (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre)
      ((v_out.expandShrLoans As).applySubst sub) (some hv_ret) :=
  hexact.congr_evalVal
    (hexact.evalVal_bindValSymsEnv Ω (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre) hnodup)
    (fun σ _ => lookup?_applyCallSymbolicPostEnv_symVar _ _ _ _ _ _ _ _ _ _ _ _ σ)

/-! ### 4c. `buildCallExpr` & Default Backward-Closure Unpacking Reductions -/

theorem lookup?_bindValSymsEnv_congr (v : Val) (hv : HLLC.Val) {ρ₀ ρ₁ : HLLCEnv} {y : Var}
    (hy : ρ₀.lookup? y = ρ₁.lookup? y) :
    (bindValSymsEnv v hv ρ₀).lookup? y = (bindValSymsEnv v hv ρ₁).lookup? y := by
  induction v generalizing hv ρ₀ ρ₁ with
  | sym σ _ =>
    dsimp [bindValSymsEnv]
    simp only [HLLCEnv.lookup?_set]
    split
    · rfl
    · exact hy
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact ih₁ hv₁ (ih₀ hv₀ hy)
    | _ => simp only [bindValSymsEnv]; exact ih₁ _ (ih₀ _ hy)
  | left v _ ih =>
    cases hv with
    | inl hv₀ => exact ih hv₀ hy
    | _ => exact ih _ hy
  | right v _ ih =>
    cases hv with
    | inr hv₁ => exact ih hv₁ hy
    | _ => exact ih _ hy
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv hy
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hy

theorem evalEquiv_substMany_buildCallExpr_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) (ρ_arg : HLLCEnv)
    {m_args m_body : Nat} {hvs vs_back : List HLLC.Val} {fd_hllc : HLLC.FunDecl} {hv_ret : HLLC.Val}
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (mkTupleVal (hv_ret :: vs_back))))
    (hlen_back : backVars.length = vs_back.length)
    (hdest_notmp : ∀ j, 1 ≤ j → dest ≠ tmpVar j)
    (hbacks_notmp : ∀ x ∈ backVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false) :
    EvalEquiv prog_hllc
      (((buildCallExpr Ω₀ dest fnName args backVars k).applySubst sub).substMany ρ_arg)
      ((k.applySubst sub).substMany
        ((ρ_arg.set (sub.applyHLLCVar dest) hv_ret).setList
          ((backVars.map sub.applyHLLCVar).zip vs_back))) := by
  unfold buildCallExpr
  rw [letTuple_applySubst]
  have hcall_eq : (((HLLC.Expr.call fnName (args.map (translateOperand Ω₀))).applySubst sub).substMany ρ_arg) =
      .call fnName (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg)) := by
    simp [List.map_map]
  let N := max m_args m_body
  have hcall_ev : HLLC.StepEval prog_hllc (N + 1)
      (((HLLC.Expr.call fnName (args.map (translateOperand Ω₀))).applySubst sub).substMany ρ_arg)
      (.val (mkTupleVal (hv_ret :: vs_back))) := by
    rw [hcall_eq]
    exact .callVal
      (HLLC.StepEvalArgs.mono_fuel (by omega) hargs nofun)
      hfind hlen_params
      (HLLC.StepEval.mono_fuel (Nat.le_max_right m_args m_body) hbody nofun)
  have htup := EvalEquiv.substMany_letTuple
    ((dest :: backVars).map sub.applyHLLCVar) (hv_ret :: vs_back)
    (body := k.applySubst sub) (ρ := ρ_arg) (tmpBase := 1)
    hcall_ev (by simp [hlen_back])
    (fun x hx j hj heq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hy_tmp := (IdSubst.applyHLLCVar_eq_tmpVar_iff sub y j).mp heq
      rcases List.mem_cons.mp hy with rfl | hyb
      · exact hdest_notmp j hj hy_tmp
      · exact hbacks_notmp y hyb j hj hy_tmp)
    (fun j hj => (hasVar_tmpVar_applySubst sub k j).trans (hk_notmp j hj))
  simpa [HLLCEnv.setList] using htup

theorem evalEquiv_substMany_buildCallExpr {prog_hllc : HLLC.Prog}
    (Ω₀ : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) (ρ_arg : HLLCEnv)
    {m_args m_body : Nat} {hvs vs_back : List HLLC.Val} {fd_hllc : HLLC.FunDecl} {hv_ret : HLLC.Val}
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op => (translateOperand Ω₀ op).substMany ρ_arg)) (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (mkTupleVal (hv_ret :: vs_back))))
    (hlen_back : backVars.length = vs_back.length)
    (hdest_notmp : ∀ j, 1 ≤ j → dest ≠ tmpVar j)
    (hbacks_notmp : ∀ x ∈ backVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false) :
    EvalEquiv prog_hllc
      ((buildCallExpr Ω₀ dest fnName args backVars k).substMany ρ_arg)
      (k.substMany ((ρ_arg.set dest hv_ret).setList (backVars.zip vs_back))) := by
  have h := evalEquiv_substMany_buildCallExpr_applySubst IdSubst.idSubst Ω₀ dest fnName args
    backVars k ρ_arg (by simpa using hargs) hfind hlen_params hbody hlen_back
    hdest_notmp hbacks_notmp hk_notmp
  have hid : ∀ xs : List Var, xs.map IdSubst.idSubst.applyHLLCVar = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [IdSubst.applyHLLCVar_idSubst, ih]
  simpa [IdSubst.applyHLLCVar_idSubst, hid backVars] using h

theorem evalEquiv_substMany_foldr_defaultBackClosures_applySubst (prog_hllc : HLLC.Prog)
    (sub : IdSubst) (As : List RegionAbs) (k : HLLC.Expr) (ρ : HLLCEnv) :
    EvalEquiv prog_hllc
      (((As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k).applySubst sub).substMany ρ)
      ((k.applySubst sub).substMany
        (ρ.setList ((As.map (fun A => backVar (sub.absId A.absId))).zip (defaultBackClosures As)))) := by
  induction As generalizing ρ with
  | nil =>
    simp only [List.foldr_nil, defaultBackClosures, List.map_nil, List.zip_nil_right, HLLCEnv.setList]
    exact EvalEquiv.refl _ _
  | cons A As ih =>
    let vA : HLLC.Val := .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))
    have hvA : (HLLC.Expr.val vA).applySubst sub = .val vA :=
      congrArg (fun v => HLLC.Expr.val (.lam (tmpVar 0) (.val v)))
        (defaultValOfHLLCTy_applySubst sub (mkTupleTy A.borrowMutTys))
    dsimp only [List.foldr_cons, defaultBackClosures, List.map_cons, List.zip_cons_cons, HLLCEnv.setList]
    rw [HLLC.Expr.applySubst_letIn, IdSubst.applyHLLCVar_backVar, hvA]
    exact (EvalEquiv.substMany_letIn_of_stepEval_val
      (by rw [Expr.substMany_val]; exact .val 0 vA)).trans
      (ih (ρ.set (backVar (sub.absId A.absId)) vA))

/-! ### 4d. Full `applyCallSymbolicHLLC` `EvalEquiv` & `translatePlaceUpdate` Panic Propagation -/

private theorem hasVar_tmpVar_succ_foldr_defaultBackClosures (As : List RegionAbs)
    {k : HLLC.Expr} {idx : Nat} (hk : k.hasVar (tmpVar idx) = Bool.false) :
    (As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
      (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k).hasVar
        (tmpVar idx) = Bool.false := by
  induction As with
  | nil => exact hk
  | cons A As ih => simp [HLLC.Expr.hasVar, ih]

private def applyCallSymbolicTupEnv (sub : IdSubst) (fd : FunDecl) (As : List RegionAbs)
    (v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (backClosures : List HLLC.Val)
    (ρ_pre : HLLCEnv) : HLLCEnv :=
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
  let vs_back := if hasMut then backClosures else []
  ((applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).set (tmpVar 0) hv_ret).setList
    ((backVars.map sub.applyHLLCVar).zip vs_back)

private def applyCallSymbolicMidEnv (sub : IdSubst) (fd : FunDecl) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (backClosures : List HLLC.Val)
    (ρ_pre : HLLCEnv) : HLLCEnv :=
  bindValSymsEnv ((v_out.expandShrLoans As).applySubst sub) hv_ret
    (applyCallSymbolicTupEnv sub fd As v_p u hv_p hv_ret backClosures ρ_pre)

private theorem lookup?_applyCallSymbolicTupEnv_of_ne_backVar (sub : IdSubst) (fd : FunDecl)
    (As : List RegionAbs) (v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val)
    (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) {y : Var} (hy : ∀ b, y ≠ backVar b) :
    (applyCallSymbolicTupEnv sub fd As v_p u hv_p hv_ret backClosures ρ_pre).lookup? y =
      ((applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).set (tmpVar 0) hv_ret).lookup? y := by
  refine lookup?_setList_of_forall_ne _ (fun p hp heq => ?_)
  obtain ⟨z, hz, hEq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  by_cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [hm, ↓reduceIte, List.mem_map] at hz
    obtain ⟨A, _, rfl⟩ := hz
    exact hy (sub.absId A.absId) ((IdSubst.applyHLLCVar_backVar sub A.absId ▸ hEq).trans heq).symm
  · simp [hm] at hz

private theorem substMany_translatePlaceUpdate_applyCallSymbolicMidEnv (sub : IdSubst)
    (Ω₀ : State) (dest : Place) (fd : FunDecl) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (backClosures : List HLLC.Val)
    (ρ_pre : HLLCEnv) :
    (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
        (applyCallSymbolicMidEnv sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre)) =
      (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
        ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set (tmpVar 0) hv_ret)) := by
  refine substMany_translatePlaceUpdate_applySubst_eq_of_eq sub Ω₀ dest ?_ (fun q => ?_)
  · change HLLC.Expr.substMany (.var (tmpVar 0)) _ = HLLC.Expr.substMany (.var (tmpVar 0)) _
    have hl : (applyCallSymbolicMidEnv sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre).lookup?
        (tmpVar 0) = some hv_ret := by
      rw [applyCallSymbolicMidEnv,
        lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _
          (fun σ _ => (symVar_ne_tmpVar σ 0).symm),
        lookup?_applyCallSymbolicTupEnv_of_ne_backVar _ _ _ _ _ _ _ _ _
          (fun b => (backVar_ne_tmpVar b 0).symm)]
      simp
    rw [Expr.substMany_var_of_lookup?_some hl,
      Expr.substMany_var_of_lookup?_some (hv := hv_ret) (by simp)]
  · refine Expr.substMany_congr_lookup (fun y hy => ?_)
    have hy_notmp : ∀ idx, y ≠ tmpVar idx := fun idx h => by
      subst h
      rw [(hasVar_tmpVar_applySubst sub (translatePlace Ω₀ q) idx).trans
        (hasVar_tmpVar_translatePlace Ω₀ q idx)] at hy
      cases hy
    have hy_noback : ∀ b, y ≠ backVar b := fun b h => by
      subst h; rw [hasVar_backVar_translatePlace_applySubst sub Ω₀ q b] at hy; cases hy
    simp only [HLLCEnv.lookup?_set, hy_notmp 0, ↓reduceIte]
    refine lookup?_bindValSymsEnv_congr _ hv_ret ?_
    rw [lookup?_applyCallSymbolicTupEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ hy_noback]
    simp [hy_notmp 0]

private theorem evalEquiv_substMany_applyCallSymbolicHLLC_to_letUpd_applySubst
    {prog_hllc : HLLC.Prog} (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k : HLLC.Expr) (ρ_pre : HLLCEnv)
    {m_p m_args m_body : Nat} {hv_p hv_ret : HLLC.Val} {hvs backClosures : List HLLC.Val}
    {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false →
      HLLC.StepEval prog_hllc m_p (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre)
        (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op =>
        ((translateOperand Ω₀ op).applySubst sub).substMany
          (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hshape_out : ValLiveAgree ((v_out.expandShrLoans As).applySubst sub) hv_ret hv_ret) :
    let k_backs := if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then k
      else As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
    EvalEquiv prog_hllc
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany
        ρ_pre)
      ((HLLC.Expr.letIn (progVar (sub.var dest.rootVar))
        ((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub)
        (k_backs.applySubst sub)).substMany
        (applyCallSymbolicMidEnv sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre)) := by
  intro k_backs
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
  let vs_back := if hasMut then backClosures else []
  let k_let := HLLC.Expr.letIn (progVar dest.rootVar)
    (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs
  let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0)) k_let
  let k_call := buildCallExpr Ω₀ (tmpVar 0) fnName args backVars k_upd
  have h1 : EvalEquiv prog_hllc
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany
        ρ_pre)
      ((k_call.applySubst sub).substMany (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)) := by
    unfold applyCallSymbolicHLLC applyCallSymbolicArgsEnv
    cases hbot : v_p.isBot
    · simp only [Bool.false_eq_true, ↓reduceIte, HLLC.Expr.applySubst_letIn,
        IdSubst.applyHLLCVar_anonVar]
      exact EvalEquiv.substMany_letIn_of_stepEval_val (hp hbot)
    · simp only [↓reduceIte]; exact EvalEquiv.refl _ _
  have hk_upd_notmp : ∀ j, 1 ≤ j → k_upd.hasVar (tmpVar j) = Bool.false := by
    intro j hj
    have hv0 : (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar j) = Bool.false :=
      beq_false_of_ne (mt tmpVar_inj.mp (by omega))
    have hkb : k_backs.hasVar (tmpVar j) = Bool.false := by
      dsimp only [k_backs]
      split
      · exact hk_notmp j hj
      · exact hasVar_tmpVar_succ_foldr_defaultBackClosures As (hk_notmp j hj)
    have hkl : k_let.hasVar (tmpVar j) = Bool.false := by
      simp [k_let, HLLC.Expr.hasVar, hkb, hasVar_tmpVar_translatePlaceUpdate Ω₀ dest hv0]
    exact hasVar_tmpVar_succ_bindValSyms _ hj hv0 hkl
  have h2 : EvalEquiv prog_hllc
      ((k_call.applySubst sub).substMany (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre))
      ((k_upd.applySubst sub).substMany
        (applyCallSymbolicTupEnv sub fd As v_p u hv_p hv_ret backClosures ρ_pre)) := by
    have hcall := evalEquiv_substMany_buildCallExpr_applySubst sub Ω₀ (tmpVar 0) fnName args
      backVars k_upd (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre) hargs hfind hlen_params
      (vs_back := vs_back) (hv_ret := hv_ret) hbody
      (by by_cases hm : hasMut <;> simp [backVars, vs_back, hm, hasMut, hlen_backs])
      (fun j hj => mt tmpVar_inj.mp (by omega))
      (fun x hx j _ => by
        by_cases hm : hasMut
        · simp only [backVars, hm, ↓reduceIte, List.mem_map] at hx
          obtain ⟨A, _, rfl⟩ := hx; exact backVar_ne_tmpVar A.absId j
        · simp [backVars, hm] at hx)
      hk_upd_notmp
    simpa [applyCallSymbolicTupEnv, IdSubst.applyHLLCVar_tmpVar, hasMut, backVars, vs_back] using hcall
  have hvar0 : (HLLC.Expr.var (tmpVar 0)).applySubst sub = .var (tmpVar 0) := rfl
  have hltup : (applyCallSymbolicTupEnv sub fd As v_p u hv_p hv_ret backClosures ρ_pre).lookup?
      (tmpVar 0) = some hv_ret := by
    rw [lookup?_applyCallSymbolicTupEnv_of_ne_backVar _ _ _ _ _ _ _ _ _
      (fun b => (backVar_ne_tmpVar b 0).symm)]
    simp
  have h3 : EvalEquiv prog_hllc
      ((k_upd.applySubst sub).substMany
        (applyCallSymbolicTupEnv sub fd As v_p u hv_p hv_ret backClosures ρ_pre))
      ((k_let.applySubst sub).substMany
        (applyCallSymbolicMidEnv sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre)) := by
    dsimp only [k_upd, applyCallSymbolicMidEnv]
    rw [bindValSyms_applySubst, hvar0]
    exact EvalEquiv.substMany_bindValSyms
      (by rw [Expr.substMany_var_of_lookup?_some hltup]; exact .val 0 hv_ret)
      hshape_out
      (fun σ _ => beq_false_of_ne (symVar_ne_tmpVar σ 0).symm)
  have hklet_eq : k_let.applySubst sub =
      HLLC.Expr.letIn (progVar (sub.var dest.rootVar))
        ((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub)
        (k_backs.applySubst sub) := by
    simp [k_let]
  rw [← hklet_eq]
  exact (h1.trans h2).trans h3

theorem stepEval_panic_applyCallSymbolicHLLC_of_placeUpdate_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    {m_p m_args m_body m_upd : Nat} {hv_p hv_ret : HLLC.Val} {hvs backClosures : List HLLC.Val}
    {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false →
      HLLC.StepEval prog_hllc m_p (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre)
        (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op =>
        ((translateOperand Ω₀ op).applySubst sub).substMany
          (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hshape_out : ValLiveAgree ((v_out.expandShrLoans As).applySubst sub) hv_ret hv_ret)
    (hupd_panic : HLLC.StepEval prog_hllc m_upd
      (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
        ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set (tmpVar 0) hv_ret))
      .panic) :
    ∃ m, HLLC.StepEval prog_hllc (m + 1)
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany
        ρ_pre) .panic := by
  have heq := evalEquiv_substMany_applyCallSymbolicHLLC_to_letUpd_applySubst sub Ω₀ dest fnName
    args fd As v_out v_p u k ρ_pre hp hargs hfind hlen_params hbody hlen_backs hk_notmp hshape_out
  rw [← substMany_translatePlaceUpdate_applyCallSymbolicMidEnv sub Ω₀ dest fd As v_out v_p u
    hv_p hv_ret backClosures ρ_pre] at hupd_panic
  cases m_upd with
  | zero => cases hupd_panic
  | succ n_upd =>
    obtain ⟨m₁, res₁, hp₁, hrel⟩ := heq.2 (n_upd + 1) .panic nofun
      (by rw [Expr.substMany_letIn]; exact .letAbort hupd_panic trivial)
    cases hrel
    cases m₁ with
    | zero => cases hp₁
    | succ n₁ => exact ⟨n₁, hp₁⟩

theorem stepEval_panic_applyCallSymbolicHLLC_of_placeUpdate {prog_hllc : HLLC.Prog}
    (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    {m_p m_args m_body m_upd : Nat} {hv_p hv_ret : HLLC.Val} {hvs backClosures : List HLLC.Val}
    {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false →
      HLLC.StepEval prog_hllc m_p ((translatePlace Ω₀ dest).substMany ρ_pre) (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op =>
        (translateOperand Ω₀ op).substMany (if v_p.isBot then ρ_pre else ρ_pre.set (anonVar u) hv_p)))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hshape_out : ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret)
    (hupd_panic : HLLC.StepEval prog_hllc m_upd
      ((translatePlaceUpdate Ω₀ dest (.val hv_ret)).substMany
        (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
          (if v_p.isBot then ρ_pre else ρ_pre.set (anonVar u) hv_p)))
      .panic) :
    ∃ m, HLLC.StepEval prog_hllc (m + 1)
      ((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).substMany ρ_pre) .panic := by
  rw [← substMany_set_tmpVar_translatePlaceUpdate Ω₀ dest hv_ret] at hupd_panic
  simpa using stepEval_panic_applyCallSymbolicHLLC_of_placeUpdate_applySubst IdSubst.idSubst Ω₀ dest
    fnName args fd As v_out v_p u k ρ_pre
    (by simpa using hp)
    (by simpa [applyCallSymbolicArgsEnv] using hargs)
    hfind hlen_params hbody hlen_backs hk_notmp
    (by simpa using hshape_out)
    (by simpa [applyCallSymbolicSymsEnv, applyCallSymbolicArgsEnv] using hupd_panic)

theorem evalEquiv_substMany_applyCallSymbolicHLLC_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    {m_p m_args m_body m_upd : Nat} {hv_p hv_ret hv_upd : HLLC.Val}
    {hvs backClosures : List HLLC.Val} {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false →
      HLLC.StepEval prog_hllc m_p (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre)
        (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op =>
        ((translateOperand Ω₀ op).applySubst sub).substMany
          (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length)
    (hk_notmp : ExprNoTmpVars k)
    (hshape_out : ValLiveAgree ((v_out.expandShrLoans As).applySubst sub) hv_ret hv_ret)
    (hupd : HLLC.StepEval prog_hllc m_upd
      (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
        ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set (tmpVar 0) hv_ret))
      (.val hv_upd)) :
    EvalEquiv prog_hllc
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany
        ρ_pre)
      ((k.applySubst sub).substMany
        (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre)) := by
  have heq := evalEquiv_substMany_applyCallSymbolicHLLC_to_letUpd_applySubst sub Ω₀ dest fnName
    args fd As v_out v_p u k ρ_pre hp hargs hfind hlen_params hbody hlen_backs
    (fun j _ => hk_notmp j) hshape_out
  rw [← substMany_translatePlaceUpdate_applyCallSymbolicMidEnv sub Ω₀ dest fd As v_out v_p u
    hv_p hv_ret backClosures ρ_pre] at hupd
  refine (heq.trans (EvalEquiv.substMany_letIn_of_stepEval_val hupd)).trans ?_
  cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (evalEquiv_substMany_foldr_defaultBackClosures_applySubst prog_hllc sub As k _).trans ?_
    have hcongr : (k.applySubst sub).substMany
          ((((applyCallSymbolicMidEnv sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre).set
            (progVar (sub.var dest.rootVar)) hv_upd)).setList
            ((As.map (fun A => backVar (sub.absId A.absId))).zip (defaultBackClosures As))) =
        (k.applySubst sub).substMany
          (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre) := by
      unfold applyCallSymbolicPostEnv callPostBackClosures
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      refine Expr.substMany_congr_lookup (fun y hy => HLLCEnv.lookup?_setList_congr ?_)
      have hy0 : y ≠ tmpVar 0 := fun h => by
        subst h; rw [(hasVar_tmpVar_applySubst sub k 0).trans (hk_notmp 0)] at hy; cases hy
      simp only [HLLCEnv.lookup?_set]
      split
      · rfl
      · refine lookup?_bindValSymsEnv_congr _ hv_ret ?_
        simp [applyCallSymbolicTupEnv, hm, HLLCEnv.setList, hy0]
    exact hcongr ▸ EvalEquiv.refl _ _
  · simp only [↓reduceIte]
    have hcongr : (k.applySubst sub).substMany
          ((applyCallSymbolicMidEnv sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre).set
            (progVar (sub.var dest.rootVar)) hv_upd) =
        (k.applySubst sub).substMany
          (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre) := by
      refine Expr.substMany_congr_lookup (fun y hy => ?_)
      have hy0 : y ≠ tmpVar 0 := fun h => by
        subst h; rw [(hasVar_tmpVar_applySubst sub k 0).trans (hk_notmp 0)] at hy; cases hy
      by_cases hb : ∃ b, y = backVar b
      · rcases hb with ⟨b, rfl⟩
        simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar _ b).symm, ↓reduceIte]
        rw [applyCallSymbolicMidEnv,
          lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _
            (fun σ _ => (symVar_ne_backVar σ b).symm)]
        unfold applyCallSymbolicTupEnv applyCallSymbolicPostEnv callPostBackClosures
        simp only [hm, ↓reduceIte, List.map_map]
        have hmap : (backVar ∘ fun A : RegionAbs => A.absId) = fun A => backVar A.absId := rfl
        have hsub : (sub.applyHLLCVar ∘ fun A : RegionAbs => backVar A.absId) =
            fun A => backVar (sub.absId A.absId) := by
          funext A; exact IdSubst.applyHLLCVar_backVar sub A.absId
        rw [hsub]
        refine HLLCEnv.lookup?_setList_congr ?_
        simp only [HLLCEnv.lookup?_set, (backVar_ne_tmpVar b 0), (progVar_ne_backVar _ b).symm, ↓reduceIte]
        exact (lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _
          (fun σ => (symVar_ne_backVar σ b).symm)).symm
      · have hnb : ∀ b, y ≠ backVar b := fun b h => hb ⟨b, h⟩
        rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ hnb]
        simp only [HLLCEnv.lookup?_set]
        split
        · rfl
        · refine lookup?_bindValSymsEnv_congr _ hv_ret ?_
          rw [lookup?_applyCallSymbolicTupEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ hnb]
          simp [hy0]
    exact hcongr ▸ EvalEquiv.refl _ _

theorem evalEquiv_substMany_applyCallSymbolicHLLC_of_val_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    {m_p m_args m_body m_upd : Nat} {hv_p hv_ret hv_upd : HLLC.Val}
    {hvs backClosures : List HLLC.Val} {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false →
      HLLC.StepEval prog_hllc m_p (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre)
        (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op =>
        ((translateOperand Ω₀ op).applySubst sub).substMany
          (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length)
    (hk_notmp : ExprNoTmpVars k)
    (hshape_out : ValLiveAgree ((v_out.expandShrLoans As).applySubst sub) hv_ret hv_ret)
    (hhv_ret : hv_ret.applySubst sub = hv_ret)
    (hupd : HLLC.StepEval prog_hllc m_upd
      (((translatePlaceUpdate Ω₀ dest (.val hv_ret)).applySubst sub).substMany
        (applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre))
      (.val hv_upd)) :
    EvalEquiv prog_hllc
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany
        ρ_pre)
      ((k.applySubst sub).substMany
        (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre)) := by
  rw [← substMany_set_tmpVar_translatePlaceUpdate_applySubst sub Ω₀ dest _ hhv_ret] at hupd
  exact evalEquiv_substMany_applyCallSymbolicHLLC_applySubst sub Ω₀ dest fnName args fd As
    v_out v_p u k ρ_pre hp hargs hfind hlen_params hbody hlen_backs hk_notmp hshape_out hupd

theorem evalEquiv_substMany_applyCallSymbolicHLLC {prog_hllc : HLLC.Prog}
    (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (ρ_pre : HLLCEnv)
    {m_p m_args m_body m_upd : Nat} {hv_p hv_ret hv_upd : HLLC.Val}
    {hvs backClosures : List HLLC.Val} {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false →
      HLLC.StepEval prog_hllc m_p ((translatePlace Ω₀ dest).substMany ρ_pre) (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op =>
        (translateOperand Ω₀ op).substMany (if v_p.isBot then ρ_pre else ρ_pre.set (anonVar u) hv_p)))
      (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      As.length = backClosures.length)
    (hk_notmp : ExprNoTmpVars k)
    (hshape_out : ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret)
    (hupd : HLLC.StepEval prog_hllc m_upd
      ((translatePlaceUpdate Ω₀ dest (.val hv_ret)).substMany
        (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
          (if v_p.isBot then ρ_pre else ρ_pre.set (anonVar u) hv_p)))
      (.val hv_upd)) :
    EvalEquiv prog_hllc
      ((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).substMany ρ_pre)
      (k.substMany
        (applyCallSymbolicPostEnvUnframed dest fd As v_out v_p u hv_p hv_ret hv_upd
          backClosures ρ_pre)) := by
  simpa [applyCallSymbolicPostEnvUnframed] using
    evalEquiv_substMany_applyCallSymbolicHLLC_of_val_applySubst IdSubst.idSubst Ω₀ dest fnName
      args fd As v_out v_p u k ρ_pre
      (by simpa using hp)
      (by simpa [applyCallSymbolicArgsEnv] using hargs)
      hfind hlen_params hbody hlen_backs hk_notmp
      (by simpa using hshape_out)
      (HLLC.Val.applySubst_idSubst hv_ret)
      (by simpa [applyCallSymbolicSymsEnv, applyCallSymbolicArgsEnv] using hupd)

end LeanDev.LLBCSharp
