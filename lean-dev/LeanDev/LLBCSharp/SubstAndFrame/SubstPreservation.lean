import LeanDev.LLBCSharp.SubstAndFrame.IdSubst
import LeanDev.LLBCSharp.StateWF.Semantics

/-!
# Lemmas D.1 & D.2 — Preservation of `StateRel`, Reorganization, and Evaluation under `IdSubst`
-/

namespace LeanDev.LLBCSharp

/-! ## Part 2: Lemmas D.1 & D.2 — Preservation of `StateRel`, Reorganization, and Evaluation under `IdSubst` -/

theorem Hole.applySubst_ne_id (sub : IdSubst) {h : Hole} (hne : ∀ id, h ≠ .id id) :
    ∀ id', h.applySubst sub ≠ .id id' := by
  intro id' heq
  cases h with
  | id i => exact hne i rfl
  | abs _ _ | step _ _ => cases heq

theorem flatMap_vals_map_applySubst (sub : IdSubst) (As : List RegionAbs) :
    (As.map (RegionAbs.applySubst sub)).flatMap RegionAbs.vals =
      (As.flatMap RegionAbs.vals).map (Val.applySubst sub) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp [List.map_append, ih]

theorem ToAbs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ToAbs (v.applySubst sub) (As.map (RegionAbs.applySubst sub)) := by
  induction h with
  | empty hplain =>
    exact ToAbs.empty (by simpa using hplain)
  | plain absId regions hplain =>
    exact ToAbs.plain (sub.absId absId) regions (by simpa using hplain)
  | sumLeft _ ih =>
    exact ToAbs.sumLeft ih
  | sumRight _ ih =>
    exact ToAbs.sumRight ih
  | pair _ _ hdisj ih_l ih_r =>
    rw [List.map_append]
    refine ToAbs.pair ih_l ih_r ?_
    intro id' hid_l hid_r
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hid_l hid_r
    obtain ⟨A_l, hA_l, rfl⟩ := hid_l
    obtain ⟨A_r, hA_r, heq⟩ := hid_r
    have hEqId : A_l.absId = A_r.absId := hinj.absId heq.symm
    exact hdisj A_l.absId (List.mem_map_of_mem hA_l) (hEqId ▸ List.mem_map_of_mem hA_r)
  | sharedBorrow absId regions ℓ τ =>
    exact ToAbs.sharedBorrow (sub.absId absId) regions (sub.loan ℓ) τ
  | sharedLoan absId regions ℓ v₀ =>
    exact ToAbs.sharedLoan (sub.absId absId) regions (sub.loan ℓ) (v₀.applySubst sub)
  | mutLoan absId regions ℓ τ =>
    exact ToAbs.mutLoan (sub.absId absId) regions (sub.loan ℓ) τ
  | @mutBorrow ℓ v₀ As₀ absId regions τ hnoBorBot _ hnotMem hsize hty ih =>
    simp only [List.map_cons, List.map_nil, Val.applySubst, RegionAbs.applySubst,
      ← flatMap_vals_map_applySubst]
    refine ToAbs.mutBorrow (sub.absId absId) regions (by simpa using hnoBorBot) ih ?_
      (by simpa using hsize) (by simp [hty])
    intro hmem
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hmem
    obtain ⟨A, hA, heq⟩ := hmem
    exact hnotMem (hinj.absId heq ▸ List.mem_map_of_mem hA)

theorem MergeAbs.applySubst (sub : IdSubst)
    {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) :
    MergeAbs (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub) := by
  induction h with
  | union A₀ A₁ absId =>
    have hmerge := MergeAbs.union (A₀.applySubst sub) (A₁.applySubst sub) (sub.absId absId)
    simpa [RegionAbs.applySubst, List.map_append] using hmerge
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hvals₀' : (A₀.applySubst sub).vals =
        pre₀.map (Val.applySubst sub) ++ [.loanMut (sub.loan ℓ) τ] ++ suf₀.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₀, List.map_append, Val.applySubst]
    have hvals₁' : (A₁.applySubst sub).vals =
        pre₁.map (Val.applySubst sub) ++ [.borrowMut (sub.loan ℓ) (.ignored τ)] ++ suf₁.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₁, List.map_append, Val.applySubst]
    refine MergeAbs.mutCancel hvals₀' hvals₁' ?_
    simpa [RegionAbs.applySubst, List.map_append] using ih
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hloan' : .loanShr (sub.loan ℓ) (v.applySubst sub) ∈ (A₀.applySubst sub).vals := by
      simp only [RegionAbs.applySubst_vals, List.mem_map]
      exact ⟨.loanShr ℓ v, hloan, rfl⟩
    have hvals₁' : (A₁.applySubst sub).vals =
        pre₁.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ] ++ suf₁.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₁, List.map_append, Val.applySubst]
    refine MergeAbs.sharedCancel hloan' hvals₁' ?_
    simpa [RegionAbs.applySubst, List.map_append] using ih

@[simp] theorem HLLC.Val.applySubst_lit (sub : IdSubst) (l : LLBC.Lit) :
    (HLLC.Val.lit l).applySubst sub = .lit l := rfl
@[simp] theorem HLLC.Val.applySubst_pair (sub : IdSubst) (v₀ v₁ : HLLC.Val) :
    (HLLC.Val.pair v₀ v₁).applySubst sub = .pair (v₀.applySubst sub) (v₁.applySubst sub) := rfl
@[simp] theorem HLLC.Val.applySubst_inl (sub : IdSubst) (v : HLLC.Val) :
    (HLLC.Val.inl v).applySubst sub = .inl (v.applySubst sub) := rfl
@[simp] theorem HLLC.Val.applySubst_inr (sub : IdSubst) (v : HLLC.Val) :
    (HLLC.Val.inr v).applySubst sub = .inr (v.applySubst sub) := rfl
@[simp] theorem HLLC.Val.applySubst_lam (sub : IdSubst) (x : Var) (b : HLLC.Expr) :
    (HLLC.Val.lam x b).applySubst sub = .lam (sub.applyHLLCVar x) (b.applySubst sub) := rfl

@[simp] theorem HLLC.Expr.applySubst_val (sub : IdSubst) (v : HLLC.Val) :
    (HLLC.Expr.val v).applySubst sub = .val (v.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_var (sub : IdSubst) (x : Var) :
    (HLLC.Expr.var x).applySubst sub = .var (sub.applyHLLCVar x) := rfl
@[simp] theorem HLLC.Expr.applySubst_pair (sub : IdSubst) (e₀ e₁ : HLLC.Expr) :
    (HLLC.Expr.pair e₀ e₁).applySubst sub = .pair (e₀.applySubst sub) (e₁.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_fst (sub : IdSubst) (e : HLLC.Expr) :
    (HLLC.Expr.fst e).applySubst sub = .fst (e.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_snd (sub : IdSubst) (e : HLLC.Expr) :
    (HLLC.Expr.snd e).applySubst sub = .snd (e.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_inl (sub : IdSubst) (e : HLLC.Expr) :
    (HLLC.Expr.inl e).applySubst sub = .inl (e.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_inr (sub : IdSubst) (e : HLLC.Expr) :
    (HLLC.Expr.inr e).applySubst sub = .inr (e.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_matchSum (sub : IdSubst) (e : HLLC.Expr) (x₀ : Var) (e₀ : HLLC.Expr) (x₁ : Var) (e₁ : HLLC.Expr) :
    (HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).applySubst sub =
      .matchSum (e.applySubst sub) (sub.applyHLLCVar x₀) (e₀.applySubst sub) (sub.applyHLLCVar x₁) (e₁.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_lam (sub : IdSubst) (x : Var) (b : HLLC.Expr) :
    (HLLC.Expr.lam x b).applySubst sub = .lam (sub.applyHLLCVar x) (b.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_app (sub : IdSubst) (e₀ e₁ : HLLC.Expr) :
    (HLLC.Expr.app e₀ e₁).applySubst sub = .app (e₀.applySubst sub) (e₁.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_letIn (sub : IdSubst) (x : Var) (e₀ e₁ : HLLC.Expr) :
    (HLLC.Expr.letIn x e₀ e₁).applySubst sub = .letIn (sub.applyHLLCVar x) (e₀.applySubst sub) (e₁.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_ite (sub : IdSubst) (c e₀ e₁ : HLLC.Expr) :
    (HLLC.Expr.ite c e₀ e₁).applySubst sub = .ite (c.applySubst sub) (e₀.applySubst sub) (e₁.applySubst sub) := rfl
@[simp] theorem HLLC.Expr.applySubst_panic (sub : IdSubst) :
    (HLLC.Expr.panic).applySubst sub = .panic := rfl

theorem lookupLoanVarExpr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (table : List ((Loan × HLLC.Ty) × Var)) (p : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table p).applySubst sub =
      lookupLoanVarExpr (table.map (fun (q, x) => ((sub.loan q.1, q.2), sub.applyHLLCVar x)))
        (sub.loan p.1, p.2) := by
  unfold lookupLoanVarExpr
  rw [lookupLoanExpr_applySubst hloan, List.map_map, List.map_map]
  rfl

private theorem zip_loans_tmpVars_applySubst (sub : IdSubst)
    (loans : List (Loan × HLLC.Ty)) (vars : List Var)
    (hvars : ∀ x ∈ vars, sub.applyHLLCVar x = x) :
    (loans.map (fun (ℓ, τ) => (sub.loan ℓ, τ))).zip vars =
      (loans.zip vars).map (fun (q, x) => ((sub.loan q.1, q.2), sub.applyHLLCVar x)) := by
  induction loans generalizing vars with
  | nil => simp
  | cons p ls ih =>
    cases vars with
    | nil => simp
    | cons x xs =>
      simp only [List.map_cons, List.zip_cons_cons]
      rw [hvars x (.head _), ih xs (fun y hy => hvars y (.tail _ hy))]

theorem reconstructBorrowedVal_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (e_u : HLLC.Expr) (table : List ((Loan × HLLC.Ty) × Var)) :
    (reconstructBorrowedVal v e_u table).applySubst sub =
      reconstructBorrowedVal (v.applySubst sub) (e_u.applySubst sub)
        (table.map (fun (q, x) => ((sub.loan q.1, q.2), sub.applyHLLCVar x))) := by
  induction v generalizing e_u with
  | loanMut ℓ τ => exact lookupLoanVarExpr_applySubst hloan table (ℓ, eraseTySharp τ)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [reconstructBorrowedVal, Val.applySubst, Val.activeLoansMut_applySubst,
      ← List.map_append, List.isEmpty_map]
    split
    · rfl
    · simp only [HLLC.Expr.applySubst_pair]
      rw [ih₀ (.fst e_u), ih₁ (.snd e_u)]; rfl
  | left v τ ih =>
    simp only [reconstructBorrowedVal, Val.applySubst, Val.activeLoansMut_applySubst, List.isEmpty_map]
    split
    · rfl
    · simp only [HLLC.Expr.applySubst, HLLC.Expr.renameVars]
      exact congrArg HLLC.Expr.inl (ih (.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic))
  | right v τ ih =>
    simp only [reconstructBorrowedVal, Val.applySubst, Val.activeLoansMut_applySubst, List.isEmpty_map]
    split
    · rfl
    · simp only [HLLC.Expr.applySubst, HLLC.Expr.renameVars]
      exact congrArg HLLC.Expr.inr (ih (.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))))
  | borrowMut _ v ih | loanShr _ v ih => exact ih e_u
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem extractBorrowsMutExprs_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (e_u : HLLC.Expr) (table : List ((Loan × HLLC.Ty) × Var)) :
    (extractBorrowsMutExprs v e_u table).map (HLLC.Expr.applySubst sub) =
      extractBorrowsMutExprs (v.applySubst sub) (e_u.applySubst sub)
        (table.map (fun (q, x) => ((sub.loan q.1, q.2), sub.applyHLLCVar x))) := by
  induction v generalizing e_u with
  | borrowMut _ w _ =>
    simpa [extractBorrowsMutExprs, Val.applySubst] using
      reconstructBorrowedVal_applySubst hloan w e_u table
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [extractBorrowsMutExprs, Val.applySubst, List.map_append]
    rw [ih₀ (.fst e_u), ih₁ (.snd e_u)]; rfl
  | left v _ ih =>
    exact ih (.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
  | right v _ ih =>
    exact ih (.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))
  | loanShr _ v ih => exact ih e_u
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem HLLC.Expr.applySubst_substMany {sub : IdSubst} (hinj : sub.Injective)
    (e : HLLC.Expr) (ρ : HLLCEnv) :
    (e.substMany ρ).applySubst sub = (e.applySubst sub).substMany (ρ.applySubst sub) :=
  HLLC.Expr.renameVars_substMany hinj.applyHLLCVar e ρ

theorem projectSumLeftExpr_applySubst (sub : IdSubst) (e : HLLC.Expr) (idx : Nat) :
    projectSumLeftExpr (e.applySubst sub) idx = (projectSumLeftExpr e idx).applySubst sub := by
  cases e with
  | val hv => cases hv <;> simp [projectSumLeftExpr]
  | inl _ => rfl
  | var _ | pair _ _ | fst _ | snd _ | inr _ | matchSum _ _ _ _ _
  | lam _ _ | app _ _ | call _ _ | letIn _ _ _ | ite _ _ _
  | unop _ _ | binop _ _ _ | loop _ _ | panic =>
    simp [projectSumLeftExpr, HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem projectSumRightExpr_applySubst (sub : IdSubst) (e : HLLC.Expr) (idx : Nat) :
    projectSumRightExpr (e.applySubst sub) idx = (projectSumRightExpr e idx).applySubst sub := by
  cases e with
  | val hv => cases hv <;> simp [projectSumRightExpr]
  | inr _ => rfl
  | var _ | pair _ _ | fst _ | snd _ | inl _ | matchSum _ _ _ _ _
  | lam _ _ | app _ _ | call _ _ | letIn _ _ _ | ite _ _ _
  | unop _ _ | binop _ _ _ | loop _ _ | panic =>
    simp [projectSumRightExpr, HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem projectFstExpr_applySubst (sub : IdSubst) (e : HLLC.Expr) :
    projectFstExpr (e.applySubst sub) = (projectFstExpr e).applySubst sub := by
  cases e with
  | val hv => cases hv <;> rfl
  | pair _ _ => rfl
  | var _ | fst _ | snd _ | inl _ | inr _ | matchSum _ _ _ _ _
  | lam _ _ | app _ _ | call _ _ | letIn _ _ _ | ite _ _ _
  | unop _ _ | binop _ _ _ | loop _ _ | panic => rfl

theorem projectSndExpr_applySubst (sub : IdSubst) (e : HLLC.Expr) :
    projectSndExpr (e.applySubst sub) = (projectSndExpr e).applySubst sub := by
  cases e with
  | val hv => cases hv <;> rfl
  | pair _ _ => rfl
  | var _ | fst _ | snd _ | inl _ | inr _ | matchSum _ _ _ _ _
  | lam _ _ | app _ _ | call _ _ | letIn _ _ _ | ite _ _ _
  | unop _ _ | binop _ _ _ | loop _ _ | panic => rfl

theorem synthesizeToAbsMutBorrow_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (e_u : HLLC.Expr) (v : Val) (As : List RegionAbs) (absId : AbsId) (k : HLLC.Expr) (idx : Nat) :
    (synthesizeToAbsMutBorrow e_u v As absId k idx).applySubst sub =
      synthesizeToAbsMutBorrow (e_u.applySubst sub) (v.applySubst sub)
        (As.map (RegionAbs.applySubst sub)) (sub.absId absId) (k.applySubst sub) idx := by
  unfold synthesizeToAbsMutBorrow
  have hloans : ((As.map (RegionAbs.applySubst sub)).flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped =
      ((As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).map (fun (ℓ, τ) => (sub.loan ℓ, τ)) := by
    rw [flatMap_vals_map_applySubst, List.flatMap_map, List.map_flatMap]
    congr 1; funext w; exact Val.activeLoansMutTyped_applySubst sub w
  have hvars : ∀ x ∈ (List.range ((As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length).map
      (fun i => tmpVar (idx + 1 + i)), sub.applyHLLCVar x = x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; simp
  simp only [hloans, List.length_map, zip_loans_tmpVars_applySubst sub _ _ hvars,
    HLLC.Expr.applySubst_letIn, HLLC.Expr.applySubst_lam,
    IdSubst.applyHLLCVar_backVar, IdSubst.applyHLLCVar_tmpVar,
    letTuple_applySubst, HLLC.Expr.applySubst_var, reconstructBorrowedVal_applySubst hinj.loan]
  have hmap_id : ∀ ns : List Nat, (ns.map (fun i => tmpVar (idx + 1 + i))).map sub.applyHLLCVar =
      ns.map (fun i => tmpVar (idx + 1 + i)) := by intro ns; simp [List.map_map]
  rw [hmap_id]

theorem applyToAbsMutBorrowEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (e_u : HLLC.Expr) (v : Val) (As : List RegionAbs) (absId : AbsId) (ρ : HLLCEnv) (idx : Nat) :
    (applyToAbsMutBorrowEnv e_u v As absId ρ idx).applySubst sub =
      applyToAbsMutBorrowEnv (e_u.applySubst sub) (v.applySubst sub)
        (As.map (RegionAbs.applySubst sub)) (sub.absId absId) (ρ.applySubst sub) idx := by
  unfold applyToAbsMutBorrowEnv
  rw [← HLLCEnv.set_applySubst hinj]
  have hloans : ((As.map (RegionAbs.applySubst sub)).flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped =
      ((As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).map (fun (ℓ, τ) => (sub.loan ℓ, τ)) := by
    rw [flatMap_vals_map_applySubst, List.flatMap_map, List.map_flatMap]
    congr 1; funext w; exact Val.activeLoansMutTyped_applySubst sub w
  have hvars : ∀ x ∈ (List.range ((As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length).map
      (fun i => tmpVar (idx + 1 + i)), sub.applyHLLCVar x = x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; simp
  simp only [hloans, List.length_map, zip_loans_tmpVars_applySubst sub _ _ hvars,
    IdSubst.applyHLLCVar_backVar, HLLC.Val.applySubst_lam, IdSubst.applyHLLCVar_tmpVar,
    letTuple_applySubst, HLLC.Expr.applySubst_var, reconstructBorrowedVal_applySubst hinj.loan,
    HLLC.Expr.applySubst_substMany hinj]
  have hmap_id : ∀ ns : List Nat, (ns.map (fun i => tmpVar (idx + 1 + i))).map sub.applyHLLCVar =
      ns.map (fun i => tmpVar (idx + 1 + i)) := by intro ns; simp [List.map_map]
  rw [hmap_id]

theorem synthesizeToAbsSharedLoan_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (e_u : HLLC.Expr) (v : Val) (absId : AbsId) (k : HLLC.Expr) (idx : Nat) :
    (synthesizeToAbsSharedLoan e_u v absId k idx).applySubst sub =
      synthesizeToAbsSharedLoan (e_u.applySubst sub) (v.applySubst sub)
        (sub.absId absId) (k.applySubst sub) idx := by
  unfold synthesizeToAbsSharedLoan
  have hvars : ∀ x ∈ (List.range v.activeLoansMutTyped.length).map
      (fun i => tmpVar (idx + 1 + i)), sub.applyHLLCVar x = x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; simp
  simp only [Val.activeLoansMutTyped_applySubst, List.length_map,
    zip_loans_tmpVars_applySubst sub _ _ hvars,
    HLLC.Expr.applySubst_letIn, HLLC.Expr.applySubst_lam,
    IdSubst.applyHLLCVar_backVar, IdSubst.applyHLLCVar_tmpVar,
    letTuple_applySubst, HLLC.Expr.applySubst_var, mkTupleExpr_applySubst,
    extractBorrowsMutExprs_applySubst hinj.loan]
  have hmap_id : ∀ ns : List Nat, (ns.map (fun i => tmpVar (idx + 1 + i))).map sub.applyHLLCVar =
      ns.map (fun i => tmpVar (idx + 1 + i)) := by intro ns; simp [List.map_map]
  rw [hmap_id]

theorem applyToAbsSharedLoanEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (e_u : HLLC.Expr) (v : Val) (absId : AbsId) (ρ : HLLCEnv) (idx : Nat) :
    (applyToAbsSharedLoanEnv e_u v absId ρ idx).applySubst sub =
      applyToAbsSharedLoanEnv (e_u.applySubst sub) (v.applySubst sub)
        (sub.absId absId) (ρ.applySubst sub) idx := by
  unfold applyToAbsSharedLoanEnv
  rw [← HLLCEnv.set_applySubst hinj]
  have hvars : ∀ x ∈ (List.range v.activeLoansMutTyped.length).map
      (fun i => tmpVar (idx + 1 + i)), sub.applyHLLCVar x = x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; simp
  simp only [Val.activeLoansMutTyped_applySubst, List.length_map,
    zip_loans_tmpVars_applySubst sub _ _ hvars, IdSubst.applyHLLCVar_backVar,
    HLLC.Val.applySubst_lam, IdSubst.applyHLLCVar_tmpVar,
    letTuple_applySubst, HLLC.Expr.applySubst_var, mkTupleExpr_applySubst,
    extractBorrowsMutExprs_applySubst hinj.loan, HLLC.Expr.applySubst_substMany hinj]
  have hmap_id : ∀ ns : List Nat, (ns.map (fun i => tmpVar (idx + 1 + i))).map sub.applyHLLCVar =
      ns.map (fun i => tmpVar (idx + 1 + i)) := by intro ns; simp [List.map_map]
  rw [hmap_id]

theorem ToAbsSourceExpr.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ρ : HLLCEnv} {u : Unnamed} {v : Val} {e_src : HLLC.Expr}
    (hsrc : ToAbsSourceExpr Ω ρ u v e_src) :
    ToAbsSourceExpr (Ω.applySubst sub) (ρ.applySubst sub) (sub.unnamed u)
      (v.applySubst sub) (e_src.applySubst sub) := by
  cases hsrc with
  | @bound hv hlook =>
    have hlook' : (ρ.applySubst sub).lookup? (anonVar (sub.unnamed u)) = some (hv.applySubst sub) := by
      simpa [hlook] using HLLCEnv.lookup?_applySubst hinj ρ (anonVar u)
    exact .bound hlook'
  | unbound hbot hlook =>
    have hlook' : (ρ.applySubst sub).lookup? (anonVar (sub.unnamed u)) = none := by
      simpa [hlook] using HLLCEnv.lookup?_applySubst hinj ρ (anonVar u)
    simpa [Val.applySubst_ty] using
      ToAbsSourceExpr.unbound (Ω := Ω.applySubst sub) (v := v.applySubst sub) (by simpa using hbot) hlook'

theorem initFreshMutLoanRootEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (h : Hole) (v : Val) (τ : Ty) (ρ : HLLCEnv) :
    (initFreshMutLoanRootEnv h v τ ρ).applySubst sub =
      initFreshMutLoanRootEnv (h.applySubst sub) (v.applySubst sub) τ (ρ.applySubst sub) := by
  cases h with
  | id id_root =>
    simp only [initFreshMutLoanRootEnv, Hole.applySubst, Val.isBot_applySubst]
    split
    · simpa [IdSubst.applyHLLCVar_identToHLLC] using
        (HLLCEnv.set_applySubst hinj ρ (identToHLLC id_root) (defaultHLLCVal τ)).symm
    · rfl
  | abs _ _ | step _ _ => rfl

theorem ToAbsHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {k : HLLC.Expr} {idx : Nat} {k_out : HLLC.Expr}
    (h : ToAbsHLLC e_u v As k idx k_out) :
    ToAbsHLLC (e_u.applySubst sub) (v.applySubst sub) (As.map (RegionAbs.applySubst sub))
      (k.applySubst sub) idx (k_out.applySubst sub) := by
  induction h with
  | empty hplain => exact .empty (by simpa using hplain)
  | @plain e_u₀ absId regions v₀ k₀ idx₀ hplain =>
    simpa [RegionAbs.applySubst] using ToAbsHLLC.plain (e_u := e_u₀.applySubst sub)
      (k := k₀.applySubst sub) (idx := idx₀) (sub.absId absId) regions (by simpa using hplain)
  | @sumLeft e_u₀ v' τ₁ As₀ k₀ k_out₀ idx₀ _ ih =>
    simpa [Val.applySubst] using ToAbsHLLC.sumLeft (e_u := e_u₀.applySubst sub) (τ₁ := τ₁) (by simpa using ih)
  | @sumRight e_u₀ v' τ₀ As₀ k₀ k_out₀ idx₀ _ ih =>
    simpa [Val.applySubst] using ToAbsHLLC.sumRight (e_u := e_u₀.applySubst sub) (τ₀ := τ₀) (by simpa using ih)
  | @pair e_u₀ v_l v_r As_l As_r k₀ k_r₀ k_out₀ idx₀ _ _ hdisj ih_l ih_r =>
    rw [List.map_append]
    have hp := ToAbsHLLC.pair (e_u := e_u₀.applySubst sub) (by simpa using ih_l) (by simpa using ih_r) ?_
    · simpa [Val.applySubst] using hp
    · intro id' hid_l hid_r
      simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hid_l hid_r
      obtain ⟨A_l, hA_l, rfl⟩ := hid_l
      obtain ⟨A_r, hA_r, heq⟩ := hid_r
      exact hdisj A_l.absId (List.mem_map_of_mem hA_l) (hinj.absId heq.symm ▸ List.mem_map_of_mem hA_r)
  | @sharedBorrow e_u₀ absId regions ℓ τ k₀ idx₀ =>
    simpa [Val.applySubst, RegionAbs.applySubst] using ToAbsHLLC.sharedBorrow
      (e_u := e_u₀.applySubst sub) (k := k₀.applySubst sub) (idx := idx₀) (sub.absId absId) regions (sub.loan ℓ) τ
  | sharedLoan absId regions ℓ v₀ =>
    rw [synthesizeToAbsSharedLoan_applySubst hinj]
    exact .sharedLoan (sub.absId absId) regions (sub.loan ℓ) (v₀.applySubst sub)
  | @mutLoan e_u₀ absId regions ℓ τ k₀ idx₀ =>
    simpa [Val.applySubst, RegionAbs.applySubst] using ToAbsHLLC.mutLoan
      (e_u := e_u₀.applySubst sub) (k := k₀.applySubst sub) (idx := idx₀) (sub.absId absId) regions (sub.loan ℓ) τ
  | @mutBorrow _ ℓ v₀ As₀ absId regions τ _ _ hnoBorBot hinner hnotMem hsize hty =>
    rw [synthesizeToAbsMutBorrow_applySubst hinj]
    simp only [List.map_cons, List.map_nil, Val.applySubst, RegionAbs.applySubst,
      ← flatMap_vals_map_applySubst]
    refine .mutBorrow (sub.absId absId) regions (by simpa using hnoBorBot) (hinner.applySubst hinj)
      ?_ (by simpa using hsize) (by simp [hty])
    intro hmem
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hmem
    obtain ⟨A, hA, heq⟩ := hmem
    exact hnotMem (hinj.absId heq ▸ List.mem_map_of_mem hA)

theorem ToAbsEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {ρ : HLLCEnv} {idx : Nat} {ρ_out : HLLCEnv}
    (h : ToAbsEnv e_u v As ρ idx ρ_out) :
    ToAbsEnv (e_u.applySubst sub) (v.applySubst sub) (As.map (RegionAbs.applySubst sub))
      (ρ.applySubst sub) idx (ρ_out.applySubst sub) := by
  induction h with
  | empty hplain => exact .empty (by simpa using hplain)
  | @plain e_u₀ absId regions v₀ ρ₀ idx₀ hplain =>
    rw [← HLLCEnv.set_applySubst hinj]
    simpa [RegionAbs.applySubst] using ToAbsEnv.plain (e_u := e_u₀.applySubst sub)
      (ρ := ρ₀.applySubst sub) (idx := idx₀) (sub.absId absId) regions (by simpa using hplain)
  | sumLeft _ ih =>
    rw [← projectSumLeftExpr_applySubst] at ih
    exact .sumLeft ih
  | sumRight _ ih =>
    rw [← projectSumRightExpr_applySubst] at ih
    exact .sumRight ih
  | pair _ _ hdisj ih_l ih_r =>
    rw [List.map_append]
    rw [← projectFstExpr_applySubst] at ih_l
    rw [← projectSndExpr_applySubst] at ih_r
    refine .pair ih_l ih_r ?_
    intro id' hid_l hid_r
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hid_l hid_r
    obtain ⟨A_l, hA_l, rfl⟩ := hid_l
    obtain ⟨A_r, hA_r, heq⟩ := hid_r
    exact hdisj A_l.absId (List.mem_map_of_mem hA_l) (hinj.absId heq.symm ▸ List.mem_map_of_mem hA_r)
  | @sharedBorrow e_u₀ absId regions ℓ τ ρ₀ idx₀ =>
    rw [← HLLCEnv.set_applySubst hinj]
    simpa [Val.applySubst, RegionAbs.applySubst] using ToAbsEnv.sharedBorrow
      (e_u := e_u₀.applySubst sub) (ρ := ρ₀.applySubst sub) (idx := idx₀) (sub.absId absId) regions (sub.loan ℓ) τ
  | sharedLoan absId regions ℓ v₀ =>
    rw [applyToAbsSharedLoanEnv_applySubst hinj]
    exact .sharedLoan (sub.absId absId) regions (sub.loan ℓ) (v₀.applySubst sub)
  | @mutLoan e_u₀ absId regions ℓ τ ρ₀ idx₀ =>
    rw [← HLLCEnv.set_applySubst hinj]
    simpa [Val.applySubst, RegionAbs.applySubst] using ToAbsEnv.mutLoan
      (e_u := e_u₀.applySubst sub) (ρ := ρ₀.applySubst sub) (idx := idx₀) (sub.absId absId) regions (sub.loan ℓ) τ
  | @mutBorrow _ ℓ v₀ As₀ absId regions τ _ _ hnoBorBot hinner hnotMem hsize hty =>
    rw [applyToAbsMutBorrowEnv_applySubst hinj]
    simp only [List.map_cons, List.map_nil, Val.applySubst, RegionAbs.applySubst,
      ← flatMap_vals_map_applySubst]
    refine .mutBorrow (sub.absId absId) regions (by simpa using hnoBorBot) (hinner.applySubst hinj)
      ?_ (by simpa using hsize) (by simp [hty])
    intro hmem
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hmem
    obtain ⟨A, hA, heq⟩ := hmem
    exact hnotMem (hinj.absId heq ▸ List.mem_map_of_mem hA)

private theorem map_lookupLoanVarExpr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (loans : List (Loan × HLLC.Ty)) (table : List ((Loan × HLLC.Ty) × Var)) :
    (loans.map (lookupLoanVarExpr table)).map (HLLC.Expr.applySubst sub) =
      (loans.map (fun (ℓ, τ) => (sub.loan ℓ, τ))).map
        (lookupLoanVarExpr (table.map (fun (q, x) => ((sub.loan q.1, q.2), sub.applyHLLCVar x)))) := by
  simp only [List.map_map]
  congr 1; funext ⟨ℓ, τ⟩
  exact lookupLoanVarExpr_applySubst hloan table (ℓ, τ)

private theorem map_tmpVar_applyHLLCVar (sub : IdSubst) (base n : Nat) :
    ((List.range n).map (fun i => tmpVar (base + i))).map sub.applyHLLCVar =
      (List.range n).map (fun i => tmpVar (base + i)) := by
  simp [List.map_map]

private theorem mem_tmpVar_applyHLLCVar (sub : IdSubst) (base n : Nat) :
    ∀ x ∈ (List.range n).map (fun i => tmpVar (base + i)), sub.applyHLLCVar x = x := by
  intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; simp

theorem synthesizeMergeAbsCont_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) :
    (synthesizeMergeAbsCont A₀ A₁ A k).applySubst sub =
      synthesizeMergeAbsCont (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub) (k.applySubst sub) := by
  unfold synthesizeMergeAbsCont
  simp only [RegionAbs.numLoansMut_applySubst, RegionAbs.numBorrowsMut_applySubst,
    RegionAbs.loansMutTyped_applySubst, RegionAbs.borrowsMutTyped_applySubst,
    RegionAbs.applySubst_absId,
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub 1 _),
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub (1 + A.numLoansMut) _),
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub (1 + A.numLoansMut + A₁.numBorrowsMut) _),
    ← List.map_append,
    HLLC.Expr.applySubst_letIn, HLLC.Expr.applySubst_lam,
    IdSubst.applyHLLCVar_backVar, IdSubst.applyHLLCVar_tmpVar,
    letTuple_applySubst, map_tmpVar_applyHLLCVar,
    HLLC.Expr.applySubst_var, HLLC.Expr.applySubst_app,
    mkTupleExpr_applySubst, map_lookupLoanVarExpr_applySubst hinj.loan]

theorem applyMergeAbsHLLC_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (A₀ A₁ A : RegionAbs) (ρ : HLLCEnv) :
    (applyMergeAbsHLLC A₀ A₁ A ρ).applySubst sub =
      applyMergeAbsHLLC (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub) (ρ.applySubst sub) := by
  unfold applyMergeAbsHLLC
  rw [← HLLCEnv.set_applySubst hinj, ← HLLCEnv.erase_applySubst hinj, ← HLLCEnv.erase_applySubst hinj]
  simp only [RegionAbs.numLoansMut_applySubst, RegionAbs.numBorrowsMut_applySubst,
    RegionAbs.loansMutTyped_applySubst, RegionAbs.borrowsMutTyped_applySubst,
    RegionAbs.applySubst_absId, IdSubst.applyHLLCVar_backVar,
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub 1 _),
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub (1 + A.numLoansMut) _),
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub (1 + A.numLoansMut + A₁.numBorrowsMut) _),
    ← List.map_append,
    HLLC.Val.applySubst_lam, IdSubst.applyHLLCVar_tmpVar,
    HLLC.Expr.applySubst_substMany hinj, letTuple_applySubst, map_tmpVar_applyHLLCVar,
    HLLC.Expr.applySubst_var, HLLC.Expr.applySubst_app,
    mkTupleExpr_applySubst, map_lookupLoanVarExpr_applySubst hinj.loan]

theorem MergeAbsHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {A₀ A₁ A : RegionAbs} {k k_out : HLLC.Expr} (h : MergeAbsHLLC A₀ A₁ A k k_out) :
    MergeAbsHLLC (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub)
      (k.applySubst sub) (k_out.applySubst sub) := by
  cases h with
  | mk hmerge =>
    rw [synthesizeMergeAbsCont_applySubst hinj]
    exact .mk (hmerge.applySubst sub)

theorem MergeAbsEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {A₀ A₁ A : RegionAbs} {ρ ρ_out : HLLCEnv} (h : MergeAbsEnv A₀ A₁ A ρ ρ_out) :
    MergeAbsEnv (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub)
      (ρ.applySubst sub) (ρ_out.applySubst sub) := by
  cases h with
  | mk hmerge =>
    rw [applyMergeAbsHLLC_applySubst hinj]
    exact .mk (hmerge.applySubst sub)

theorem synthesizeAbsPermCont_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (A : RegionAbs) (vals' : List Val) (k : HLLC.Expr) :
    (synthesizeAbsPermCont A vals' k).applySubst sub =
      synthesizeAbsPermCont (A.applySubst sub) (vals'.map (Val.applySubst sub)) (k.applySubst sub) := by
  unfold synthesizeAbsPermCont
  have hA' : ({ A.applySubst sub with vals := vals'.map (Val.applySubst sub) } : RegionAbs) =
      ({ A with vals := vals' } : RegionAbs).applySubst sub := by cases A; rfl
  rw [hA']
  simp only [RegionAbs.loansMutTyped_applySubst, RegionAbs.borrowsMutTyped_applySubst,
    RegionAbs.applySubst_absId, List.length_map,
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub 1 _),
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length) _),
    HLLC.Expr.applySubst_letIn, HLLC.Expr.applySubst_lam,
    IdSubst.applyHLLCVar_backVar, IdSubst.applyHLLCVar_tmpVar,
    letTuple_applySubst, map_tmpVar_applyHLLCVar,
    HLLC.Expr.applySubst_var, HLLC.Expr.applySubst_app,
    mkTupleExpr_applySubst, map_lookupLoanVarExpr_applySubst hinj.loan]

theorem applyAbsPermHLLC_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (A : RegionAbs) (vals' : List Val) (ρ : HLLCEnv) :
    (applyAbsPermHLLC A vals' ρ).applySubst sub =
      applyAbsPermHLLC (A.applySubst sub) (vals'.map (Val.applySubst sub)) (ρ.applySubst sub) := by
  unfold applyAbsPermHLLC
  rw [← HLLCEnv.set_applySubst hinj]
  have hA' : ({ A.applySubst sub with vals := vals'.map (Val.applySubst sub) } : RegionAbs) =
      ({ A with vals := vals' } : RegionAbs).applySubst sub := by cases A; rfl
  rw [hA']
  simp only [RegionAbs.loansMutTyped_applySubst, RegionAbs.borrowsMutTyped_applySubst,
    RegionAbs.applySubst_absId, IdSubst.applyHLLCVar_backVar, List.length_map,
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub 1 _),
    zip_loans_tmpVars_applySubst sub _ _ (mem_tmpVar_applyHLLCVar sub (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length) _),
    HLLC.Val.applySubst_lam, IdSubst.applyHLLCVar_tmpVar,
    HLLC.Expr.applySubst_substMany hinj, letTuple_applySubst, map_tmpVar_applyHLLCVar,
    HLLC.Expr.applySubst_var, HLLC.Expr.applySubst_app,
    mkTupleExpr_applySubst, map_lookupLoanVarExpr_applySubst hinj.loan]

theorem EnvState.permAbsVals_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (A : RegionAbs) (vals' : List Val) :
    (S.permAbsVals A vals').applySubst sub =
      (S.applySubst sub).permAbsVals (A.applySubst sub) (vals'.map (Val.applySubst sub)) := by
  unfold EnvState.permAbsVals EnvState.stepTo EnvState.applySubst
  simp [State.applySubst_updateAbsVals hinj.absId, applyAbsPermHLLC_applySubst hinj]

/-- **Lemma D.1 (`StateRelHLLC.applySubst`)**:
    For any injective order-preserving identifier substitution `sub`, `StateRelHLLC` commutes with `applySubst`. -/
theorem StateRelHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {Ω_l Ω_r : State} {k_r k_l : HLLC.Expr} (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) :
    StateRelHLLC (Ω_l.applySubst sub) (Ω_r.applySubst sub) (k_r.applySubst sub) (k_l.applySubst sub) := by
  induction hrel with
  | refl Ω k =>
    exact StateRelHLLC.refl (Ω.applySubst sub) (k.applySubst sub)
  | trans _ _ ih₁ ih₂ =>
    exact StateRelHLLC.trans ih₁ ih₂
  | @toSymbolic Ω_l Ω_r h v σ τ k_r e_v hlook hplain hfresh hupd he hsize hty huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    simpa using StateRelHLLC.toSymbolic (k_r := k_r.applySubst sub) hlook' (by simpa using hplain)
      (hfresh.applySubst hinj) hupd' he' (by simpa using hsize) (by simp [hty])
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @moveValue Ω_l Ω₁ h v u τ k_r e_v hlook hnoOuter hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    rw [State.applySubst_set hinj]
    simpa using StateRelHLLC.moveValue (k_r := k_r.applySubst sub) hlook' (by simpa using hnoOuter)
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      hupd' hfresh' he' (by simpa using hsize) (by simpa using hnotBot) (by simpa using hty)
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs _ hfresh =>
    have hlook' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hlook] using happ
    have htoAbs' : ToAbsHLLC (.var (anonVar (sub.unnamed u))) (v.applySubst sub)
        (As.map (RegionAbs.applySubst sub)) (k_r.applySubst sub) 0 (k_l.applySubst sub) := by
      simpa using htoAbs.applySubst hinj
    have hfresh' : ∀ A' ∈ As.map (RegionAbs.applySubst sub), (Ω_l.applySubst sub).FreshAbsId A'.absId := by
      intro A' hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact (hfresh A hA).applySubst hinj
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj]
    exact StateRelHLLC.toAbs hlook' htoAbs' htoAbs'.nodup_absId hfresh'
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀' : (Ω_l.applySubst sub).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA₀]
    have hA₁' : (Ω_l.applySubst sub).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA₁]
    have hne' : (A₀.applySubst sub).absId ≠ (A₁.applySubst sub).absId :=
      fun h => hne (hinj.absId h)
    have huniq₀' : (Ω_l.applySubst sub).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A₀.absId).mpr huniq₀
    have huniq₁' : (Ω_l.applySubst sub).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A₁.absId).mpr huniq₁
    have hfreshAbs' :
        (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      have hf := hfreshAbs.applySubst hinj
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf
    have hnoDupShr' : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      have hno := State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂)
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hno
    have hnoDupMut' : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      refine ⟨?_, ?_⟩
      · have hf' := hf.applySubst hinj
        simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf'
      · rwa [RegionAbs.containsLoan_applySubst hinj.loan]
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId,
      State.applySubst_removeAbs hinj.absId]
    exact StateRelHLLC.mergeAbs hA₀' hA₁' hne' (hmerge.applySubst hinj)
      huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut'
  | @clearAbs Ω_l A k_r hA hempty huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hempty' : (A.applySubst sub).vals = [] := by
      simp [RegionAbs.applySubst, hempty]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId]
    exact StateRelHLLC.clearAbs hA' hempty' huniq'
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    have hstep := StateRelHLLC.freshMutLoan (k_r := k_r.applySubst sub)
      hlook' (hfreshLoan.applySubst hinj) hupd' hfreshAnon' he'
      (by simpa using hsize) (by simpa using hnotInShr) (by simpa using hnotInAbs)
      (by simpa using hty)
    cases h with
    | id id_root =>
      by_cases hb : v.isBot = true <;>
        simpa [hb, Hole.applySubst, Val.isBot_applySubst, Val.applySubst, State.applySubst_set hinj] using hstep
    | abs _ _ | step _ _ =>
      simpa [Hole.applySubst, Val.applySubst, State.applySubst_set hinj] using hstep
  | @freshSharedLoan Ω_l Ω_r h v ℓ k_r hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnotLoanShr' : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    have hnotStepShr' : ∀ h', h.applySubst sub ≠ .step h' .loanShr := by
      intro h' heq
      cases h with
      | id _ | abs _ _ => cases heq
      | step h₀ δ => cases δ <;> simp [Hole.applySubst] at heq; exact hnotStepShr h₀ rfl
    exact StateRelHLLC.freshSharedLoan hlook' (hfreshLoan.applySubst hinj) hupd' hnotLoanShr'
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq) hnotStepShr' (by simpa using hcan)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    rw [State.applySubst_set hinj]
    simpa [Val.applySubst] using StateRelHLLC.reborrowMutBorrow (k_r := k_r.applySubst sub)
      hlook' (hfreshLoan.applySubst hinj) hupd' hfreshAnon' he'
      (by simpa using hsize) ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq) (by simpa using hty)
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r e_v hlook hfreshAnon he hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hfreshAnon' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    rw [State.applySubst_set hinj]
    simpa [Val.applySubst] using StateRelHLLC.freshSharedBorrow (k_r := k_r.applySubst sub)
      hlook' hfreshAnon' he' (by simpa using hty)
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hlook' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    have hnoMut' : Ω₁.applySubst sub = Ω₂.applySubst sub ∨
        (¬ (Ω₂.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω₂.applySubst sub).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' ((Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb))).applySubst hinj
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    have hfreshSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_l.applySubst sub).FreshLoan p.2 := by
      intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact (hfreshSplits p₀ hp₀).applySubst hinj
    have hneSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp heq
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact hneSplits p₀ hp₀ (hinj.loan heq)
    have hnodupSplits' : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hmap : (splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd = (splits.map Prod.snd).map sub.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    have hrewSplits' := hrewSplits.applySubst hinj
    rw [State.applySubst_pushAbs, bindValSyms_applySubst]
    have hstep := StateRelHLLC.reborrowSharedLoan (absId := sub.absId absId) (regions := regions)
      (k_r := k_r.applySubst sub)
      hlook' (hpart.applySubst hinj)
      (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj)
      hupd' (State.not_containsLoanShr_applySubst hinj hnoLoanShr) (hrew.applySubst hinj) he'
      hnoMut' hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
      hfreshSplits' hneSplits' hnodupSplits' hrewSplits'
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absEndSharedLoan Ω_l Ω_r h ℓ v k_r hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    exact StateRelHLLC.absEndSharedLoan (by simpa using hinAbs) hlook'
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor) hupd'
      (hfreshLoan.applySubst hinj) ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf k_r hA hvals hloan huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ₁, .borrowShr (sub.loan ℓ) τ₂] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan' : ∃ h_l' v_l', (Ω_l.applySubst sub).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub, State.lookup_applySubst_of_eq hinj hlook_l⟩
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRelHLLC.absEndDupSharedBorrow (k_r := k_r.applySubst sub) hA' hvals' hloan' huniq'
    simpa [List.map_append, Val.applySubst] using hstep
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hloan' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hloan]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have he' := he.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    have hfreshSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_l.applySubst sub).FreshLoan p.2 := by
      intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact (hfreshSplits p₀ hp₀).applySubst hinj
    have hneSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp heq
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact hneSplits p₀ hp₀ (hinj.loan heq)
    have hnodupSplits' : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hmap : (splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd = (splits.map Prod.snd).map sub.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    have hrewSplits' := hrewSplits.applySubst hinj
    rw [State.applySubst_pushAbs, bindValSyms_applySubst]
    have hstep := StateRelHLLC.reborrowSharedBorrow (absId := sub.absId absId) (regions := regions)
      (k_r := k_r.applySubst sub)
      hloan' (hpart.applySubst hinj)
      (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj) hupd' (hrew.applySubst hinj) he'
      hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
      hfreshSplits' hneSplits' hnodupSplits' hrewSplits'
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absClearValue Ω_l A v pre suf k_r hA hplain hvals huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRelHLLC.absClearValue (k_r := k_r.applySubst sub) hA' (by simpa using hplain) hvals' huniq'
    simpa [List.map_append] using hstep
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf k_r hA hvals hplain₀ hplain₁ huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRelHLLC.absDeconstructPair (k_r := k_r.applySubst sub) hA' hvals'
      (by simpa using hplain₀) (by simpa using hplain₁) huniq'
    simpa [List.map_append] using hstep
  | @absDeconstructSum Ω_l A w v τ pre suf k_r hA hw hvals hplain huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRelHLLC.absDeconstructSum (k_r := k_r.applySubst sub) hA' hw' hvals' (by simpa using hplain) huniq'
    simpa [List.map_append] using hstep
  | @anonValue Ω_l u v k_r e_v hfreshAnon hclear he =>
    have hfreshAnon' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    have he' := he.applySubst (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    rw [State.applySubst_set hinj]
    simpa using StateRelHLLC.anonValue (k_r := k_r.applySubst sub) hfreshAnon' (by simpa using hclear) he'
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hperm' : (A.applySubst sub).vals.Perm (vals'.map (Val.applySubst sub)) :=
      hperm.map (Val.applySubst sub)
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [synthesizeAbsPermCont_applySubst hinj, State.applySubst_updateAbsVals hinj.absId]
    simpa [RegionAbs.applySubst_absId] using StateRelHLLC.absPerm (k_r := k_r.applySubst sub) hA' hperm' huniq'
  | @substLoan Ω_l ℓ_new ℓ_old k_r hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj]
    exact StateRelHLLC.substLoan (hfresh.applySubst hinj) (hvalid.applySubst hinj)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ k_r hlook hupd hty huniq =>
    exact StateRelHLLC.botCongr (State.lookup_applySubst_of_eq hinj hlook)
      (State.update_applySubst hinj hupd) hty
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ k_r hv hlook hupd hty huniq =>
    have hv' : (v₁.applySubst sub = .borrowShr (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowShr (sub.loan ℓ) τ₂) ∨
        (v₁.applySubst sub = .borrowRes (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowRes (sub.loan ℓ) τ₂) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact StateRelHLLC.borrowCongr hv' (State.lookup_applySubst_of_eq hinj hlook)
      (State.update_applySubst hinj hupd) hty
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)

theorem EnvState.findAbs?_applySubst {sub : IdSubst} (hinj : Function.Injective sub.absId)
    (S : EnvState) (absId : AbsId) :
    (S.applySubst sub).findAbs? (sub.absId absId) = (S.findAbs? absId).map (RegionAbs.applySubst sub) :=
  State.findAbs?_applySubst hinj S.Ω absId

private theorem StateRelEnv.applySubst_aux {sub : IdSubst} (hinj : sub.Injective)
    (P : EnvState → Prop)
    (hP_step : ∀ {S₀ S₁ : EnvState}, StateRelEnv S₀ S₁ → P S₀ → P S₁)
    (hP_shr : ∀ {S : EnvState}, P S → S.Ω.SharedLoansPreserved sub)
    {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r) (hP : P S_l) :
    StateRelEnv (S_l.applySubst sub) (S_r.applySubst sub) := by
  induction hrel with
  | refl S => exact StateRelEnv.refl (S.applySubst sub)
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    refine StateRelEnv.envEquiv (fun σ' hnot => ?_) (fun A' hA' => ?_) (fun id' w' hget' hnb' => ?_) (fun idx => ?_)
    · simp only [State.FreshSym, Classical.not_not] at hnot
      have hex : ∃ σ, sub.sym σ = σ' ∧ ¬ Ω.FreshSym σ := by
        rcases hnot with ⟨id', w', hg', hc'⟩ | ⟨B', hB', hc'⟩
        · obtain ⟨id, w, _, hg, rfl⟩ := State.applySubst_apply_of_some hinj hg'
          obtain ⟨σ, rfl, hc⟩ := Val.containsSym_of_applySubst hc'
          exact ⟨σ, rfl, fun hf => hf (.inl ⟨id, w, hg, hc⟩)⟩
        · simp only [State.applySubst_abs, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          obtain ⟨σ, rfl, hc⟩ := RegionAbs.containsSym_of_applySubst hc'
          exact ⟨σ, rfl, fun hf => hf (.inr ⟨B, hB, hc⟩)⟩
      obtain ⟨σ, rfl, hn⟩ := hex
      obtain ⟨hv, h₀, h₁⟩ := hsym σ hn
      exact ⟨hv.applySubst sub,
        by simpa [h₀] using HLLCEnv.lookup?_applySubst hinj ρ₀ (symVar σ),
        by simpa [h₁] using HLLCEnv.lookup?_applySubst hinj ρ₁ (symVar σ)⟩
    · simp only [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs A hA
      refine ⟨sub.applyHLLCVar x₀, b₀.applySubst sub, sub.applyHLLCVar x₁, b₁.applySubst sub, ?_, ?_, ?_⟩
      · simpa [RegionAbs.applySubst_absId, h₀] using HLLCEnv.lookup?_applySubst hinj ρ₀ (backVar A.absId)
      · simpa [RegionAbs.applySubst_absId, h₁] using HLLCEnv.lookup?_applySubst hinj ρ₁ (backVar A.absId)
      · exact (ClosureEquiv.renameVars_iff hinj.applyHLLCVar (.lam x₀ b₀) (.lam x₁ b₁)).mpr hcl
    · obtain ⟨id, w, rfl, hg, rfl⟩ := State.applySubst_apply_of_some hinj hget'
      rw [Val.isBot_applySubst] at hnb'
      obtain ⟨hv₀, hv₁, h₀, h₁, hag⟩ := hlive id w hg hnb'
      refine ⟨hv₀.applySubst sub, hv₁.applySubst sub, ?_, ?_, ?_⟩
      · simpa [IdSubst.applyHLLCVar_identToHLLC, h₀] using HLLCEnv.lookup?_applySubst hinj ρ₀ (identToHLLC id)
      · simpa [IdSubst.applyHLLCVar_identToHLLC, h₁] using HLLCEnv.lookup?_applySubst hinj ρ₁ (identToHLLC id)
      · exact ValLiveAgree.renameVars_applySubst sub.applyHLLCVar sub hag
    · have h₀ := HLLCEnv.lookup?_applySubst hinj ρ₀ (tmpVar idx)
      have h₁ := HLLCEnv.lookup?_applySubst hinj ρ₁ (tmpVar idx)
      simp only [IdSubst.applyHLLCVar_tmpVar] at h₀ h₁
      rw [h₀, h₁, htmp idx]
  | trans h₀₁ _ ih₁ ih₂ =>
    exact StateRelEnv.trans (ih₁ hP) (ih₂ (hP_step h₀₁ hP))
  | @toSymbolic S_l Ω_r h v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    have hlook' : (S_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) :=
      State.lookup_applySubst_of_eq hinj hlook
    have heval' := heval.applySubst hinj (hP_shr hP)
    simp only [EnvState.stepTo_applySubst, ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    exact StateRelEnv.toSymbolic hlook' (by simpa using hplain) (hfresh.applySubst hinj)
      (State.update_applySubst hinj hupd) heval' (by simpa using hsize) (by simp [hty])
      ((Hole.uniqueAbsIn_applySubst hinj h S_l.Ω).mpr huniq)
  | @moveValue S_l Ω₁ h v u τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hshr_r := hP_shr (hP_step (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty) hP)
    rw [EnvState.Ω_stepTo] at hshr_r
    have hlook' : (S_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω₁.applySubst_apply hinj (.unnamed u)
    have href' := href.applySubst hinj hshr_r
    simp only [State.applySubst_set hinj, IdSubst.applyIdent_unnamed,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at href'
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    exact StateRelEnv.moveValue hlook' (by simpa using hnoOuter) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (State.update_applySubst hinj hupd) hfresh'
      (heval.applySubst hinj (hP_shr hP)) href' (by simpa using hsize)
      (by simpa using hnotBot) (by simpa using hty)
  | @toAbs S_l u v As e_src ρ_out hlook hsrc htoAbs _ hfresh =>
    have hlook' : (S_l.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      simpa [hlook] using S_l.Ω.applySubst_apply hinj (.unnamed u)
    have htoAbs' := htoAbs.applySubst hinj
    simp only [← HLLCEnv.erase_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at htoAbs'
    have hfresh' : ∀ A' ∈ As.map (RegionAbs.applySubst sub), (S_l.applySubst sub).FreshAbsId A'.absId := by
      intro A' hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact (hfresh A hA).applySubst hinj
    simp only [EnvState.stepTo_applySubst, State.applySubst_pushAbsList,
      State.applySubst_erase hinj, IdSubst.applyIdent_unnamed]
    exact StateRelEnv.toAbs hlook' (hsrc.applySubst hinj) htoAbs' htoAbs'.toToAbs.nodup_absId hfresh'
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀' : (S_l.applySubst sub).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA₀]
    have hA₁' : (S_l.applySubst sub).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA₁]
    have hne' : (A₀.applySubst sub).absId ≠ (A₁.applySubst sub).absId := fun h => hne (hinj.absId h)
    have huniq₀' : (S_l.applySubst sub).UniqueAbsAt (A₀.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A₀.absId).mpr huniq₀
    have huniq₁' : (S_l.applySubst sub).UniqueAbsAt (A₁.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A₁.absId).mpr huniq₁
    have hfreshAbs' : (((S_l.applySubst sub).Ω.removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
        (A.applySubst sub).absId := by
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hfreshAbs.applySubst hinj
    have hnoDupShr' : ∀ ℓ' : Loan, (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
        ¬ (((S_l.applySubst sub).Ω.removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using
        State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂)
    have hnoDupMut' : ∀ ℓ' : Loan, (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
        (((S_l.applySubst sub).Ω.removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      exact ⟨by simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf.applySubst hinj,
        by rwa [RegionAbs.containsLoan_applySubst hinj.loan]⟩
    simp only [EnvState.stepTo_applySubst, State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId]
    simpa [RegionAbs.applySubst_absId] using StateRelEnv.mergeAbs hA₀' hA₁' hne' (hmerge.applySubst hinj)
      huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut'
  | @clearAbs S_l A hA hempty huniq =>
    have hA' : (S_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have huniq' : (S_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A.absId).mpr huniq
    simp only [EnvState.stepTo_applySubst, State.applySubst_removeAbs hinj.absId,
      ← HLLCEnv.erase_applySubst hinj, IdSubst.applyHLLCVar_backVar]
    simpa [RegionAbs.applySubst_absId] using StateRelEnv.clearAbs hA' (by simp [RegionAbs.applySubst, hempty]) huniq'
  | @freshMutLoan S_l Ω₁ h v ℓ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hshr_r := hP_shr (hP_step (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty) hP)
    rw [EnvState.Ω_stepTo] at hshr_r
    have hlook' : (S_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfreshAnon] using Ω₁.applySubst_apply hinj (.unnamed u)
    have href' := href.applySubst hinj hshr_r
    simp only [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, Val.applySubst,
      initFreshMutLoanRootEnv_applySubst hinj, ← HLLCEnv.setOpt_applySubst hinj,
      IdSubst.applyHLLCVar_anonVar] at href'
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed, Val.applySubst]
    exact StateRelEnv.freshMutLoan hlook' (hfreshLoan.applySubst hinj) (State.update_applySubst hinj hupd)
      hfreshAnon' (heval.applySubst hinj (hP_shr hP)) href' (by simpa using hsize)
      (by simpa using hnotInShr) (by simpa using hnotInAbs) (by simpa using hty)
  | @freshSharedLoan S_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hlook' : (S_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hnotLoanShr' : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    have hnotStepShr' : ∀ h', h.applySubst sub ≠ .step h' .loanShr := by
      intro h' heq; cases h with
      | id _ | abs _ _ => cases heq
      | step h₀ δ => cases δ <;> simp [Hole.applySubst] at heq; exact hnotStepShr h₀ rfl
    exact StateRelEnv.freshSharedLoan hlook' (hfreshLoan.applySubst hinj) (State.update_applySubst hinj hupd)
      hnotLoanShr' ((Hole.uniqueAbsIn_applySubst hinj h S_l.Ω).mpr huniq) hnotStepShr' (by simpa using hcan)
  | @reborrowMutBorrow S_l Ω₁ h ℓ₀ ℓ₁ v τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hlook' : (S_l.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfreshAnon] using Ω₁.applySubst_apply hinj (.unnamed u)
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed,
      Val.applySubst, ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar]
    exact StateRelEnv.reborrowMutBorrow hlook' (hfreshLoan.applySubst hinj) (State.update_applySubst hinj hupd)
      hfreshAnon' (heval.applySubst hinj (hP_shr hP)) (by simpa using hsize)
      ((Hole.uniqueAbsIn_applySubst hinj h S_l.Ω).mpr huniq) (by simpa using hty)
  | @freshSharedBorrow S_l h ℓ v u τ hv? hlook hfreshAnon heval hty =>
    have hlook' : (S_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hfreshAnon' : (S_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfreshAnon] using S_l.Ω.applySubst_apply hinj (.unnamed u)
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed,
      Val.applySubst, ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar]
    exact StateRelEnv.freshSharedBorrow hlook' hfreshAnon' (heval.applySubst hinj (hP_shr hP)) (by simpa using hty)
  | @absEndSharedLoan S_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact StateRelEnv.absEndSharedLoan (by simpa using hinAbs)
      (State.lookup_applySubst_of_eq hinj hlook)
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
      (State.update_applySubst hinj hupd) (hfreshLoan.applySubst hinj)
      ((Hole.uniqueAbsIn_applySubst hinj h S_l.Ω).mpr huniq)
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    have hA' : (S_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ₁, .borrowShr (sub.loan ℓ) τ₂] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan' : ∃ h_l' v_l', (S_l.applySubst sub).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub, State.lookup_applySubst_of_eq hinj hlook_l⟩
    have huniq' : (S_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A.absId).mpr huniq
    simp only [EnvState.stepTo_applySubst, State.applySubst_updateAbsVals hinj.absId]
    simpa [RegionAbs.applySubst_absId, List.map_append, Val.applySubst] using
      StateRelEnv.absEndDupSharedBorrow hA' hvals' hloan' huniq'
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hlook' : (S_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := State.lookup_applySubst_of_eq hinj hlook
    have hnoMut' : Ω₁.applySubst sub = Ω₂.applySubst sub ∨
        (¬ (Ω₂.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω₂.applySubst sub).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right; intro hnoBor'
        exact (hfn (fun hb => hnoBor' ((Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb))).applySubst hinj
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]; exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (S_l.applySubst sub).Ω.update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [EnvState.applySubst_Ω, hupd_c_sub] at hupd_c'; injection hupd_c' with hEq; subst hEq
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := List.mem_map.mp (Val.allLoansShr_applySubst sub v ▸ hmem')
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁, State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    have hfreshSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (S_l.applySubst sub).FreshLoan p.2 := by
      intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact (hfreshSplits p₀ hp₀).applySubst hinj
    have hneSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)), p.2 ≠ sub.loan ℓ₁ := by
      intro p hp heq; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact hneSplits p₀ hp₀ (hinj.loan heq)
    have hnodupSplits' : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hmap : (splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd = (splits.map Prod.snd).map sub.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]; exact nodup_map_of_injective hinj.loan hnodupSplits
    simp only [EnvState.stepTo_applySubst, State.applySubst_pushAbs, ← HLLCEnv.set_applySubst hinj,
      bindValSymsOptEnv_applySubst hinj, IdSubst.applyHLLCVar_backVar]
    have hstep := StateRelEnv.reborrowSharedLoan (absId := sub.absId absId) (regions := regions)
      hlook' (hpart.applySubst hinj) (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj)
      (State.update_applySubst hinj hupd) (State.not_containsLoanShr_applySubst hinj hnoLoanShr)
      (hrew.applySubst hinj) (heval.applySubst hinj (hP_shr hP)) hnoMut' hnodupInner' huniqInner'
      ((Hole.uniqueAbsIn_applySubst hinj h_loan S_l.Ω).mpr huniq)
      hfreshSplits' hneSplits' hnodupSplits' (hrewSplits.applySubst hinj)
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hloan' : (S_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := State.lookup_applySubst_of_eq hinj hloan
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]; exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (S_l.applySubst sub).Ω.update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [EnvState.applySubst_Ω, hupd_c_sub] at hupd_c'; injection hupd_c' with hEq; subst hEq
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := List.mem_map.mp (Val.allLoansShr_applySubst sub v ▸ hmem')
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁, State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    have hfreshSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (S_l.applySubst sub).FreshLoan p.2 := by
      intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact (hfreshSplits p₀ hp₀).applySubst hinj
    have hneSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)), p.2 ≠ sub.loan ℓ₁ := by
      intro p hp heq; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact hneSplits p₀ hp₀ (hinj.loan heq)
    have hnodupSplits' : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hmap : (splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd = (splits.map Prod.snd).map sub.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]; exact nodup_map_of_injective hinj.loan hnodupSplits
    simp only [EnvState.stepTo_applySubst, State.applySubst_pushAbs, ← HLLCEnv.set_applySubst hinj,
      bindValSymsOptEnv_applySubst hinj, IdSubst.applyHLLCVar_backVar]
    have hstep := StateRelEnv.reborrowSharedBorrow (absId := sub.absId absId) (regions := regions)
      hloan' (hpart.applySubst hinj) (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj)
      (State.update_applySubst hinj hupd) (hrew.applySubst hinj) (heval.applySubst hinj (hP_shr hP))
      hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan S_l.Ω).mpr huniq)
      hfreshSplits' hneSplits' hnodupSplits' (hrewSplits.applySubst hinj)
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    have hA' : (S_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (S_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A.absId).mpr huniq
    simp only [EnvState.stepTo_applySubst, State.applySubst_updateAbsVals hinj.absId]
    simpa [RegionAbs.applySubst_absId, List.map_append] using
      StateRelEnv.absClearValue hA' (by simpa using hplain) hvals' huniq'
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hA' : (S_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    have huniq' : (S_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A.absId).mpr huniq
    simp only [EnvState.stepTo_applySubst, State.applySubst_updateAbsVals hinj.absId]
    simpa [RegionAbs.applySubst_absId, List.map_append] using
      StateRelEnv.absDeconstructPair hA' hvals' (by simpa using hplain₀) (by simpa using hplain₁) huniq'
  | @absDeconstructSum S_l A w v τ pre suf hA hw hvals hplain huniq =>
    have hA' : (S_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨ w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (S_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A.absId).mpr huniq
    simp only [EnvState.stepTo_applySubst, State.applySubst_updateAbsVals hinj.absId]
    simpa [RegionAbs.applySubst_absId, List.map_append] using
      StateRelEnv.absDeconstructSum hA' hw' hvals' (by simpa using hplain) huniq'
  | @anonValue S_l u v hv? hfreshAnon hclear heval =>
    have hfreshAnon' : (S_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfreshAnon] using S_l.Ω.applySubst_apply hinj (.unnamed u)
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar]
    exact StateRelEnv.anonValue hfreshAnon' (by simpa using hclear) (heval.applySubst hinj (hP_shr hP))
  | @absPerm S_l A vals' hA hperm huniq =>
    have hA' : (S_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have huniq' : (S_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using (State.uniqueAbsAt_applySubst hinj S_l.Ω A.absId).mpr huniq
    rw [EnvState.permAbsVals_applySubst hinj]
    exact StateRelEnv.absPerm hA' (hperm.map (Val.applySubst sub)) huniq'
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    simp only [EnvState.stepTo_applySubst, ← State.substLoan_applySubst hinj]
    exact StateRelEnv.substLoan (hfresh.applySubst hinj) (hvalid.applySubst hinj)
  | @botCongr S_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    exact StateRelEnv.botCongr (State.lookup_applySubst_of_eq hinj hlook)
      (State.update_applySubst hinj hupd) hty ((Hole.uniqueAbsIn_applySubst hinj h S_l.Ω).mpr huniq)
  | @borrowCongr S_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hv' : (v₁.applySubst sub = .borrowShr (sub.loan ℓ) τ₁ ∧ v₂.applySubst sub = .borrowShr (sub.loan ℓ) τ₂) ∨
        (v₁.applySubst sub = .borrowRes (sub.loan ℓ) τ₁ ∧ v₂.applySubst sub = .borrowRes (sub.loan ℓ) τ₂) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact StateRelEnv.borrowCongr hv' (State.lookup_applySubst_of_eq hinj hlook)
      (State.update_applySubst hinj hupd) hty ((Hole.uniqueAbsIn_applySubst hinj h S_l.Ω).mpr huniq)

theorem StateRelEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r) :
    StateRelEnv (S_l.applySubst sub) (S_r.applySubst sub) :=
  hrel.applySubst_aux hinj (fun _ => True) (fun _ _ => trivial)
    (fun _ => State.SharedLoansPreserved.of_orderPreserving hinj hord) trivial

theorem StateRelEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r) (hwf : S_l.WF) :
    StateRelEnv (S_l.applySubst sub) (S_r.applySubst sub) :=
  hrel.applySubst_aux hinj EnvState.WF (fun hr h => hr.preserves_wf h)
    (fun h => State.SharedLoansPreserved.of_uniqueLoanShr hinj h.uniqueLoanShr) hwf

theorem StateRelEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r) (hwf : S_l.WF) :
    StateRelEnv (S_l.applySubst sub) (S_r.applySubst sub) :=
  hrel.applySubst_of_wf hinj hwf

theorem EvalVal.of_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} (hshr : Ω.SharedLoansPreserved sub) {ρ : HLLCEnv}
    {v : Val} {hv'? : Option HLLC.Val}
    (heval : EvalVal (Ω.applySubst sub) (ρ.applySubst sub) (v.applySubst sub) hv'?) :
    ∃ hv?, hv'? = hv?.map (HLLC.Val.applySubst sub) ∧ EvalVal Ω ρ v hv? := by
  generalize hv_eq : v.applySubst sub = v' at heval
  induction heval generalizing v with
  | lit _ =>
    cases v <;> simp [Val.applySubst] at hv_eq; subst hv_eq
    exact ⟨_, rfl, .lit _⟩
  | sym _ _ =>
    cases v with
    | sym σ₀ τ₀ =>
      simp only [Val.applySubst, Val.sym.injEq] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
      exact ⟨ρ.lookup? (symVar σ₀), by simpa using HLLCEnv.lookup?_applySubst hinj ρ (symVar σ₀), .sym σ₀ τ₀⟩
    | _ => simp [Val.applySubst] at hv_eq
  | pair _ _ ih₀ ih₁ =>
    cases v <;> simp [Val.applySubst] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
    obtain ⟨hv₀?, rfl, he₀⟩ := ih₀ rfl
    obtain ⟨hv₁?, rfl, he₁⟩ := ih₁ rfl
    exact ⟨pairHLLCOpt hv₀? hv₁?, by cases hv₀? <;> cases hv₁? <;> rfl, .pair he₀ he₁⟩
  | left _ _ ih =>
    cases v <;> simp [Val.applySubst] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
    obtain ⟨hv?, rfl, he⟩ := ih rfl
    exact ⟨hv?.map .inl, by cases hv? <;> rfl, .left _ he⟩
  | right _ _ ih =>
    cases v <;> simp [Val.applySubst] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
    obtain ⟨hv?, rfl, he⟩ := ih rfl
    exact ⟨hv?.map .inr, by cases hv? <;> rfl, .right _ he⟩
  | borrowMut _ _ ih =>
    cases v <;> simp [Val.applySubst] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
    obtain ⟨hv?, rfl, he⟩ := ih rfl; exact ⟨hv?, rfl, .borrowMut _ he⟩
  | loanShr _ _ ih =>
    cases v <;> simp [Val.applySubst] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
    obtain ⟨hv?, rfl, he⟩ := ih rfl; exact ⟨hv?, rfl, .loanShr _ he⟩
  | borrowShr _ hfind' _ ih =>
    cases v with
    | borrowShr ℓ₀ τ₀ =>
      simp only [Val.applySubst, Val.borrowShr.injEq] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
      rw [hshr ℓ₀] at hfind'
      obtain ⟨w, hfind, hw⟩ := Option.map_eq_some_iff.mp hfind'
      obtain ⟨hv?, rfl, he⟩ := ih hw
      exact ⟨hv?, rfl, .borrowShr τ₀ hfind he⟩
    | _ => simp [Val.applySubst] at hv_eq
  | borrowRes _ hfind' _ ih =>
    cases v with
    | borrowRes ℓ₀ τ₀ =>
      simp only [Val.applySubst, Val.borrowRes.injEq] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩
      rw [hshr ℓ₀] at hfind'
      obtain ⟨w, hfind, hw⟩ := Option.map_eq_some_iff.mp hfind'
      obtain ⟨hv?, rfl, he⟩ := ih hw
      exact ⟨hv?, rfl, .borrowRes τ₀ hfind he⟩
    | _ => simp [Val.applySubst] at hv_eq
  | bot _ =>
    cases v <;> simp [Val.applySubst] at hv_eq; subst hv_eq; exact ⟨none, rfl, .bot _⟩
  | loanMut _ _ =>
    cases v <;> simp [Val.applySubst] at hv_eq; rcases hv_eq with ⟨rfl, rfl⟩; exact ⟨none, rfl, .loanMut _ _⟩
  | ignored _ =>
    cases v <;> simp [Val.applySubst] at hv_eq; subst hv_eq; exact ⟨none, rfl, .ignored _⟩

theorem ValStateRelEnv.applySubst_idVar_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (hvar : sub.var = id)
    {v₀ v₁ : Val} {S₀ S₁ : EnvState} (hrel : ValStateRelEnv v₀ S₀ v₁ S₁) :
    ValStateRelEnv (v₀.applySubst sub) (S₀.applySubst sub) (v₁.applySubst sub) (S₁.applySubst sub) := by
  intro x hv₀'? hv₁'? hx₀' hx₁' hev₀' hev₁'
  have hx₀ : S₀ (.var x) = none := by
    have h := S₀.Ω.applySubst_apply hinj (.var x)
    simp only [IdSubst.applyIdent_var, hvar, id_eq] at h
    change (S₀.Ω.applySubst sub) (.var x) = none at hx₀'
    rw [h] at hx₀'; exact Option.map_eq_none_iff.mp hx₀'
  have hx₁ : S₁ (.var x) = none := by
    have h := S₁.Ω.applySubst_apply hinj (.var x)
    simp only [IdSubst.applyIdent_var, hvar, id_eq] at h
    change (S₁.Ω.applySubst sub) (.var x) = none at hx₁'
    rw [h] at hx₁'; exact Option.map_eq_none_iff.mp hx₁'
  obtain ⟨hv₀?, rfl, hev₀⟩ := EvalVal.of_applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord) hev₀'
  obtain ⟨hv₁?, rfl, hev₁⟩ := EvalVal.of_applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord) hev₁'
  have hstep := (hrel x hv₀? hv₁? hx₀ hx₁ hev₀ hev₁).applySubst_of_orderPreserving hinj hord
  simpa [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_var,
    ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar, hvar] using hstep

/-! ### Lemma D.2: Place Resolution, Read, Copy, Operand/Rvalue Evaluation, and Reorganization under `IdSubst` -/

theorem State.inDom_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (x : Var) :
    (Ω.applySubst sub).inDom (sub.var x) ↔ Ω.inDom x := by
  simp only [State.inDom]
  have happ := Ω.applySubst_apply hinj (.var x)
  simp only [IdSubst.applyIdent_var] at happ
  rw [happ, Option.isSome_map]

theorem ResolvePlace.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    (fun k p h _ => ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base ((Ω.inDom_applySubst hinj _).mpr hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_applySubst_of_eq hinj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hfst)
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_applySubst_of_eq hinj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_applySubst_of_eq hinj hlook) (State.lookup_applySubst_of_eq hinj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_applySubst_of_eq hinj hlook)

theorem ResolvePlaceIn.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub) := by
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    (fun k p h _ => ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base ((Ω.inDom_applySubst hinj _).mpr hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_applySubst_of_eq hinj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hfst)
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_applySubst_of_eq hinj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_applySubst_of_eq hinj hlook) (State.lookup_applySubst_of_eq hinj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_applySubst_of_eq hinj hlook)

theorem ResolvePlace.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.applySubst sub) k p (h.applySubst sub) := by
  have h' := hres.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem ReadPlace.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.applySubst sub) k (p.renameVars sub.var) (v.applySubst sub) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hsize)

theorem ReadPlace.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.applySubst sub) k p (v.applySubst sub) := by
  have h' := hread.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem CopyVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω.applySubst sub) (v.applySubst sub) (v'.applySubst sub) := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ τ => exact CopyVal.sharedBorrow (sub.loan ℓ) τ
  | sharedLoan _ ih => exact CopyVal.sharedLoan ih
  | sumLeft _ ih => exact CopyVal.sumLeft ih
  | sumRight _ ih => exact CopyVal.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyVal.pair ih₀ ih₁ (fun σ' hv₀' => ?_)
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hv₀
  | sym hm hfresh => exact CopyVal.sym hm (hfresh.applySubst hinj)

theorem EvalOp.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    EvalOp m (Ω.applySubst sub) (op.renameVars sub.var) (v.applySubst sub) (Ω'.applySubst sub) := by
  induction heval with
  | @move Ω Ω' p h v hres hlook hvalid hupd hsize =>
    have hupd' := State.update_applySubst hinj hupd
    simp only [Val.applySubst, ← Place.ty_renameVars sub.var p] at hupd'
    exact EvalOp.move (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) hupd' (by simpa using hsize)
  | copy hread hcopy =>
    exact EvalOp.copy (hread.applySubst hinj) (hcopy.applySubst hinj)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft ih
  | sumRight _ ih =>
    exact EvalOp.sumRight ih
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ _ _ hdisj ih₀ ih₁ =>
    refine EvalOp.pair ih₀ ih₁ ?_
    intro σ' hv₀' hno'
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    have hno : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
      intro id w hid
      have happ : (Ω₁.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
        simp [State.applySubst_apply hinj, hid]
      rw [← Val.containsSym_applySubst hinj.sym]
      exact hno' (sub.applyIdent id) (w.applySubst sub) happ
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hv₀ hno

theorem EvalOp.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    EvalOp m (Ω.applySubst sub) op (v.applySubst sub) (Ω'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Operand.renameVars_id] at h'

theorem SharedLoanStep.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω.applySubst sub) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) := by
  rcases hstep with ⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩
  · exact Or.inl ⟨v''.applySubst sub, rfl, rfl⟩
  · refine Or.inr ⟨?_, hfresh.applySubst hinj, rfl⟩
    intro ℓ₀ v'' heq
    cases v <;> simp [Val.applySubst] at heq
    rename_i ℓ₁ w
    exact hne ℓ₁ w rfl

theorem EvalRval.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') :
    EvalRval m (Ω.applySubst sub) (rv.renameVars sub.var) (v.applySubst sub) (Ω'.applySubst sub) := by
  induction heval with
  | op heval =>
    exact EvalRval.op (heval.applySubst hinj)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    exact EvalRval.mutBorrow (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hfresh.applySubst hinj) (State.update_applySubst hinj hupd)
      (by simpa using hsize) (by rw [Val.applySubst_ty]; exact hty)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    have hstep := EvalRval.sharedBorrow (m := m) (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
    simpa [Rval.renameVars, Val.applySubst] using hstep
  | reservedBorrow hres hlook hvalid hloan hupd =>
    have hstep := EvalRval.reservedBorrow (m := m) (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
    simpa [Rval.renameVars, Val.applySubst] using hstep
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.applySubst hinj)
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.applySubst hinj)
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | unOpNegSym hm heval hfresh =>
    exact EvalRval.unOpNegSym hm (heval.applySubst hinj) (hfresh.applySubst hinj)
  | unOpNotSym hm heval hfresh =>
    exact EvalRval.unOpNotSym hm (heval.applySubst hinj) (hfresh.applySubst hinj)
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpArithSym hm hbop (heval₀.applySubst hinj) (heval₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpCmpSym hm hbop (heval₀.applySubst hinj) (heval₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)

theorem EvalRval.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') :
    EvalRval m (Ω.applySubst sub) rv (v.applySubst sub) (Ω'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Rval.renameVars_id] at h'

theorem CopyValEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') :
    CopyValEnv m (S.applySubst sub) (v.applySubst sub) (v'.applySubst sub) (ρ'.applySubst sub) := by
  induction hcopy with
  | scalar S l => exact CopyValEnv.scalar (S.applySubst sub) l
  | sharedBorrow S ℓ τ => exact CopyValEnv.sharedBorrow (S.applySubst sub) (sub.loan ℓ) τ
  | sharedLoan _ ih => exact CopyValEnv.sharedLoan ih
  | sumLeft _ ih => exact CopyValEnv.sumLeft ih
  | sumRight _ ih => exact CopyValEnv.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyValEnv.pair ih₀ ih₁ (fun σ' h₀ => ?_)
    obtain ⟨σ, rfl, hσ₀⟩ := Val.containsSym_of_applySubst h₀
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hσ₀
  | @sym S σ σ' τ hv hm hfresh hlook_ρ =>
    have hlook' : (S.applySubst sub).ρ.lookup? (symVar (sub.sym σ)) = some (hv.applySubst sub) := by
      simpa [hlook_ρ] using HLLCEnv.lookup?_applySubst hinj S.ρ (symVar σ)
    simp only [Val.applySubst, ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    exact CopyValEnv.sym hm (hfresh.applySubst hinj) hlook'

theorem EvalOpEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S op v S') :
    EvalOpEnv m (S.applySubst sub) (op.renameVars sub.var) (v.applySubst sub) (S'.applySubst sub) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    exact EvalOpEnv.move (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid)
      (by simpa [Place.ty_renameVars, Val.applySubst] using State.update_applySubst hinj hupd)
      (by simpa [Place.ty_renameVars] using hsize)
  | copy hread hcopy =>
    exact EvalOpEnv.copy (hread.applySubst hinj) (hcopy.applySubst hinj)
  | const l => exact EvalOpEnv.const l
  | sumLeft _ ih => exact EvalOpEnv.sumLeft ih
  | sumRight _ ih => exact EvalOpEnv.sumRight ih
  | @pair S₀ S₁ S₂ op₀ op₁ v₀ v₁ _ _ hdisj ih₀ ih₁ =>
    refine EvalOpEnv.pair ih₀ ih₁ (fun σ' hv₀ henv => ?_)
    obtain ⟨σ, rfl, hσ₀⟩ := Val.containsSym_of_applySubst hv₀
    rw [Val.containsSym_applySubst hinj.sym]
    refine hdisj σ hσ₀ (fun id w hid => ?_)
    have happ := S₁.Ω.applySubst_apply hinj id
    rw [hid, Option.map_some] at happ
    simpa [Val.containsSym_applySubst hinj.sym] using henv (sub.applyIdent id) (w.applySubst sub) happ

theorem EvalOpEnv.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S op v S') :
    EvalOpEnv m (S.applySubst sub) op (v.applySubst sub) (S'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Operand.renameVars_id] at h'

theorem SharedLoanStepEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {S : EnvState} {v v' : Val} {ℓ : Loan}
    (hloan : SharedLoanStepEnv S v v' ℓ) :
    SharedLoanStepEnv (S.applySubst sub) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) :=
  SharedLoanStep.applySubst hinj hloan

theorem EvalVal.applySubst_of_isIntOrSymInt {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (hv : v.isIntOrSymInt = Bool.true) (hev : EvalVal Ω ρ v hv?) :
    EvalVal (Ω.applySubst sub) (ρ.applySubst sub) (v.applySubst sub) (hv?.map (HLLC.Val.applySubst sub)) := by
  cases v <;> simp [Val.isIntOrSymInt] at hv
  case lit l =>
    cases hev; exact .lit l
  case sym σ τ =>
    cases hev
    have hlook := HLLCEnv.lookup?_applySubst hinj ρ (symVar σ)
    simp only [IdSubst.applyHLLCVar_symVar] at hlook
    rw [← hlook]
    exact .sym (sub.sym σ) τ

theorem EvalRvalEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv m S rv v S') :
    EvalRvalEnv m (S.applySubst sub) (rv.renameVars sub.var) (v.applySubst sub) (S'.applySubst sub) := by
  cases heval with
  | op hop => exact EvalRvalEnv.op (hop.applySubst hinj)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    exact EvalRvalEnv.mutBorrow (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hfresh.applySubst hinj) (State.update_applySubst hinj hupd)
      (by simpa using hsize) (by simpa using hty)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    simpa [Rval.renameVars, Val.applySubst, Val.applySubst_ty] using
      EvalRvalEnv.sharedBorrow (S := S.applySubst sub) (hres.applySubst hinj)
        (State.lookup_applySubst_of_eq hinj hlook)
        (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
        ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    simpa [Rval.renameVars, Val.applySubst, Val.applySubst_ty] using
      EvalRvalEnv.reservedBorrow (S := S.applySubst sub) (hres.applySubst hinj)
        (State.lookup_applySubst_of_eq hinj hlook)
        (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
  | unOpNeg hop => exact EvalRvalEnv.unOpNeg (hop.applySubst hinj)
  | unOpNot hop => exact EvalRvalEnv.unOpNot (hop.applySubst hinj)
  | binOpAdd h₀ h₁ => exact EvalRvalEnv.binOpAdd (h₀.applySubst hinj) (h₁.applySubst hinj)
  | binOpSub h₀ h₁ => exact EvalRvalEnv.binOpSub (h₀.applySubst hinj) (h₁.applySubst hinj)
  | binOpMul h₀ h₁ => exact EvalRvalEnv.binOpMul (h₀.applySubst hinj) (h₁.applySubst hinj)
  | binOpLe h₀ h₁ => exact EvalRvalEnv.binOpLe (h₀.applySubst hinj) (h₁.applySubst hinj)
  | binOpEq h₀ h₁ => exact EvalRvalEnv.binOpEq (h₀.applySubst hinj) (h₁.applySubst hinj)
  | @unOpNegSym S' o σ σ' hm hop hfresh =>
    have hlook : (S'.applySubst sub).ρ.lookup? (symVar (sub.sym σ)) =
        (S'.ρ.lookup? (symVar σ)).map (HLLC.Val.applySubst sub) := by
      simpa [EnvState.applySubst] using HLLCEnv.lookup?_applySubst hinj S'.ρ (symVar σ)
    have hstep := EvalRvalEnv.unOpNegSym hm (hop.applySubst hinj) (hfresh.applySubst hinj)
    rw [hlook] at hstep
    simp only [Rval.renameVars, Val.applySubst, EnvState.stepTo_applySubst,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    cases h_lk : S'.ρ.lookup? (symVar σ) with
    | none =>
      rw [h_lk] at hstep
      simpa [EnvState.applySubst, defaultHLLCVal_applySubst] using hstep
    | some w =>
      rw [h_lk] at hstep
      simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalUnOp_renameVars] at hstep ⊢
      cases h_op : HLLC.evalUnOp .neg w <;>
        simpa [EnvState.applySubst, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep
  | @unOpNotSym S' o σ σ' hm hop hfresh =>
    have hlook : (S'.applySubst sub).ρ.lookup? (symVar (sub.sym σ)) =
        (S'.ρ.lookup? (symVar σ)).map (HLLC.Val.applySubst sub) := by
      simpa [EnvState.applySubst] using HLLCEnv.lookup?_applySubst hinj S'.ρ (symVar σ)
    have hstep := EvalRvalEnv.unOpNotSym hm (hop.applySubst hinj) (hfresh.applySubst hinj)
    rw [hlook] at hstep
    simp only [Rval.renameVars, Val.applySubst, EnvState.stepTo_applySubst,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    cases h_lk : S'.ρ.lookup? (symVar σ) with
    | none =>
      rw [h_lk] at hstep
      simpa [EnvState.applySubst, defaultHLLCVal_applySubst] using hstep
    | some w =>
      rw [h_lk] at hstep
      simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalUnOp_renameVars] at hstep ⊢
      cases h_op : HLLC.evalUnOp .not w <;>
        simpa [EnvState.applySubst, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep
  | @binOpArithSym S₁ S₂ bop o₀ o₁ v₀ v₁ σ' hv₀? hv₁? hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    have hstep := EvalRvalEnv.binOpArithSym hm hbop (h₀.applySubst hinj) (h₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)
      (hev₀.applySubst_of_isIntOrSymInt hinj hv₀) (hev₁.applySubst_of_isIntOrSymInt hinj hv₁)
    simp only [Rval.renameVars, Val.applySubst, EnvState.stepTo_applySubst,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    cases hv₀? <;> cases hv₁? <;>
      try (simpa [EnvState.applySubst, defaultHLLCVal_applySubst] using hstep)
    rename_i w₀ w₁
    simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalBinOp_renameVars] at hstep ⊢
    cases h_op : HLLC.evalBinOp (translateBinOp bop) w₀ w₁ <;>
      simpa [EnvState.applySubst, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep
  | @binOpCmpSym S₁ S₂ bop o₀ o₁ v₀ v₁ σ' hv₀? hv₁? hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    have hstep := EvalRvalEnv.binOpCmpSym hm hbop (h₀.applySubst hinj) (h₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)
      (hev₀.applySubst_of_isIntOrSymInt hinj hv₀) (hev₁.applySubst_of_isIntOrSymInt hinj hv₁)
    simp only [Rval.renameVars, Val.applySubst, EnvState.stepTo_applySubst,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    cases hv₀? <;> cases hv₁? <;>
      try (simpa [EnvState.applySubst, defaultHLLCVal_applySubst] using hstep)
    rename_i w₀ w₁
    simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalBinOp_renameVars] at hstep ⊢
    cases h_op : HLLC.evalBinOp (translateBinOp bop) w₀ w₁ <;>
      simpa [EnvState.applySubst, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep

theorem EvalRvalEnv.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv m S rv v S') :
    EvalRvalEnv m (S.applySubst sub) rv (v.applySubst sub) (S'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Rval.renameVars_id] at h'

theorem EvalArgsEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S ops vs S') :
    EvalArgsEnv m (S.applySubst sub) (ops.map (Operand.renameVars sub.var))
      (vs.map (Val.applySubst sub)) (S'.applySubst sub) := by
  induction hargs with
  | nil S => exact EvalArgsEnv.nil (S.applySubst sub)
  | cons hhead _ ih => exact EvalArgsEnv.cons (hhead.applySubst hinj) ih

theorem EvalArgsEnv.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S ops vs S') :
    EvalArgsEnv m (S.applySubst sub) ops (vs.map (Val.applySubst sub)) (S'.applySubst sub) := by
  have h' := hargs.applySubst hinj
  have hmap : ops.map (Operand.renameVars sub.var) = ops := by
    clear hargs h'
    have hid : (id : Var → Var) = (fun x => x) := rfl
    rw [hvar, hid]
    induction ops with
    | nil => rfl
    | cons op tl ih => rw [List.map_cons, Operand.renameVars_id op, ih]
  rwa [hmap] at h'

theorem ReleaseAbsValsHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ReleaseAbsValsHLLC (Ω.applySubst sub) (vs.map (Val.applySubst sub)) (Ω'.applySubst sub)
      (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ)))
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ))) := by
  induction hrel with
  | nil Ω => exact ReleaseAbsValsHLLC.nil (Ω.applySubst sub)
  | plain hplain _ ih => exact ReleaseAbsValsHLLC.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ τ vs u pairs shrPairs hfresh _ ih =>
    have hfresh' : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω.applySubst_apply hinj (.unnamed u)
    rw [State.applySubst_set hinj] at ih
    exact ReleaseAbsValsHLLC.sharedBorrow hfresh' ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ pairs shrPairs hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon' : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfreshAnon] using Ω.applySubst_apply hinj (.unnamed u)
    rw [State.applySubst_set hinj] at ih
    exact ReleaseAbsValsHLLC.mutBorrow hfreshAnon' (hfreshSym.applySubst hinj) ih
      (by simpa using hsize) (by simp [hty]) (by simpa using hv')

theorem BindShrReleasesHLLC.applySubst {sub : IdSubst}
    {Ω_rem : State} (hshr : Ω_rem.SharedLoansPreserved sub)
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_out : HLLC.Expr}
    (hb : BindShrReleasesHLLC Ω_rem shrPairs k k_out) :
    BindShrReleasesHLLC (Ω_rem.applySubst sub)
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ)))
      (k.applySubst sub) (k_out.applySubst sub) := by
  induction hb with
  | nil k => exact .nil (k.applySubst sub)
  | cons he _ ih =>
    simpa [HLLC.Expr.applySubst_letIn] using BindShrReleasesHLLC.cons (he.applySubst hshr) ih

theorem bindReleaseTupleEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) :
    (bindReleaseTupleEnv ρ pairs hv?).applySubst sub =
      bindReleaseTupleEnv (ρ.applySubst sub)
        (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ)))
        (hv?.map (HLLC.Val.applySubst sub)) := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    cases rest with
    | nil =>
      cases hv? <;> simp [bindReleaseTupleEnv, ← HLLCEnv.set_applySubst hinj, defaultHLLCVal_applySubst]
    | cons p₁ rs =>
      cases hv? with
      | none =>
        simpa [bindReleaseTupleEnv, ← HLLCEnv.set_applySubst hinj, defaultHLLCVal_applySubst] using
          ih ((ρ.set (symVar σ) (defaultHLLCVal τ)).set (anonVar u) (defaultHLLCVal τ)) none
      | some hv =>
        cases hv with
        | pair v₀ v_rest =>
          simpa [bindReleaseTupleEnv, ← HLLCEnv.set_applySubst hinj] using
            ih ((ρ.set (symVar σ) v₀).set (anonVar u) v₀) (some v_rest)
        | lit _ | inl _ | inr _ | lam _ _ =>
          simpa [bindReleaseTupleEnv, ← HLLCEnv.set_applySubst hinj, defaultHLLCVal_applySubst] using
            ih ((ρ.set (symVar σ) (defaultHLLCVal τ)).set (anonVar u) (defaultHLLCVal τ)) none

theorem BindShrReleasesEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_rem : State} (hshr : Ω_rem.SharedLoansPreserved sub)
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (hb : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out) :
    BindShrReleasesEnv (Ω_rem.applySubst sub)
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ)))
      (ρ.applySubst sub) (ρ_out.applySubst sub) := by
  induction hb with
  | nil ρ => exact .nil (ρ.applySubst sub)
  | @cons u ℓ τ _ ρ _ hv? heval _ ih =>
    rw [← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at ih
    exact .cons (heval.applySubst hinj hshr) ih

theorem ApplyReleaseAbsValsEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_rem : State} (hshr : Ω_rem.SharedLoansPreserved sub)
    {absId : AbsId} {ρ ρ_out : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (happ : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ_out) :
    ApplyReleaseAbsValsEnv (Ω_rem.applySubst sub) (sub.absId absId) (ρ.applySubst sub)
      (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ)))
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ)))
      (ρ_out.applySubst sub) := by
  cases happ with
  | @mk hv_out? _ heval hb =>
    have heval' := (EvalPureHLLC.renameVars_iff hinj.applyHLLCVar _ hv_out?).mpr heval
    change EvalPureHLLC (((HLLC.Expr.app (.var (backVar absId)) (.val (.lit .unit))).substMany ρ).applySubst sub)
      (hv_out?.map (HLLC.Val.applySubst sub)) at heval'
    simp only [HLLC.Expr.applySubst_substMany hinj, HLLC.Expr.applySubst_app,
      HLLC.Expr.applySubst_var, IdSubst.applyHLLCVar_backVar, HLLC.Expr.applySubst_val,
      HLLC.Val.applySubst_lit] at heval'
    have hb' := hb.applySubst hinj hshr
    rw [bindReleaseTupleEnv_applySubst hinj, ← HLLCEnv.erase_applySubst hinj, IdSubst.applyHLLCVar_backVar] at hb'
    exact .mk heval' hb'

private theorem zip_loans_expr_tmpVars_applySubst (sub : IdSubst)
    (loans : List (Loan × HLLC.Ty)) (xs : List Var)
    (hvars : ∀ x ∈ xs, sub.applyHLLCVar x = x) :
    (((loans.zip xs).map (fun (q, x) => (q, HLLC.Expr.var x))).map
      (fun (q, e) => ((sub.loan q.1, q.2), e.applySubst sub))) =
      (((loans.map (fun (ℓ, τ) => (sub.loan ℓ, τ))).zip xs).map (fun (q, x) => (q, HLLC.Expr.var x))) := by
  induction loans generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs' =>
      rcases p with ⟨ℓ, τ⟩
      simp only [List.map_cons, List.zip_cons_cons, HLLC.Expr.applySubst_var, hvars x (.head _)]
      exact congrArg _ (ih xs' (fun y hy => hvars y (.tail _ hy)))

theorem mkReorgEndMutClosureBody_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (absId : AbsId) (A A' : RegionAbs) (ℓ : Loan) (τ : Ty) (e_v : HLLC.Expr) :
    (mkReorgEndMutClosureBody absId A A' ℓ τ e_v).applySubst sub =
      mkReorgEndMutClosureBody (sub.absId absId) (A.applySubst sub) (A'.applySubst sub)
        (sub.loan ℓ) τ (e_v.applySubst sub) := by
  unfold mkReorgEndMutClosureBody
  have hvars : ∀ x ∈ (List.range A'.numLoansMut).map (fun j => tmpVar (1 + j)),
      sub.applyHLLCVar x = x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; simp
  have hmap_id : ((List.range A'.numLoansMut).map (fun j => tmpVar (1 + j))).map sub.applyHLLCVar =
      (List.range A'.numLoansMut).map (fun j => tmpVar (1 + j)) := by simp [List.map_map]
  simp only [letTuple_applySubst, RegionAbs.numLoansMut_applySubst, hmap_id,
    HLLC.Expr.applySubst_var, IdSubst.applyHLLCVar_tmpVar, HLLC.Expr.applySubst_app,
    IdSubst.applyHLLCVar_backVar, mkTupleExpr_applySubst, RegionAbs.loansMutTyped_applySubst, List.map_map]
  congr 3; congr 1; funext ⟨ℓ₀, τ₀⟩
  simp only [Function.comp_apply, lookupLoanExpr_applySubst hinj.loan, List.map_cons,
    zip_loans_expr_tmpVars_applySubst sub _ _ hvars]

theorem ApplyReorgEndMutEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} (hshr : Ω.SharedLoansPreserved sub)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {ρ ρ' : HLLCEnv}
    (happ : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ') :
    ApplyReorgEndMutEnv (Ω.applySubst sub) (Ω'.applySubst sub)
      (h_loan.applySubst sub) (h_borrow.applySubst sub) (sub.loan ℓ) τ (v.applySubst sub)
      (ρ.applySubst sub) (ρ'.applySubst sub) := by
  cases happ with
  | @absSome absId idx A A' hv? e_tr hroot hA hA' heval htr =>
    have hroot' : (h_loan.applySubst sub).root = .abs (sub.absId absId) idx := by
      simp [Hole.root_applySubst, hroot, HoleRoot.applySubst]
    have hA_sub : (Ω.applySubst sub).findAbs? (sub.absId absId) = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hA'_sub : (Ω'.applySubst sub).findAbs? (sub.absId absId) = some (A'.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA']
    have hstep := ApplyReorgEndMutEnv.absSome (ℓ := sub.loan ℓ) (τ := τ)
      hroot' hA_sub hA'_sub (heval.applySubst hinj hshr) (htr.applySubst hinj hshr)
    cases hv? <;>
      simpa [← HLLCEnv.set_applySubst hinj, HLLC.Expr.applySubst_substMany hinj,
        mkReorgEndMutClosureBody_applySubst hinj] using hstep
  | @absNone absId idx hroot hnone =>
    have hroot' : (h_loan.applySubst sub).root = .abs (sub.absId absId) idx := by
      simp [Hole.root_applySubst, hroot, HoleRoot.applySubst]
    have hnone' : (Ω.applySubst sub).findAbs? (sub.absId absId) = none ∨
        (Ω'.applySubst sub).findAbs? (sub.absId absId) = none := by
      rcases hnone with h | h
      · exact .inl (by simp [State.findAbs?_applySubst hinj.absId, h])
      · exact .inr (by simp [State.findAbs?_applySubst hinj.absId, h])
    exact .absNone hroot' hnone'
  | envRoot hnotAbs heval =>
    have hnotAbs' : ∀ a idx, (h_loan.applySubst sub).root ≠ .abs a idx := by
      intro a idx heq
      rw [Hole.root_applySubst] at heq
      cases hr : h_loan.root with
      | id _ => rw [hr] at heq; cases heq
      | abs a₀ idx₀ => exact hnotAbs a₀ idx₀ hr
    rw [← applyHoleUpdateEnv_applySubst hinj]
    exact .envRoot hnotAbs' (heval.applySubst hinj hshr)

theorem applyReorgEndMut_applySubst_of_steps {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} (k : HLLC.Expr)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω') :
    (applyReorgEndMut Ω h_loan h_borrow k).applySubst sub =
      applyReorgEndMut (Ω.applySubst sub) (h_loan.applySubst sub) (h_borrow.applySubst sub) (k.applySubst sub) := by
  unfold applyReorgEndMut
  rw [holeToExprStateHLLC_applySubst hinj]
  cases holeToExprStateHLLC Ω h_borrow with
  | none => rfl
  | some e_v =>
    cases h_root : h_loan.root with
    | id id_r =>
      simp only [Option.map_some, Hole.root_applySubst, h_root, HoleRoot.applySubst, holeUpdateExprHLLC_applySubst]
      cases holeUpdateExprHLLC h_loan e_v <;> simp
    | abs absId idx =>
      have hloan' := State.lookup_applySubst_of_eq hinj hloan
      have hbor' := State.lookup_applySubst_of_eq hinj hbor
      have hupd₁' : (Ω.applySubst sub).update (h_borrow.applySubst sub) (.bot (.refMut 0 (v.applySubst sub).ty)) =
          some (Ω₁.applySubst sub) := by
        simpa [Val.applySubst, Val.applySubst_ty] using State.update_applySubst hinj hupd₁
      have hupd₂' := State.update_applySubst hinj hupd₂
      simp only [Option.map_some, Hole.root_applySubst, h_root, HoleRoot.applySubst,
        State.findAbs?_applySubst hinj.absId, hloan, hbor, hloan', hbor', Val.applySubst]
      cases Ω.findAbs? absId with
      | none => rfl
      | some A =>
        simp only [Option.map_some, hupd₁, hupd₂, hupd₁', hupd₂', State.findAbs?_applySubst hinj.absId]
        cases Ω'.findAbs? absId with
        | none => rfl
        | some A' =>
          simp only [Option.map_some, HLLC.Expr.applySubst_letIn, IdSubst.applyHLLCVar_backVar,
            HLLC.Expr.applySubst_lam, IdSubst.applyHLLCVar_tmpVar]
          exact congrArg (fun b => HLLC.Expr.letIn (backVar (sub.absId absId)) (.lam (tmpVar 0) b) (k.applySubst sub))
            (mkReorgEndMutClosureBody_applySubst hinj absId A A' ℓ τ e_v)

theorem applyReorgExpandPair_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (h : Hole) (σ₀ σ₁ : SymId) (k : HLLC.Expr) :
    (applyReorgExpandPair Ω h σ₀ σ₁ k).applySubst sub =
      applyReorgExpandPair (Ω.applySubst sub) (h.applySubst sub) (sub.sym σ₀) (sub.sym σ₁) (k.applySubst sub) := by
  unfold applyReorgExpandPair
  rw [holeToExprStateHLLC_applySubst hinj]
  cases holeToExprStateHLLC Ω h <;> simp

theorem applyReorgEndAbs_applySubst (sub : IdSubst) (A : RegionAbs)
    (pairs : List (Unnamed × SymId × Ty)) (k_shr : HLLC.Expr) :
    (applyReorgEndAbs A pairs k_shr).applySubst sub =
      applyReorgEndAbs (A.applySubst sub)
        (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ)))
        (k_shr.applySubst sub) := by
  unfold applyReorgEndAbs
  rw [letTuple_applySubst]
  have hsym : (pairs.map (fun (_, σ, _) => symVar σ)).map sub.applyHLLCVar =
      (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ))).map (fun (_, σ, _) => symVar σ) := by
    simp [List.map_map]
  have halias : (pairs.foldr (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).applySubst sub =
      (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ))).foldr
        (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) (k_shr.applySubst sub) := by
    induction pairs with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨u, σ, τ⟩; simp [ih]
  simp only [hsym, halias, HLLC.Expr.applySubst_app, HLLC.Expr.applySubst_var,
    IdSubst.applyHLLCVar_backVar, RegionAbs.applySubst_absId, HLLC.Expr.applySubst_val, HLLC.Val.applySubst_lit]

theorem ReorgHLLCM.applySubst {sub : IdSubst} (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k e) :
    ReorgHLLCM m (Ω.applySubst sub) (Ω'.applySubst sub) (k.applySubst sub) (e.applySubst sub) := by
  induction hreorg with
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    rw [applyReorgEndMut_applySubst_of_steps hinj k hloan hbor hupd₁ hupd₂]
    exact ReorgHLLCM.endMutBorrow (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (by simpa [Val.applySubst] using State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂) (by simpa using hsize) (by simpa using hplain_abs)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq) (by simpa using hty)
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' k hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, Or.inl rfl⟩
      · exact ⟨τ_b, Or.inr rfl⟩
    exact ReorgHLLCM.endSharedReservedBorrow (State.lookup_applySubst_of_eq hinj hlook) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs) (State.lookup_applySubst_of_eq hinj hloan)
      (by simpa [Val.applySubst] using State.update_applySubst hinj hupd)
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact ReorgHLLCM.endSharedLoan (State.lookup_applySubst_of_eq hinj hlook)
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor) (State.update_applySubst hinj hupd)
      (fun hin => (hfres_abs (by simpa using hin)).applySubst hinj)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    exact ReorgHLLCM.activateReserved (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_applySubst hinj hclear₁) (State.update_applySubst hinj hclear₂)
      (hnoLoan.applySubst hinj) (State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂) (by simpa using hsize) (by simpa using hty)
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    rw [applyReorgExpandPair_applySubst hinj]
    exact ReorgHLLCM.expandPair hm (State.lookup_applySubst_of_eq hinj hlook)
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) (fun heq => hne (hinj.sym heq))
      (State.update_applySubst hinj hupd) ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | @endAbstraction Ω Ω' A pairs shrPairs k k_shr hm hA hrel hshr huniq =>
    have hA' : (Ω.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hrel' := hrel.applySubst hinj
    have hshr' := hshr.applySubst (State.SharedLoansPreserved.of_orderPreserving hinj hord)
    have huniq' : (Ω.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId] at hrel' hshr'
    rw [applyReorgEndAbs_applySubst]
    simpa [RegionAbs.applySubst_absId] using ReorgHLLCM.endAbstraction hm hA' hrel' hshr' huniq'
  | seq _ _ ih₁ ih₂ => exact ReorgHLLCM.seq ih₁ ih₂
  | none => exact ReorgHLLCM.none

theorem ReorgHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLC Ω Ω' k e) :
    ReorgHLLC (Ω.applySubst sub) (Ω'.applySubst sub) (k.applySubst sub) (e.applySubst sub) :=
  ReorgHLLCM.applySubst hinj hord hreorg

private theorem ReorgEnv.applySubst_aux {sub : IdSubst} (hinj : sub.Injective) {m : SymMode}
    (P : EnvState → Prop)
    (hP_step : ∀ {S₀ S₁ : EnvState}, ReorgEnv m S₀ S₁ → P S₀ → P S₁)
    (hP_shr : ∀ {S : EnvState}, P S → S.Ω.SharedLoansPreserved sub)
    (hP_shr_rem : ∀ {S : EnvState} (a : AbsId), P S → (S.Ω.removeAbs a).SharedLoansPreserved sub)
    {S S' : EnvState} (hreorg : ReorgEnv m S S') (hP : P S) :
    ReorgEnv m (S.applySubst sub) (S'.applySubst sub) := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    exact ReorgEnv.endMutBorrow (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (by simpa [Val.applySubst] using State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂) (happly.applySubst hinj (hP_shr hP))
      (by simpa using hsize) (by simpa using hplain_abs)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq) (by simpa using hty)
  | @endSharedReservedBorrow S Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, Or.inl rfl⟩
      · exact ⟨τ_b, Or.inr rfl⟩
    exact ReorgEnv.endSharedReservedBorrow (State.lookup_applySubst_of_eq hinj hlook) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_applySubst_of_eq hinj hloan)
      (by simpa [Val.applySubst] using State.update_applySubst hinj hupd)
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact ReorgEnv.endSharedLoan (State.lookup_applySubst_of_eq hinj hlook)
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
      (State.update_applySubst hinj hupd)
      (fun hin => (hfres_abs (by simpa using hin)).applySubst hinj)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    have hshr_r := hP_shr (hP_step (ReorgEnv.activateReserved hloan hbor hloanNotAbs hborNotAbs
      hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty) hP)
    rw [EnvState.Ω_stepTo] at hshr_r
    exact ReorgEnv.activateReserved (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_applySubst hinj hclear₁) (State.update_applySubst hinj hclear₂)
      (hnoLoan.applySubst hinj) (State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂) (href.applySubst hinj hshr_r)
      (by simpa using hsize) (by simpa using hty)
  | @expandPair S Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁ hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    have hlook_ρ' : (S.applySubst sub).ρ.lookup? (symVar (sub.sym σ)) =
        some (.pair (hv₀.applySubst sub) (hv₁.applySubst sub)) := by
      simpa [EnvState.applySubst, hlook_ρ] using HLLCEnv.lookup?_applySubst hinj S.ρ (symVar σ)
    simp only [EnvState.stepTo_applySubst, ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    exact ReorgEnv.expandPair hm (State.lookup_applySubst_of_eq hinj hlook) hlook_ρ'
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) (fun heq => hne (hinj.sym heq))
      (State.update_applySubst hinj hupd) ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | @endAbstraction S Ω' A pairs shrPairs ρ' hm hA hrel happly huniq =>
    have hA' : (S.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [EnvState.findAbs?_applySubst hinj.absId, hA]
    have hrel' := hrel.applySubst hinj
    have happly' := happly.applySubst hinj (hP_shr_rem A.absId hP)
    have huniq' : (S.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId] using
        (State.uniqueAbsAt_applySubst hinj S.Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId] at hrel' happly'
    simpa [RegionAbs.applySubst_absId] using ReorgEnv.endAbstraction hm hA' hrel' happly' huniq'
  | seq h₁ _ ih₁ ih₂ => exact ReorgEnv.seq (ih₁ hP) (ih₂ (hP_step h₁ hP))
  | none => exact ReorgEnv.none

theorem ReorgEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {m : SymMode} {S S' : EnvState} (hreorg : ReorgEnv m S S') :
    ReorgEnv m (S.applySubst sub) (S'.applySubst sub) :=
  hreorg.applySubst_aux hinj (fun _ => True) (fun _ _ => trivial)
    (fun _ => State.SharedLoansPreserved.of_orderPreserving hinj hord)
    (fun _ _ => State.SharedLoansPreserved.of_orderPreserving hinj hord) trivial

theorem ReorgEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} (hreorg : ReorgEnv m S S') (hwf : S.WF) :
    ReorgEnv m (S.applySubst sub) (S'.applySubst sub) :=
  hreorg.applySubst_aux hinj EnvState.WF (fun hr h => hr.preserves_wf h)
    (fun h => State.SharedLoansPreserved.of_uniqueLoanShr hinj h.uniqueLoanShr)
    (fun a h => State.SharedLoansPreserved.of_uniqueLoanShr hinj (fun ℓ => (h.uniqueLoanShr ℓ).of_removeAbs a)) hwf

theorem ReorgEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} (hreorg : ReorgEnv m S S') (hwf : S.WF) :
    ReorgEnv m (S.applySubst sub) (S'.applySubst sub) :=
  hreorg.applySubst_of_wf hinj hwf

theorem ReorgStarEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {m : SymMode} {S S' : EnvState} (hreorg : ReorgStarEnv m S S') :
    ReorgStarEnv m (S.applySubst sub) (S'.applySubst sub) := by
  induction hreorg with
  | refl S => exact .refl (S.applySubst sub)
  | step hhead _ ih => exact .step (hhead.applySubst_of_orderPreserving hinj hord) ih

theorem ReorgStarEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} (hreorg : ReorgStarEnv m S S') (hwf : S.WF) :
    ReorgStarEnv m (S.applySubst sub) (S'.applySubst sub) := by
  induction hreorg with
  | refl S => exact .refl (S.applySubst sub)
  | step hhead _ ih => exact .step (hhead.applySubst_of_wf hinj hwf) (ih (hhead.preserves_wf hwf))

/-! ### Lemma D.2 (Continued): Statement Evaluation, Signature Projections, and `BorrowChecks` under `IdSubst` -/

theorem MatchBranch.applySubst (sub : IdSubst) {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) :
    MatchBranch (v.applySubst sub) (s₀.renameVars sub.var) (s₁.renameVars sub.var) (s.renameVars sub.var) := by
  rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
  · refine Or.inl ⟨v'.applySubst sub, τ₁, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl
  · refine Or.inr ⟨v'.applySubst sub, τ₀, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl

theorem MatchBranch.applySubst_idVar (sub : IdSubst) {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) :
    MatchBranch (v.applySubst sub) s₀ s₁ s := by
  rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
  · refine Or.inl ⟨v'.applySubst sub, τ₁, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl
  · refine Or.inr ⟨v'.applySubst sub, τ₀, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl

theorem InitVarsEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {S S' : EnvState} {xs : List (Var × Ty)}
    (hinit : InitVarsEnv S xs S') :
    InitVarsEnv (S.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (S'.applySubst sub) := by
  induction hinit with
  | nil S => exact InitVarsEnv.nil (S.applySubst sub)
  | @cons S S' x τ xs hfresh _ ih =>
    have hfresh' : (S.applySubst sub) (.var (sub.var x)) = none := by
      simpa [hfresh] using S.Ω.applySubst_apply hinj (.var x)
    rw [EnvState.applySubst_set hinj] at ih
    exact InitVarsEnv.cons hfresh' ih

theorem InitVarsEnv.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {S S' : EnvState} {xs : List (Var × Ty)}
    (hinit : InitVarsEnv S xs S') :
    InitVarsEnv (S.applySubst sub) xs (S'.applySubst sub) := by
  have h' := hinit.applySubst hinj
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hinit h'; rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem PassArgsEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgsEnv m S xs ops S') :
    PassArgsEnv m (S.applySubst sub)
      (xs.map (fun (x, τ) => (sub.var x, τ)))
      (ops.map (Operand.renameVars sub.var))
      (S'.applySubst sub) := by
  induction hpass with
  | nil S => exact PassArgsEnv.nil (S.applySubst sub)
  | @cons S₀ S₁ S₂ x τ xs op ops v hv? hop heval hfresh _ hsize hdisj ih =>
    have hfresh' : (S₁.applySubst sub) (.var (sub.var x)) = none := by
      simpa [hfresh] using S₁.Ω.applySubst_apply hinj (.var x)
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_var,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar] at ih
    have hdisj' : ∀ op' ∈ ops.map (Operand.renameVars sub.var), op'.mentionsVar (sub.var x) = Bool.false := by
      intro op' hop'; obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop'
      rw [Operand.mentionsVar_renameVars_of_injective hinj.var]; exact hdisj op₀ hop₀
    exact PassArgsEnv.cons (hop.applySubst hinj)
      (heval.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord))
      hfresh' ih (by simpa using hsize) hdisj'

theorem PassArgsEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgsEnv m S xs ops S') (hwf : S.WF) :
    PassArgsEnv m (S.applySubst sub)
      (xs.map (fun (x, τ) => (sub.var x, τ)))
      (ops.map (Operand.renameVars sub.var))
      (S'.applySubst sub) := by
  induction hpass with
  | nil S => exact PassArgsEnv.nil (S.applySubst sub)
  | @cons S₀ S₁ S₂ x τ xs op ops v hv? hop heval hfresh _ hsize hdisj ih =>
    have hS₁ : S₁.WF := (hop.evalVal_some hwf).1
    have hone : PassArgsEnv m S₀ [(x, τ)] [op]
        (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) hv?)) :=
      .cons hop heval hfresh (.nil _) hsize (fun _ hm => by cases hm)
    have hnext := ih (hone.preserves_wf hwf)
    have hfresh' : (S₁.applySubst sub) (.var (sub.var x)) = none := by
      simpa [hfresh] using S₁.Ω.applySubst_apply hinj (.var x)
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_var,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar] at hnext
    have hdisj' : ∀ op' ∈ ops.map (Operand.renameVars sub.var), op'.mentionsVar (sub.var x) = Bool.false := by
      intro op' hop'; obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop'
      rw [Operand.mentionsVar_renameVars_of_injective hinj.var]; exact hdisj op₀ hop₀
    exact PassArgsEnv.cons (hop.applySubst hinj)
      (heval.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj hS₁.uniqueLoanShr))
      hfresh' hnext (by simpa using hsize) hdisj'

theorem PassArgsEnv.applySubst_idVar_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (hvar : sub.var = id)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgsEnv m S xs ops S') :
    PassArgsEnv m (S.applySubst sub) xs ops (S'.applySubst sub) := by
  have h' := hpass.applySubst_of_orderPreserving hinj hord
  have hmap₁ : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hpass h'; rw [hvar]; induction xs with | nil => rfl | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  have hmap₂ : ops.map (Operand.renameVars sub.var) = ops := by
    clear hpass h'; have hid : (id : Var → Var) = (fun x => x) := rfl; rw [hvar, hid]
    induction ops with | nil => rfl | cons op tl ih => rw [List.map_cons, Operand.renameVars_id op, ih]
  rwa [hmap₁, hmap₂] at h'

theorem PassArgsEnv.applySubst_idVar_of_wf {sub : IdSubst}
    (hinj : sub.Injective) (hvar : sub.var = id)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgsEnv m S xs ops S') (hwf : S.WF) :
    PassArgsEnv m (S.applySubst sub) xs ops (S'.applySubst sub) := by
  have h' := hpass.applySubst_of_wf hinj hwf
  have hmap₁ : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hpass h'; rw [hvar]; induction xs with | nil => rfl | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  have hmap₂ : ops.map (Operand.renameVars sub.var) = ops := by
    clear hpass h'; have hid : (id : Var → Var) = (fun x => x) := rfl; rw [hvar, hid]
    induction ops with | nil => rfl | cons op tl ih => rw [List.map_cons, Operand.renameVars_id op, ih]
  rwa [hmap₁, hmap₂] at h'

theorem DropVarsEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hdrop : DropVarsEnv m S xs S') :
    DropVarsEnv m (S.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (S'.applySubst sub) := by
  induction hdrop with
  | nil S => exact DropVarsEnv.nil (S.applySubst sub)
  | @cons S₀ S₂ Ω₁ x τ xs h v_p u hv_p? hres hlook hoverwrite hupd hfresh heval _ hsize_p ih =>
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω₁.applySubst_apply hinj (.unnamed u)
    simp only [EnvState.stepTo_applySubst, State.applySubst_erase hinj, State.applySubst_set hinj,
      IdSubst.applyIdent_var, IdSubst.applyIdent_unnamed, ← HLLCEnv.erase_applySubst hinj,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar, IdSubst.applyHLLCVar_anonVar] at ih
    exact DropVarsEnv.cons (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd) hfresh'
      (heval.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord))
      ih (by simpa using hsize_p)

theorem DropVarsEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hdrop : DropVarsEnv m S xs S') (hwf : S.WF) :
    DropVarsEnv m (S.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (S'.applySubst sub) := by
  induction hdrop with
  | nil S => exact DropVarsEnv.nil (S.applySubst sub)
  | @cons S₀ S₂ Ω₁ x τ xs h v_p u hv_p? hres hlook hoverwrite hupd hfresh heval _ hsize_p ih =>
    have hone : DropVarsEnv m S₀ [(x, τ)]
        (S₀.stepTo ((Ω₁.set (.unnamed u) v_p).erase (.var x))
          ((S₀.ρ.setOpt (anonVar u) hv_p?).erase (progVar x))) :=
      .cons hres hlook hoverwrite hupd hfresh heval (.nil _) hsize_p
    have hnext := ih (hone.preserves_wf hwf)
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω₁.applySubst_apply hinj (.unnamed u)
    simp only [EnvState.stepTo_applySubst, State.applySubst_erase hinj, State.applySubst_set hinj,
      IdSubst.applyIdent_var, IdSubst.applyIdent_unnamed, ← HLLCEnv.erase_applySubst hinj,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar, IdSubst.applyHLLCVar_anonVar] at hnext
    exact DropVarsEnv.cons (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd) hfresh'
      (heval.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj hwf.uniqueLoanShr))
      hnext (by simpa using hsize_p)

theorem DropVarsEnv.applySubst_idVar_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (hvar : sub.var = id)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} (hdrop : DropVarsEnv m S xs S') :
    DropVarsEnv m (S.applySubst sub) xs (S'.applySubst sub) := by
  have h' := hdrop.applySubst_of_orderPreserving hinj hord
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hdrop h'; rw [hvar]; induction xs with | nil => rfl | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem DropVarsEnv.applySubst_idVar_of_wf {sub : IdSubst}
    (hinj : sub.Injective) (hvar : sub.var = id)
    {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} (hdrop : DropVarsEnv m S xs S') (hwf : S.WF) :
    DropVarsEnv m (S.applySubst sub) xs (S'.applySubst sub) := by
  have h' := hdrop.applySubst_of_wf hinj hwf
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hdrop h'; rw [hvar]; induction xs with | nil => rfl | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem ApplyAssignWriteEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_prev Ω_upd : State} {p : Place} {h : Hole} {v_p : Val} {u : Unnamed} {ρ ρ' : HLLCEnv}
    (hshr_prev : Ω_prev.SharedLoansPreserved sub)
    (hshr_set : (Ω_upd.set (.unnamed u) v_p).SharedLoansPreserved sub)
    (hw : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ') :
    ApplyAssignWriteEnv (Ω_prev.applySubst sub) (Ω_upd.applySubst sub)
      (p.renameVars sub.var) (h.applySubst sub) (v_p.applySubst sub) (sub.unnamed u)
      (ρ.applySubst sub) (ρ'.applySubst sub) := by
  cases hw with
  | isBot hbot href =>
    have href' := href.applySubst hinj hshr_set
    simp only [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, IdSubst.applyIdent_var] at href'
    exact .isBot (by simpa using hbot) (by simpa using href')
  | @notBot hv_p? _ hnotBot heval href =>
    have href' := href.applySubst hinj hshr_set
    simp only [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, IdSubst.applyIdent_var,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at href'
    exact .notBot (by simpa using hnotBot) (heval.applySubst hinj hshr_prev) (by simpa using href')

theorem PopReturnEnv.applySubst_aux {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S₀ S₁ : EnvState} {Ω₂ : State} {retVar : Var} {retTy : Ty} {dest : Place}
    {h : Hole} {v_ret v_p : Val} {u : Unnamed} {ρ' : HLLCEnv}
    (hmove : EvalOpEnv m S₀ (.move (.var retVar retTy)) v_ret S₁)
    (hres : ResolvePlace (S₁.Ω.erase (.var retVar)) .mut dest h)
    (hlook : (S₁.Ω.erase (.var retVar)).lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : (S₁.Ω.erase (.var retVar)).update h v_ret = some Ω₂)
    (hfresh : Ω₂ (.unnamed u) = none)
    (hwrite : ApplyAssignWriteEnv (S₁.Ω.erase (.var retVar)) Ω₂ dest h v_p u
      (S₁.ρ.erase (progVar retVar)) ρ')
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_ret.sizeof = dest.ty.sizeof)
    (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_ret.ty v_p.ty)
    (hshr_prev : (S₁.Ω.erase (.var retVar)).SharedLoansPreserved sub)
    (hshr_set : (Ω₂.set (.unnamed u) v_p).SharedLoansPreserved sub) :
    PopReturnEnv m (S₀.applySubst sub) (sub.var retVar) retTy (dest.renameVars sub.var)
      ((S₁.stepTo (Ω₂.set (.unnamed u) v_p) ρ').applySubst sub) := by
  have hmove' : EvalOpEnv m (S₀.applySubst sub) (.move (.var (sub.var retVar) retTy))
      (v_ret.applySubst sub) (S₁.applySubst sub) := by
    simpa [Operand.renameVars, Place.renameVars] using hmove.applySubst hinj
  have hres' : ResolvePlace ((S₁.applySubst sub).Ω.erase (.var (sub.var retVar))) .mut
      (dest.renameVars sub.var) (h.applySubst sub) := by
    simpa [State.applySubst_erase hinj] using hres.applySubst hinj
  have hlook' : ((S₁.applySubst sub).Ω.erase (.var (sub.var retVar))).lookup (h.applySubst sub) =
      some (v_p.applySubst sub) := by
    simpa [State.applySubst_erase hinj] using State.lookup_applySubst_of_eq hinj hlook
  have hupd' : ((S₁.applySubst sub).Ω.erase (.var (sub.var retVar))).update (h.applySubst sub)
      (v_ret.applySubst sub) = some (Ω₂.applySubst sub) := by
    simpa [State.applySubst_erase hinj] using State.update_applySubst hinj hupd
  have hfresh' : (Ω₂.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
    simpa [hfresh] using Ω₂.applySubst_apply hinj (.unnamed u)
  have hwrite' : ApplyAssignWriteEnv ((S₁.applySubst sub).Ω.erase (.var (sub.var retVar)))
      (Ω₂.applySubst sub) (dest.renameVars sub.var) (h.applySubst sub) (v_p.applySubst sub)
      (sub.unnamed u) ((S₁.applySubst sub).ρ.erase (progVar (sub.var retVar))) (ρ'.applySubst sub) := by
    simpa [State.applySubst_erase hinj, ← HLLCEnv.erase_applySubst hinj] using
      hwrite.applySubst hinj hshr_prev hshr_set
  rw [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
  exact PopReturnEnv.mk hmove' hres' hlook' (by simpa using hoverwrite) hupd' hfresh' hwrite'
    (by simpa using hsize_p) (by simpa using hsize_v) (by simpa using hty_bor)

theorem PopReturnEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturnEnv m S₀ retVar retTy dest S') :
    PopReturnEnv m (S₀.applySubst sub) (sub.var retVar) retTy
      (dest.renameVars sub.var) (S'.applySubst sub) := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    exact PopReturnEnv.applySubst_aux hinj hmove hres hlook hoverwrite hupd hfresh hwrite
      hsize_p hsize_v hty_bor (State.SharedLoansPreserved.of_orderPreserving hinj hord)
      (State.SharedLoansPreserved.of_orderPreserving hinj hord)

theorem PopReturnEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturnEnv m S₀ retVar retTy dest S') (hwf : S₀.WF) :
    PopReturnEnv m (S₀.applySubst sub) (sub.var retVar) retTy
      (dest.renameVars sub.var) (S'.applySubst sub) := by
  have hS_out := hpop.preserves_wf hwf
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    have hS₁ := hmove.preserves_wf hwf
    have hu_out := hS_out.uniqueLoanShr
    rw [EnvState.Ω_stepTo] at hu_out
    exact PopReturnEnv.applySubst_aux hinj hmove hres hlook hoverwrite hupd hfresh hwrite
      hsize_p hsize_v hty_bor
      (State.SharedLoansPreserved.of_uniqueLoanShr hinj fun ℓ => (hS₁.uniqueLoanShr ℓ).of_erase (.var retVar))
      (State.SharedLoansPreserved.of_uniqueLoanShr hinj hu_out)

theorem PopReturnEnv.applySubst_idVar_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (hvar : sub.var = id)
    {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturnEnv m S₀ retVar retTy dest S') :
    PopReturnEnv m (S₀.applySubst sub) retVar retTy dest (S'.applySubst sub) := by
  have h' := hpop.applySubst_of_orderPreserving hinj hord
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem PopReturnEnv.applySubst_idVar_of_wf {sub : IdSubst}
    (hinj : sub.Injective) (hvar : sub.var = id)
    {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturnEnv m S₀ retVar retTy dest S') (hwf : S₀.WF) :
    PopReturnEnv m (S₀.applySubst sub) retVar retTy dest (S'.applySubst sub) := by
  have h' := hpop.applySubst_of_wf hinj hwf
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem EvalArgs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') :
    EvalArgs m (Ω.applySubst sub)
      (ops.map (Operand.renameVars sub.var))
      (vs.map (Val.applySubst sub))
      (Ω'.applySubst sub) := by
  induction hargs with
  | nil Ω => exact EvalArgs.nil (Ω.applySubst sub)
  | cons hhead _ ih => exact EvalArgs.cons (hhead.applySubst hinj) ih

/-- Apply an identifier substitution `sub` to a `StepResultEnv`. -/
def StepResultEnv.applySubst (sub : IdSubst) : StepResultEnv → StepResultEnv
  | .done r S => .done r (S.applySubst sub)
  | .div => .div

@[simp]
theorem StepResultEnv.applySubst_done (sub : IdSubst) (r : Outcome) (S : EnvState) :
    (StepResultEnv.done r S).applySubst sub = .done r (S.applySubst sub) := rfl

@[simp]
theorem StepResultEnv.applySubst_div (sub : IdSubst) :
    StepResultEnv.div.applySubst sub = .div := rfl

theorem State.freshVarShift_applySubst_of_var_id {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) (Ω : State) :
    (Ω.applySubst sub).freshVarShift = Ω.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  have hdom := Ω.inDom_applySubst hinj x
  simp only [State.inDom, hvar, id_eq] at hdom
  exact hdom

theorem EnvState.freshVarShift_applySubst_of_var_id {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) (S : EnvState) :
    (S.applySubst sub).freshVarShift = S.freshVarShift :=
  State.freshVarShift_applySubst_of_var_id hinj hvar S.Ω

theorem StepEvalStmtEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    (hvar : sub.var = id) {m : SymMode} {prog : Prog} {n : Nat}
    {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (heval : StepEvalStmtEnv m prog n S s res) :
    StepEvalStmtEnv m prog n (S.applySubst sub) s (res.applySubst sub) := by
  induction heval with
  | zero S s => exact .zero (S.applySubst sub) s
  | reorg hreorg _ ih => exact .reorg (hreorg.applySubst_of_orderPreserving hinj hord) ih
  | postReorg _ hreorg ih => exact .postReorg ih (hreorg.applySubst_of_orderPreserving hinj hord)
  | skip n S => exact .skip n (S.applySubst sub)
  | seqUnit _ _ ih₀ ih₁ => exact .seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ => exact .seqPropagate hr ih₀
  | seqDiv _ ih₀ => exact .seqDiv ih₀
  | ifTrue hcond _ ih => exact .ifTrue (hcond.applySubst_idVar hinj hvar) ih
  | ifFalse hcond _ ih => exact .ifFalse (hcond.applySubst_idVar hinj hvar) ih
  | matchSum hread hbranch _ ih =>
    exact .matchSum (hread.applySubst_idVar hinj hvar) (hbranch.applySubst_idVar sub) ih
  | output hread hcopy =>
    exact .output (hread.applySubst_idVar hinj hvar) (hcopy.applySubst hinj)
  | @assign n S S' Ω'' p rv h v v_p u ρ' hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω''.applySubst_apply hinj (.unnamed u)
    have hwrite' : ApplyAssignWriteEnv (S'.applySubst sub).Ω (Ω''.applySubst sub) p
        (h.applySubst sub) (v_p.applySubst sub) (sub.unnamed u) (S'.applySubst sub).ρ (ρ'.applySubst sub) := by
      have hw := hwrite.applySubst hinj (State.SharedLoansPreserved.of_orderPreserving hinj hord)
        (State.SharedLoansPreserved.of_orderPreserving hinj hord)
      have hid : (id : Var → Var) = (fun x => x) := rfl
      rwa [hvar, hid, Place.renameVars_id] at hw
    rw [StepResultEnv.applySubst_done, EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    exact .assign (hrv.applySubst_idVar hinj hvar) (hres.applySubst_idVar hinj hvar)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh' hwrite'
      (by simpa using hsize_p) (by simpa using hsize_v) (by simpa using hty_bor)
  | ret n S => exact .ret n (S.applySubst sub)
  | panic n S => exact .panic n (S.applySubst sub)
  | brk n S i => exact .brk n (S.applySubst sub) i
  | cont n S i => exact .cont n (S.applySubst sub) i
  | loopBreakInner _ ih => exact .loopBreakInner ih
  | loopBreakOuter _ ih => exact .loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ => exact .loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih => exact .loopContinueOuter ih
  | loopPanic _ ih => exact .loopPanic ih
  | loopReturn _ ih => exact .loopReturn ih
  | loopDiv _ ih => exact .loopDiv ih
  | @callRet n S₀ S₁ S₂ S₃ S₄ S₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hshift := EnvState.freshVarShift_applySubst_of_var_id hinj hvar S₀
    have hargs' := hargs.applySubst_idVar_of_orderPreserving hinj hord hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    have hdrop' := hdrop.applySubst_idVar_of_orderPreserving hinj hord hvar
    have hpop' := hpop.applySubst_idVar_of_orderPreserving hinj hord hvar
    rw [← hshift] at hargs' hinit' ih hdrop' hpop'
    exact .callRet hfd hargs' hinit' ih hdrop' hpop'
  | @callPanic n S₀ S₁ S₂ S₃ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift := EnvState.freshVarShift_applySubst_of_var_id hinj hvar S₀
    have hargs' := hargs.applySubst_idVar_of_orderPreserving hinj hord hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih
    exact .callPanic hfd hargs' hinit' ih
  | @callDiv n S₀ S₁ S₂ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift := EnvState.freshVarShift_applySubst_of_var_id hinj hvar S₀
    have hargs' := hargs.applySubst_idVar_of_orderPreserving hinj hord hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih
    exact .callDiv hfd hargs' hinit' ih

/-- **Lemma D.2 (Step-Indexed Statement Evaluation on `EnvState`)**:
    If `sub` is injective, `S.WF` holds, and `sub.var = id`,
    then `S ⊢_m s ⇝^n res` implies `sub(S) ⊢_m s ⇝^n sub(res)`. -/
theorem StepEvalStmtEnv.applySubst_of_wf {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {prog : Prog} {n : Nat}
    {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (heval : StepEvalStmtEnv m prog n S s res) (hwf : S.WF) :
    StepEvalStmtEnv m prog n (S.applySubst sub) s (res.applySubst sub) := by
  induction heval with
  | zero S s => exact .zero (S.applySubst sub) s
  | reorg hreorg _ ih => exact .reorg (hreorg.applySubst_of_wf hinj hwf) (ih (hreorg.preserves_wf hwf))
  | postReorg heval₀ hreorg ih =>
    exact .postReorg (ih hwf) (hreorg.applySubst_of_wf hinj (StepEvalStmtEnv.preserves_wf hwf heval₀))
  | skip n S => exact .skip n (S.applySubst sub)
  | seqUnit heval₀ _ ih₀ ih₁ => exact .seqUnit (ih₀ hwf) (ih₁ (StepEvalStmtEnv.preserves_wf hwf heval₀))
  | seqPropagate hr _ ih₀ => exact .seqPropagate hr (ih₀ hwf)
  | seqDiv _ ih₀ => exact .seqDiv (ih₀ hwf)
  | ifTrue hcond _ ih => exact .ifTrue (hcond.applySubst_idVar hinj hvar) (ih (hcond.preserves_wf hwf))
  | ifFalse hcond _ ih => exact .ifFalse (hcond.applySubst_idVar hinj hvar) (ih (hcond.preserves_wf hwf))
  | matchSum hread hbranch _ ih =>
    exact .matchSum (hread.applySubst_idVar hinj hvar) (hbranch.applySubst_idVar sub) (ih hwf)
  | output hread hcopy =>
    exact .output (hread.applySubst_idVar hinj hvar) (hcopy.applySubst hinj)
  | @assign n S S' Ω'' p rv h v v_p u ρ' hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    have hS' := (hrv.evalVal_some hwf).1
    have hS_out := StepEvalStmtEnv.preserves_wf hwf
      (StepEvalStmtEnv.assign (prog := prog) (n := n) hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor)
    have hu_out := hS_out.uniqueLoanShr
    rw [EnvState.Ω_stepTo] at hu_out
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω''.applySubst_apply hinj (.unnamed u)
    have hwrite' : ApplyAssignWriteEnv (S'.applySubst sub).Ω (Ω''.applySubst sub) p
        (h.applySubst sub) (v_p.applySubst sub) (sub.unnamed u) (S'.applySubst sub).ρ (ρ'.applySubst sub) := by
      have hw := hwrite.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj hS'.uniqueLoanShr)
        (State.SharedLoansPreserved.of_uniqueLoanShr hinj hu_out)
      have hid : (id : Var → Var) = (fun x => x) := rfl
      rwa [hvar, hid, Place.renameVars_id] at hw
    rw [StepResultEnv.applySubst_done, EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    exact .assign (hrv.applySubst_idVar hinj hvar) (hres.applySubst_idVar hinj hvar)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh' hwrite'
      (by simpa using hsize_p) (by simpa using hsize_v) (by simpa using hty_bor)
  | ret n S => exact .ret n (S.applySubst sub)
  | panic n S => exact .panic n (S.applySubst sub)
  | brk n S i => exact .brk n (S.applySubst sub) i
  | cont n S i => exact .cont n (S.applySubst sub) i
  | loopBreakInner _ ih => exact .loopBreakInner (ih hwf)
  | loopBreakOuter _ ih => exact .loopBreakOuter (ih hwf)
  | loopContinueInner heval₁ _ ih₁ ih₂ =>
    exact .loopContinueInner (ih₁ hwf) (ih₂ (StepEvalStmtEnv.preserves_wf hwf heval₁))
  | loopContinueOuter _ ih => exact .loopContinueOuter (ih hwf)
  | loopPanic _ ih => exact .loopPanic (ih hwf)
  | loopReturn _ ih => exact .loopReturn (ih hwf)
  | loopDiv _ ih => exact .loopDiv (ih hwf)
  | @callRet n S₀ S₁ S₂ S₃ S₄ S₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hS₁ := hargs.preserves_wf hwf
    have hS₂ := hinit.preserves_wf hS₁
    have hS₃ := StepEvalStmtEnv.preserves_wf hS₂ hbody
    have hS₄ := hdrop.preserves_wf hS₃
    have hshift := EnvState.freshVarShift_applySubst_of_var_id hinj hvar S₀
    have hargs' := hargs.applySubst_idVar_of_wf hinj hvar hwf
    have hinit' := hinit.applySubst_idVar hinj hvar
    have hbody' := ih hS₂
    have hdrop' := hdrop.applySubst_idVar_of_wf hinj hvar hS₃
    have hpop' := hpop.applySubst_idVar_of_wf hinj hvar hS₄
    rw [← hshift] at hargs' hinit' hbody' hdrop' hpop'
    exact .callRet hfd hargs' hinit' hbody' hdrop' hpop'
  | @callPanic n S₀ S₁ S₂ S₃ dest fnName args fd hfd hargs hinit _ ih =>
    have hS₂ := hinit.preserves_wf (hargs.preserves_wf hwf)
    have hshift := EnvState.freshVarShift_applySubst_of_var_id hinj hvar S₀
    have hargs' := hargs.applySubst_idVar_of_wf hinj hvar hwf
    have hinit' := hinit.applySubst_idVar hinj hvar
    have hbody' := ih hS₂
    rw [← hshift] at hargs' hinit' hbody'
    exact .callPanic hfd hargs' hinit' hbody'
  | @callDiv n S₀ S₁ S₂ dest fnName args fd hfd hargs hinit _ ih =>
    have hS₂ := hinit.preserves_wf (hargs.preserves_wf hwf)
    have hshift := EnvState.freshVarShift_applySubst_of_var_id hinj hvar S₀
    have hargs' := hargs.applySubst_idVar_of_wf hinj hvar hwf
    have hinit' := hinit.applySubst_idVar hinj hvar
    have hbody' := ih hS₂
    rw [← hshift] at hargs' hinit' hbody'
    exact .callDiv hfd hargs' hinit' hbody'

alias StepEvalStmtEnv.applySubst := StepEvalStmtEnv.applySubst_of_wf

theorem DivergesEnv.applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (hvar : sub.var = id)
    {m : SymMode} {prog : Prog} {S : EnvState} {s : Stmt}
    (hdiv : DivergesEnv m prog S s) :
    DivergesEnv m prog (S.applySubst sub) s :=
  fun n => (hdiv n).applySubst_of_orderPreserving hinj hord hvar

theorem DivergesEnv.applySubst_of_wf {sub : IdSubst}
    (hinj : sub.Injective) (hvar : sub.var = id)
    {m : SymMode} {prog : Prog} {S : EnvState} {s : Stmt}
    (hdiv : DivergesEnv m prog S s) (hwf : S.WF) :
    DivergesEnv m prog (S.applySubst sub) s :=
  fun n => (hdiv n).applySubst_of_wf hinj hvar hwf

theorem AbsMap.containsLoan_applySubst_iff {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionVar → List Val) (ℓ : Loan) :
    AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) (sub.loan ℓ) ↔
      AbsMap.containsLoan A ℓ := by
  simp only [AbsMap.containsLoan, List.mem_map]
  constructor
  · rintro ⟨ρ, _, ⟨w, hw, rfl⟩, hcont⟩
    exact ⟨ρ, w, hw, by rwa [← Val.containsLoan_applySubst hloan w ℓ]⟩
  · rintro ⟨ρ, w, hw, hcont⟩
    exact ⟨ρ, w.applySubst sub, ⟨w, hw, rfl⟩, by rwa [Val.containsLoan_applySubst hloan w ℓ]⟩

theorem AbsMap.containsSym_applySubst_iff {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (A : RegionVar → List Val) (σ : SymId) :
    AbsMap.containsSym (fun ρ => (A ρ).map (Val.applySubst sub)) (sub.sym σ) ↔
      AbsMap.containsSym A σ := by
  simp only [AbsMap.containsSym, List.mem_map]
  constructor
  · rintro ⟨ρ, _, ⟨w, hw, rfl⟩, hcont⟩
    exact ⟨ρ, w, hw, by rwa [← Val.containsSym_applySubst hsym w σ]⟩
  · rintro ⟨ρ, w, hw, hcont⟩
    exact ⟨ρ, w.applySubst sub, ⟨w, hw, rfl⟩, by rwa [Val.containsSym_applySubst hsym w σ]⟩

theorem ProjInput.applySubst (sub : IdSubst) {ρ : RegionVar} {v v' : Val} {τ : Ty}
    (hproj : ProjInput ρ v τ v') :
    ProjInput ρ (v.applySubst sub) τ (v'.applySubst sub) := by
  induction hproj with
  | ignore hnoReg => exact ProjInput.ignore hnoReg
  | pair _ _ ih₀ ih₁ => exact ProjInput.pair ih₀ ih₁
  | shared hnoBor => exact ProjInput.shared hnoBor
  | «mut» hnoBor => exact ProjInput.mut (by simpa using hnoBor)

theorem ProjInputs.applySubst (sub : IdSubst) {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (hproj : ProjInputs ρ vs τs vs') :
    ProjInputs ρ (vs.map (Val.applySubst sub)) τs (vs'.map (Val.applySubst sub)) := by
  induction hproj with
  | nil => exact ProjInputs.nil
  | cons hhead _ ih => exact ProjInputs.cons (hhead.applySubst sub) ih

theorem WellTypedArg.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (htyped : WellTypedArg Ω regions v τ) :
    WellTypedArg (Ω.applySubst sub) regions (v.applySubst sub) τ := by
  induction htyped with
  | symbolic hnoBor hplain hsize hty =>
    exact WellTypedArg.symbolic hnoBor (by simpa using hplain) (by simpa using hsize) (by simp [hty])
  | pair _ _ ih₀ ih₁ =>
    exact WellTypedArg.pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty =>
    exact WellTypedArg.shared hmem hnoBor (State.lookup_applySubst_of_eq hinj hloan)
      (by simpa using hplain) (by simpa using hsize) (by simp [hty])
  | «mut» hmem hnoBor hplain hsize hty =>
    exact WellTypedArg.mut hmem hnoBor (by simpa using hplain) (by simpa using hsize) (by simp [hty])

theorem ProjOutput.containsSym_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true ∨
      AbsMap.containsSym (fun ρ => (A ρ).map (Val.applySubst sub)) σ') :
    ∃ σ, sub.sym σ = σ' := by
  induction hproj with
  | @symbolic τ σ _ _ =>
    rcases h with hsym | ⟨ρ, w, hw, _⟩
    · simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hsym
      exact ⟨σ, hsym.symm⟩
    · simp at hw
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ _ ih₀ ih₁ =>
    rcases h with hsym | ⟨ρ, w, hw, hwsym⟩
    · simp only [Val.applySubst, Val.containsSym, Bool.or_eq_true] at hsym
      rcases hsym with h₀ | h₁
      · exact ih₀ (Or.inl h₀)
      · exact ih₁ (Or.inl h₁)
    · simp only [List.map_append, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hwsym⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hwsym⟩)
  | @shared ρ τ σ ℓ _ _ _ =>
    rcases h with hsym | ⟨ρ', w, hw, hwsym⟩
    · simp [Val.applySubst, Val.containsSym] at hsym
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hwsym
        exact ⟨σ, hwsym.symm⟩
      · simp [hρ] at hw
  | @«mut» ρ τ σ ℓ _ _ _ =>
    rcases h with hsym | ⟨ρ', w, hw, _⟩
    · simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hsym
      exact ⟨σ, hsym.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp [Val.applySubst, Val.containsSym] at *
      · simp [hρ] at hw

theorem ProjOutput.containsLoan_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoan ℓ' = Bool.true ∨
      AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hproj with
  | symbolic _ _ =>
    rcases h with hloan | ⟨ρ, w, hw, _⟩
    · simp [Val.applySubst, Val.containsLoan] at hloan
    · simp at hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases h with hloan | ⟨ρ, w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at hloan
      rcases hloan with h₀ | h₁
      · exact ih₀ (Or.inl h₀)
      · exact ih₁ (Or.inl h₁)
    · simp only [List.map_append, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hwloan⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hwloan⟩)
  | @shared ρ τ σ ℓ _ _ _ =>
    rcases h with hloan | ⟨ρ', w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hloan
      exact ⟨ℓ, hloan.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hwloan
        exact ⟨ℓ, hwloan.symm⟩
      · simp [hρ] at hw
  | @«mut» ρ τ σ ℓ _ _ _ =>
    rcases h with hloan | ⟨ρ', w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hloan
      exact ⟨ℓ, hloan.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hwloan
        exact ⟨ℓ, hwloan.symm⟩
      · simp [hρ] at hw

theorem DisjProjOutput.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω₀ : State} {τ₀ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω₀ τ₀ v₀ A₀)
    (hdisj : DisjProjOutput v₀ A₀ v₁ A₁) :
    DisjProjOutput
      (v₀.applySubst sub) (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (v₁.applySubst sub) (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  refine ⟨?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, rfl⟩ := h₀.containsSym_image hσ'
    have hσ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
      rcases hσ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsSym_applySubst hinj.sym v₀ σ])
      · exact Or.inr ((AbsMap.containsSym_applySubst_iff hinj.sym A₀ σ).mp h₂)
    obtain ⟨hv₁, hA₁⟩ := hdisj.1 σ hσ
    refine ⟨?_, ?_⟩
    · rwa [Val.containsSym_applySubst hinj.sym v₁ σ]
    · rwa [AbsMap.containsSym_applySubst_iff hinj.sym A₁ σ]
  · intro ℓ' hℓ'
    obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
    have hℓ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ := by
      rcases hℓ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsLoan_applySubst hinj.loan v₀ ℓ])
      · exact Or.inr ((AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp h₂)
    obtain ⟨hv₁, hA₁⟩ := hdisj.2 ℓ hℓ
    refine ⟨?_, ?_⟩
    · rwa [Val.containsLoan_applySubst hinj.loan v₁ ℓ]
    · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]

theorem ProjOutput.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) :
    ProjOutput (Ω.applySubst sub) τ (v.applySubst sub) (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hproj with
  | symbolic hnoBor hfresh =>
    exact ProjOutput.symbolic hnoBor (hfresh.applySubst hinj)
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := ProjOutput.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [Val.applySubst, List.map_append] using hp
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanShr ℓ (Val.sym σ τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanShr (sub.loan ℓ) (Val.sym (sub.sym σ) τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.shared hnoBor (hfreshSym.applySubst hinj) (hfreshLoan.applySubst hinj)
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanMut ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanMut (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.mut hnoBor (hfreshSym.applySubst hinj) (hfreshLoan.applySubst hinj)

theorem DisjProjOutputList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {v₀ : Val} {A₀ : RegionVar → List Val}
    {vs₁ : List Val} {A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω τ v₀ A₀)
    (hdisj : DisjProjOutputList v₀ A₀ vs₁ A₁) :
    DisjProjOutputList
      (v₀.applySubst sub) (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (vs₁.map (Val.applySubst sub)) (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  refine ⟨?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, rfl⟩ := h₀.containsSym_image hσ'
    have hσ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
      rcases hσ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsSym_applySubst hinj.sym v₀ σ])
      · exact Or.inr ((AbsMap.containsSym_applySubst_iff hinj.sym A₀ σ).mp h₂)
    obtain ⟨hvs₁, hA₁⟩ := hdisj.1 σ hσ
    refine ⟨?_, ?_⟩
    · simp only [List.any_map]
      have hfn : (fun v : Val => (v.applySubst sub).containsSym (sub.sym σ)) =
          (fun v : Val => v.containsSym σ) := by
        ext v
        exact Val.containsSym_applySubst hinj.sym v σ
      simpa [Function.comp_def, hfn] using hvs₁
    · rwa [AbsMap.containsSym_applySubst_iff hinj.sym A₁ σ]
  · intro ℓ' hℓ'
    obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
    have hℓ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ := by
      rcases hℓ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsLoan_applySubst hinj.loan v₀ ℓ])
      · exact Or.inr ((AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp h₂)
    obtain ⟨hvs₁, hA₁⟩ := hdisj.2 ℓ hℓ
    refine ⟨?_, ?_⟩
    · simp only [List.any_map]
      have hfn : (fun v : Val => (v.applySubst sub).containsLoan (sub.loan ℓ)) =
          (fun v : Val => v.containsLoan ℓ) := by
        ext v
        exact Val.containsLoan_applySubst hinj.loan v ℓ
      simpa [Function.comp_def, hfn] using hvs₁
    · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]

theorem ProjOutputList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τs : List Ty} {vs : List Val} {A : RegionVar → List Val}
    (hproj : ProjOutputList Ω τs vs A) :
    ProjOutputList (Ω.applySubst sub) τs (vs.map (Val.applySubst sub))
      (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hproj with
  | nil =>
    exact ProjOutputList.nil
  | cons hhead _ hdisj ih_tail =>
    have hc := ProjOutputList.cons (hhead.applySubst hinj) ih_tail (hdisj.applySubst hinj hhead)
    simpa [List.map_append] using hc

theorem InitExtern.containsLoan_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hinit : InitExtern Ω τ A) {ℓ' : Loan}
    (h : AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hinit with
  | symbolic _ =>
    rcases h with ⟨ρ, w, hw, _⟩
    simp at hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases h with ⟨ρ, w, hw, hwloan⟩
    simp only [List.map_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact ih₀ ⟨ρ, w, hw₀, hwloan⟩
    · exact ih₁ ⟨ρ, w, hw₁, hwloan⟩
  | @shared ρ τ ℓ _ _ =>
    rcases h with ⟨ρ', w, hw, hwloan⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hwloan
      exact ⟨ℓ, hwloan.symm⟩
    · simp [hρ] at hw
  | @«mut» ρ τ ℓ _ _ =>
    rcases h with ⟨ρ', w, hw, hwloan⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hwloan
      exact ⟨ℓ, hwloan.symm⟩
    · simp [hρ] at hw

theorem DisjAbsLoan.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {A₀ A₁ : RegionVar → List Val}
    (h₀ : InitExtern Ω τ A₀)
    (hdisj : DisjAbsLoan A₀ A₁) :
    DisjAbsLoan
      (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  intro ℓ' hℓ'
  obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
  have hℓ : AbsMap.containsLoan A₀ ℓ :=
    (AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp hℓ'
  rw [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]
  exact hdisj ℓ hℓ

theorem InitExtern.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hinit : InitExtern Ω τ A) :
    InitExtern (Ω.applySubst sub) τ (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hinit with
  | symbolic hnoBor =>
    exact InitExtern.symbolic hnoBor
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := InitExtern.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [List.map_append] using hp
  | @shared ρ τ ℓ hnoBor hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.borrowShr ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.borrowShr (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact InitExtern.shared hnoBor (hfreshLoan.applySubst hinj)
  | @«mut» ρ τ ℓ hnoBor hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.borrowMut ℓ (Val.ignored τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.borrowMut (sub.loan ℓ) (Val.ignored τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact InitExtern.mut hnoBor (hfreshLoan.applySubst hinj)

theorem InitExternList.containsLoan_image {sub : IdSubst}
    {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hinit : InitExternList Ω τs A) {ℓ' : Loan}
    (h : AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hinit with
  | nil =>
    rcases h with ⟨ρ, w, hw, _⟩
    simp at hw
  | cons hhead _ _ ih =>
    rcases h with ⟨ρ, w, hw, hwloan⟩
    simp only [List.map_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact hhead.containsLoan_image ⟨ρ, w, hw₀, hwloan⟩
    · exact ih ⟨ρ, w, hw₁, hwloan⟩

theorem InitExternList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hinit : InitExternList Ω τs A) :
    InitExternList (Ω.applySubst sub) τs (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hinit with
  | nil =>
    exact InitExternList.nil
  | cons hhead _ hdisj ih_tail =>
    have hc := InitExternList.cons (hhead.applySubst hinj) ih_tail (hdisj.applySubst hinj hhead)
    simpa [List.map_append] using hc

theorem flatMap_flattenProjInput_applySubst (sub : IdSubst) (vs : List Val) :
    (vs.map (Val.applySubst sub)).flatMap Val.flattenProjInput =
      (vs.flatMap Val.flattenProjInput).map (Val.applySubst sub) := by
  induction vs with
  | nil => rfl
  | cons v tl ih =>
    simp [List.flatMap_cons, Val.flattenProjInput_applySubst, List.map_append, ih]

theorem zip_map_abs_applySubst (sub : IdSubst) (absIds : List AbsId) (regions : List RegionVar)
    (f : RegionVar → List Val) :
    (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
      { absId := a, regions := [ρ], vals := (f ρ).map (Val.applySubst sub) : RegionAbs })) =
    ((absIds.zip regions).map (fun (a, ρ) =>
      { absId := a, regions := [ρ], vals := f ρ : RegionAbs })).map (RegionAbs.applySubst sub) := by
  induction absIds generalizing regions with
  | nil => rfl
  | cons a as ih =>
    cases regions with
    | nil => rfl
    | cons ρ ρs =>
      simp [RegionAbs.applySubst, ih ρs]

theorem containsBorrowShrRes_image_loan (sub : IdSubst) (v : Val) {ℓ' : Loan}
    (hbor' : (v.applySubst sub).containsBorrowShrRes ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction v with
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    simp only [Val.applySubst, Val.containsBorrowShrRes, beq_iff_eq] at hbor'
    exact ⟨ℓ₀, hbor'.symm⟩
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.applySubst, Val.containsBorrowShrRes] at hbor'
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hbor'
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsBorrowShrRes, Bool.or_eq_true] at hbor'
    rcases hbor' with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁

theorem InstSig.disjOut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    {argVals : List Val} {v_out : Val}
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) :
    ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
      (v_out.applySubst sub).containsLoan ℓ' = Bool.true → v'.containsLoan ℓ' = Bool.false := by
  intro v' hv' ℓ' hout_l
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
  obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoan_of_applySubst hout_l
  rw [Val.containsLoan_applySubst hloan]
  exact hdisjOut v hv ℓ hℓ

theorem InstSig.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    InstSig (Ω.applySubst sub) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) := by
  cases hinst with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    have hlen' : (absIds.map sub.absId).length = regions.length := by simp [hlen]
    have hnodup' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hfreshAbs' : ∀ a ∈ absIds.map sub.absId, (Ω.applySubst sub).FreshAbsId a := by
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact (hfreshAbs a₀ ha₀).applySubst hinj
    have htyped' : List.Forall₂ (WellTypedArg (Ω.applySubst sub) regions)
        (argVals.map (Val.applySubst sub)) paramTys := by
      clear hin hshrValid hdisjOut
      induction htyped with
      | nil => exact List.Forall₂.nil
      | cons hhead _ ih => exact List.Forall₂.cons (hhead.applySubst hinj) ih
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ (argVals.map (Val.applySubst sub)) paramTys
        ((A_in ρ).map (Val.applySubst sub)) :=
      fun ρ hρ => (hin ρ hρ).applySubst sub
    have hout' := hout.applySubst hinj
    have hshrValid' : ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
        v'.containsBorrowShrRes ℓ' = Bool.true →
        ∃ h' v_shr', (Ω.applySubst sub).lookup h' = some (.loanShr ℓ' v_shr') := by
      intro v' hv' ℓ' hbor'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨ℓ, rfl⟩ := containsBorrowShrRes_image_loan sub v hbor'
      have hbor : v.containsBorrowShrRes ℓ = Bool.true := by
        rwa [← Val.containsBorrowShrRes_applySubst hinj.loan v ℓ]
      obtain ⟨h, v_shr, hlook⟩ := hshrValid v hv ℓ hbor
      exact ⟨h.applySubst sub, v_shr.applySubst sub, State.lookup_applySubst_of_eq hinj hlook⟩
    have hmk := InstSig.mk hlen' hnodup' hfreshAbs' htyped' hin' hout' hshrValid'
      (InstSig.disjOut_applySubst hinj.loan hdisjOut)
    have hvals : ∀ ρ, ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
        (A_out ρ).map (Val.applySubst sub) =
        ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).map (Val.applySubst sub) := by
      intro ρ
      rw [flatMap_flattenProjInput_applySubst, List.map_append]
    have hmap_eq : (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
            (A_out ρ).map (Val.applySubst sub) : RegionAbs })) =
      ((absIds.zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ : RegionAbs })).map
        (RegionAbs.applySubst sub) := by
      simp only [hvals]
      exact zip_map_abs_applySubst sub absIds regions
        (fun ρ => (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
    rwa [hmap_eq] at hmk

theorem Hole.ne_id_of_applySubst_ne_id {sub : IdSubst} {h : Hole}
    (hne : ∀ id', h.applySubst sub ≠ .id id') : ∀ id, h ≠ .id id := by
  rintro id rfl
  exact hne (sub.applyIdent id) rfl

/-- **Lemma D.2 (Symbolic Statement Evaluation `SymEvalStmt`)**:
    Preservation of `Ω ⊢_{llbc#} s ⇝ S` under any injective `IdSubst` (renaming program
    variables in `s` via `sub.var`). -/
private theorem expr_letIn_applySubst (sub : IdSubst) (x : Var) (e₁ e₂ : HLLC.Expr) :
    (HLLC.Expr.letIn x e₁ e₂).applySubst sub =
      .letIn (sub.applyHLLCVar x) (e₁.applySubst sub) (e₂.applySubst sub) := rfl

private theorem expr_ite_applySubst (sub : IdSubst) (ec et ee : HLLC.Expr) :
    (HLLC.Expr.ite ec et ee).applySubst sub =
      .ite (ec.applySubst sub) (et.applySubst sub) (ee.applySubst sub) := rfl

private theorem expr_matchSum_applySubst (sub : IdSubst) (e : HLLC.Expr) (x₀ : Var) (e₀ : HLLC.Expr)
    (x₁ : Var) (e₁ : HLLC.Expr) :
    (HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).applySubst sub =
      .matchSum (e.applySubst sub) (sub.applyHLLCVar x₀) (e₀.applySubst sub)
        (sub.applyHLLCVar x₁) (e₁.applySubst sub) := rfl

private theorem expr_inl_applySubst (sub : IdSubst) (e : HLLC.Expr) :
    (HLLC.Expr.inl e).applySubst sub = .inl (e.applySubst sub) := rfl

private theorem expr_inr_applySubst (sub : IdSubst) (e : HLLC.Expr) :
    (HLLC.Expr.inr e).applySubst sub = .inr (e.applySubst sub) := rfl

theorem applyAssignHLLC_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    (Ω : State) (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (k : HLLC.Expr) :
    (applyAssignHLLC Ω p rv v v_p u k).applySubst sub =
      applyAssignHLLC (Ω.applySubst sub) (p.renameVars sub.var) (rv.renameVars sub.var)
        (v.applySubst sub) (v_p.applySubst sub) (sub.unnamed u) (k.applySubst sub) := by
  dsimp only [applyAssignHLLC]
  have hrv := (translateRval_applySubst_of_orderPreserving hinj hord Ω rv).symm
  have hupd : (translatePlaceUpdate Ω p (.var (tmpVar 98))).applySubst sub =
      translatePlaceUpdate (Ω.applySubst sub) (p.renameVars sub.var) (.var (tmpVar 98)) :=
    (translatePlaceUpdate_applySubst_of_orderPreserving hinj hord Ω p (.var (tmpVar 98))).symm
  have hp := (translatePlace_applySubst_of_orderPreserving hinj hord Ω p).symm
  have hsym : (match rv with
      | .op _ | .unop _ _ | .binop _ _ _ =>
        bindValSyms v (.var (tmpVar 98))
          (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k)
      | _ => .letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k).applySubst sub =
      (match rv.renameVars sub.var with
      | .op _ | .unop _ _ | .binop _ _ _ =>
        bindValSyms (v.applySubst sub) (.var (tmpVar 98))
          (.letIn (progVar (p.renameVars sub.var).rootVar)
            (translatePlaceUpdate (Ω.applySubst sub) (p.renameVars sub.var) (.var (tmpVar 98))) (k.applySubst sub))
      | _ => .letIn (progVar (p.renameVars sub.var).rootVar)
          (translatePlaceUpdate (Ω.applySubst sub) (p.renameVars sub.var) (.var (tmpVar 98))) (k.applySubst sub)) := by
    have hk_upd : (HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k).applySubst sub =
        .letIn (progVar (p.renameVars sub.var).rootVar)
          (translatePlaceUpdate (Ω.applySubst sub) (p.renameVars sub.var) (.var (tmpVar 98))) (k.applySubst sub) := by
      rw [expr_letIn_applySubst, IdSubst.applyHLLCVar_progVar, Place.rootVar_renameVars, hupd]
    have hvar98 : (HLLC.Expr.var (tmpVar 98)).applySubst sub = .var (tmpVar 98) := rfl
    cases rv <;> dsimp only [Rval.renameVars] <;>
      first | exact hk_upd | rw [bindValSyms_applySubst, hvar98, hk_upd]
  rw [Val.isBot_applySubst]
  cases hv_bot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [expr_letIn_applySubst, IdSubst.applyHLLCVar_anonVar, hp,
      expr_letIn_applySubst, IdSubst.applyHLLCVar_tmpVar, hrv]
    exact congrArg _ (congrArg _ hsym)
  · simp only [↓reduceIte]
    rw [expr_letIn_applySubst, IdSubst.applyHLLCVar_tmpVar, hrv]
    exact congrArg _ hsym

theorem applyCallSymbolicHLLC_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr) :
    (applyCallSymbolicHLLC Ω dest fnName args fd As v_out v_p u k).applySubst sub =
      applyCallSymbolicHLLC (Ω.applySubst sub) (dest.renameVars sub.var) fnName
        (args.map (Operand.renameVars sub.var)) fd (As.map (RegionAbs.applySubst sub))
        (v_out.applySubst sub) (v_p.applySubst sub) (sub.unnamed u) (k.applySubst sub) := by
  dsimp only [applyCallSymbolicHLLC]
  have hfold : ∀ (Bs : List RegionAbs) (acc : HLLC.Expr),
      (Bs.foldr (fun A a => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) a) acc).applySubst sub =
      (Bs.map (RegionAbs.applySubst sub)).foldr (fun A a => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) a) (acc.applySubst sub) := by
    intro Bs acc
    induction Bs with
    | nil => rfl
    | cons B Bs ih =>
      have hd := defaultValOfHLLCTy_applySubst sub (mkTupleTy B.borrowMutTys)
      have hb := RegionAbs.borrowMutTys_applySubst sub B
      dsimp only [List.map_cons, List.foldr_cons]
      rw [expr_letIn_applySubst, ih]
      simp only [IdSubst.applyHLLCVar_backVar]
      have hval : (HLLC.Expr.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy B.borrowMutTys))))).applySubst sub =
          .val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy (B.applySubst sub).borrowMutTys)))) := by
        rw [hb]
        exact congrArg (fun v => HLLC.Expr.val (.lam (tmpVar 0) (.val v))) hd
      rw [hval]; rfl
  have hbacks : (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then k
      else As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k).applySubst sub =
      (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then k.applySubst sub
      else (As.map (RegionAbs.applySubst sub)).foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) (k.applySubst sub)) := by
    by_cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows) <;> simp [hm, hfold]
  have hbacks_vars : (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then As.map (fun A => backVar A.absId)
      else []).map sub.applyHLLCVar =
      (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
        (As.map (RegionAbs.applySubst sub)).map (fun A => backVar A.absId) else []) := by
    by_cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows) <;> simp [hm, List.map_map, RegionAbs.applySubst]
  have hupd_pl : (translatePlaceUpdate Ω dest (.var (tmpVar 0))).applySubst sub =
      translatePlaceUpdate (Ω.applySubst sub) (dest.renameVars sub.var) (.var (tmpVar 0)) :=
    (translatePlaceUpdate_applySubst_of_orderPreserving hinj hord Ω dest (.var (tmpVar 0))).symm
  have hpl := (translatePlace_applySubst_of_orderPreserving hinj hord Ω dest).symm
  have hcall := buildCallExpr_applySubst_of_orderPreserving hinj hord Ω (tmpVar 0) fnName args
    (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then As.map (fun A => backVar A.absId) else [])
    (bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var (tmpVar 0)))
        (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then k
         else As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
           (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k)))
  rw [hbacks_vars, bindValSyms_applySubst, ← Val.expandShrLoans_applySubst hinj.loan,
    expr_letIn_applySubst, IdSubst.applyHLLCVar_progVar, ← Place.rootVar_renameVars sub.var dest,
    IdSubst.applyHLLCVar_tmpVar, hupd_pl, hbacks] at hcall
  have hvar0 : (HLLC.Expr.var (tmpVar 0)).applySubst sub = .var (tmpVar 0) := rfl
  rw [hvar0] at hcall
  rw [Val.isBot_applySubst]
  cases hv_bot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [expr_letIn_applySubst, IdSubst.applyHLLCVar_anonVar, hpl, hcall]
  · simp only [↓reduceIte]
    exact hcall

mutual

theorem SymEvalStmtHLLC.applySubst {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    SymEvalStmtHLLC prog prog_hllc (Ω.applySubst sub) (s.renameVars sub.var)
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
      (K.map (HLLC.Expr.applySubst sub)) (e.applySubst sub) :=
  match heval with
  | .reorg hreorg heval =>
    .reorg (hreorg.applySubst hinj hord) (SymEvalStmtHLLC.applySubst hinj hord heval)
  | .skip Ω k => .skip (Ω.applySubst sub) (k.applySubst sub)
  | .seq heval₀ hcont =>
    .seq (SymEvalStmtHLLC.applySubst hinj hord heval₀) (SymEvalContHLLC.applySubst hinj hord hcont)
  | .ifTrue hcond heval htys =>
    .ifTrue (hcond.applySubst hinj) (SymEvalStmtHLLC.applySubst hinj hord heval)
      (by rwa [State.envTypesPreserved_applySubst hinj])
  | .ifFalse hcond heval htys =>
    .ifFalse (hcond.applySubst hinj) (SymEvalStmtHLLC.applySubst hinj hord heval)
      (by rwa [State.envTypesPreserved_applySubst hinj])
  | @SymEvalStmtHLLC.ifSymbolic _ _ Ω Ω' op v σ _ _ S₀ S₁ K₀ K₁ e₀ e₁ hcond hsym heval₀ heval₁ htys => by
    have ih₀ := SymEvalStmtHLLC.applySubst hinj hord heval₀
    have ih₁ := SymEvalStmtHLLC.applySubst hinj hord heval₁
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have heq₀ : (Ω'.substSym σ .true).applySubst sub = (Ω'.applySubst sub).substSym (sub.sym σ) .true := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω' σ .true).symm
    have heq₁ : (Ω'.substSym σ .false).applySubst sub = (Ω'.applySubst sub).substSym (sub.sym σ) .false := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω' σ .false).symm
    rw [heq₀] at ih₀; rw [heq₁] at ih₁
    have hop := (translateOperand_applySubst_of_orderPreserving hinj hord Ω op).symm
    simp only [Stmt.renameVars, List.map_append, expr_ite_applySubst, hop]
    exact .ifSymbolic (hcond.applySubst hinj) hsym' ih₀ ih₁
      (by rwa [State.envTypesPreserved_applySubst hinj])
  | .matchSum hread hbranch heval =>
    .matchSum (hread.applySubst hinj) (hbranch.applySubst sub)
      (SymEvalStmtHLLC.applySubst hinj hord heval)
  | @SymEvalStmtHLLC.matchSymbolic _ _ Ω p v σ σ₀ σ₁ τ₀ τ₁ _ _ S₀ S₁ K₀ K₁ e₀ e₁
      hread hsym hfresh₀ hfresh₁ heval₀ heval₁ => by
    have ih₀ := SymEvalStmtHLLC.applySubst hinj hord heval₀
    have ih₁ := SymEvalStmtHLLC.applySubst hinj hord heval₁
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have heq₀ : (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub =
        (Ω.applySubst sub).substSym (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω σ (.left (.sym σ₀ τ₀) τ₁)).symm
    have heq₁ : (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub =
        (Ω.applySubst sub).substSym (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω σ (.right (.sym σ₁ τ₁) τ₀)).symm
    rw [heq₀] at ih₀; rw [heq₁] at ih₁
    have hpl := (translatePlace_applySubst_of_orderPreserving hinj hord Ω p).symm
    simp only [Stmt.renameVars, List.map_append, expr_matchSum_applySubst,
      IdSubst.applyHLLCVar_symVar, hpl]
    exact .matchSymbolic (hread.applySubst hinj) hsym'
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) ih₀ ih₁
  | .output hread hcopy =>
    .output (hread.applySubst hinj) (hcopy.applySubst hinj)
  | @SymEvalStmtHLLC.assign _ _ Ω Ω' Ω'' p rv h v v_p u k
      hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor => by
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω''.applySubst_apply hinj (.unnamed u)
    rw [applyAssignHLLC_applySubst_of_orderPreserving hinj hord]
    simp only [Stmt.renameVars, List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    exact .assign (hrv.applySubst hinj) (hres.applySubst hinj)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
      (by rwa [State.envTypesPreserved_applySubst hinj])
      (by simpa [Place.ty_renameVars] using hty_v)
      (by intro hp; exact by
            have hp' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id :=
              hp.elim (fun hb => Or.inl (by simpa using hb)) (fun hne => Or.inr (Hole.ne_id_of_applySubst_ne_id hne))
            simpa [Place.ty_renameVars] using hty_p hp')
      (by simpa using hty_bor)
  | .ret Ω k => .ret (Ω.applySubst sub) (k.applySubst sub)
  | .panic Ω k => .panic (Ω.applySubst sub) (k.applySubst sub)
  | .brk Ω i k => .brk (Ω.applySubst sub) i (k.applySubst sub)
  | .cont Ω i k => .cont (Ω.applySubst sub) i (k.applySubst sub)
  | .loop hbody hcont =>
    .loop (SymEvalStmtHLLC.applySubst hinj hord hbody) (SymEvalLoopContHLLC.applySubst hinj hord hcont)
  | @SymEvalStmtHLLC.callSymbolic _ _ Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u k
      hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_args hret_regs hret_noMut hty_out hty_p hty_bor => by
    have hfresh' : (Ω'.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω'.applySubst_apply hinj (.unnamed u)
    have habs' : Ω_abs.applySubst sub = (Ω_n.applySubst sub).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
      rw [habs, State.applySubst_pushAbsList]
    rw [applyCallSymbolicHLLC_applySubst_of_orderPreserving hinj hord]
    simp only [Stmt.renameVars, List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    exact .callSymbolic hfd (hargs.applySubst hinj) (hinst.applySubst hinj) habs'
      (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd) hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
      (by rwa [State.envTypesPreserved_applySubst hinj])
      hret_regs hret_noMut
      (by simpa [Place.ty_renameVars] using hty_out)
      (by intro hp; exact by
            have hp' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id :=
              hp.elim (fun hb => Or.inl (by simpa using hb)) (fun hne => Or.inr (Hole.ne_id_of_applySubst_ne_id hne))
            simpa [Place.ty_renameVars] using hty_p hp')
      (by simpa using hty_bor)
  | .join heval hlen₀ hlen hjoin hback => by
    have ih := SymEvalStmtHLLC.applySubst hinj hord heval
    refine .join ih (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      obtain ⟨j, hj, hr_eq, hrel⟩ := hjoin i (by simpa using hi)
      refine ⟨j, by simpa using hj, ?_, ?_⟩
      · simpa using hr_eq
      · simpa using hrel.applySubst hinj hord
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀', k₁, k₀, hmem₀, hrel⟩ := hback r Ω₁ hmem₁_orig
      exact ⟨Ω₀'.applySubst sub, k₁.applySubst sub, k₀.applySubst sub,
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₀,
        hrel.applySubst hinj hord⟩
  | @SymEvalStmtHLLC.loopFixpoint _ _ Ω₀ Ω_inv s S_body S_exit S K_body K_exit K e_body e_loop
      hinit hbody hlen_body hinv hexit hcont => by
    have ih_body := SymEvalStmtHLLC.applySubst hinj hord hbody
    have ih_cont := SymEvalLoopContHLLC.applySubst hinj hord hcont
    have hinit' := hinit.applySubst hinj hord
    have hexit_acc : (S_exit.map (fun p => p.2.loopAccVars)).map (List.map sub.applyHLLCVar) =
        (S_exit.map (fun (r, Ω') => (r, Ω'.applySubst sub))).map (fun p => p.2.loopAccVars) := by
      simp [List.map_map, State.loopAccVars_applySubst_of_orderPreserving hinj hord]
    rw [buildLoopExpr_applySubst, ← State.loopAccVars_applySubst_of_orderPreserving hinj hord,
      hexit_acc] at hinit'
    refine .loopFixpoint hinit' ih_body (by simp [hlen_body]) ?_ ?_ ih_cont
    · intro i hi
      rcases hinv i (by simpa using hi) with ⟨hr_eq, hrel⟩ | ⟨j, hj, hse_eq, hk_eq⟩
      · left
        refine ⟨by simpa using hr_eq, ?_⟩
        have hrel' := hrel.applySubst hinj hord
        rw [expr_inl_applySubst, accTupleExpr_applySubst,
          ← State.loopAccVars_applySubst_of_orderPreserving hinj hord] at hrel'
        simpa using hrel'
      · right
        refine ⟨j, by simpa using hj, ?_, ?_⟩
        · simp only [List.getElem_map, hse_eq]
        · have hk' := congrArg (HLLC.Expr.applySubst sub) hk_eq
          rw [expr_inr_applySubst, sumInj_applySubst, accTupleExpr_applySubst,
            ← State.loopAccVars_applySubst_of_orderPreserving hinj hord] at hk'
          simpa using hk'
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_e⟩, hmem_e, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      exact List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) (hexit r Ω_e hmem_e)
  | .postReorg heval hlen₀ hlen hreorg hback => by
    have ih := SymEvalStmtHLLC.applySubst hinj hord heval
    refine .postReorg ih (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      obtain ⟨j, hj, hr_eq, hrg⟩ := hreorg i (by simpa using hi)
      exact ⟨j, by simpa using hj, by simpa using hr_eq, by simpa using hrg.applySubst hinj hord⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀', k₁, k₀, hmem₀, hrg⟩ := hback r Ω₁ hmem₁_orig
      exact ⟨Ω₀'.applySubst sub, k₁.applySubst sub, k₀.applySubst sub,
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₀,
        hrg.applySubst hinj hord⟩
theorem SymEvalContHLLC.applySubst {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
    SymEvalContHLLC prog prog_hllc
      (S₀.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
      (s₁.renameVars sub.var)
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
      (K.map (HLLC.Expr.applySubst sub))
      (K₀.map (HLLC.Expr.applySubst sub)) :=
  match hcont with
  | .nil s₁ => .nil (s₁.renameVars sub.var)
  | .consUnit heval₁ hrest => by
    rw [List.map_append, List.map_append]
    exact .consUnit (SymEvalStmtHLLC.applySubst hinj hord heval₁)
      (SymEvalContHLLC.applySubst hinj hord hrest)
  | .consNonUnit hr hrest =>
    .consNonUnit hr (SymEvalContHLLC.applySubst hinj hord hrest)

theorem SymEvalLoopContHLLC.applySubst {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_body S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit) :
    SymEvalLoopContHLLC prog prog_hllc
      (S_body.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
      (s.renameVars sub.var)
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
      (K.map (HLLC.Expr.applySubst sub))
      (K_exit.map (HLLC.Expr.applySubst sub)) :=
  match hcont with
  | .nil s => .nil (s.renameVars sub.var)
  | .consBreakInner hrest => .consBreakInner (SymEvalLoopContHLLC.applySubst hinj hord hrest)
  | .consBreakOuter hrest => .consBreakOuter (SymEvalLoopContHLLC.applySubst hinj hord hrest)
  | .consContinueInner hloop hrest => by
    rw [List.map_append, List.map_append]
    exact .consContinueInner (SymEvalStmtHLLC.applySubst hinj hord hloop)
      (SymEvalLoopContHLLC.applySubst hinj hord hrest)
  | .consContinueOuter hrest => .consContinueOuter (SymEvalLoopContHLLC.applySubst hinj hord hrest)
  | .consPanic hrest => .consPanic (SymEvalLoopContHLLC.applySubst hinj hord hrest)
  | .consReturn hrest => .consReturn (SymEvalLoopContHLLC.applySubst hinj hord hrest)

end

theorem SymEvalStmtHLLC.applySubst_idVar {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (hvar : sub.var = id)
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    SymEvalStmtHLLC prog prog_hllc (Ω.applySubst sub) s
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
      (K.map (HLLC.Expr.applySubst sub)) (e.applySubst sub) := by
  have h' := heval.applySubst hinj hord
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Stmt.renameVars_id] at h'

theorem State.bindVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (binds : List (Var × Val)) :
    (Ω.bindVars binds).applySubst sub =
      (Ω.applySubst sub).bindVars (binds.map (fun (x, v) => (sub.var x, v.applySubst sub))) := by
  induction binds generalizing Ω with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, v⟩
    simp only [State.bindVars, List.map_cons, ih, State.applySubst_set hinj, IdSubst.applyIdent_var]

theorem State.bindBotVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (vars : List (Var × Ty)) :
    (Ω.bindBotVars vars).applySubst sub =
      (Ω.applySubst sub).bindBotVars (vars.map (fun (x, τ) => (sub.var x, τ))) := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, τ⟩
    simp only [State.bindBotVars, List.map_cons, ih, State.applySubst_set hinj,
      Val.applySubst, IdSubst.applyIdent_var]

theorem zip_map_fst_map (ren : Var → Var) (sv : Val → Val)
    (params : List (Var × Ty)) (vals : List Val) :
    (((params.map (fun (x, τ) => (ren x, τ))).map Prod.fst).zip (vals.map sv)) =
      ((params.map Prod.fst).zip vals).map (fun (x, v) => (ren x, sv v)) := by
  induction params generalizing vals with
  | nil => rfl
  | cons p ps ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      rcases p with ⟨x, τ⟩
      simp only [List.map_cons, List.zip_cons_cons, ih vs]

theorem FunDecl.initSymState_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (fd.initSymState paramVals A_in).applySubst sub =
      (fd.renameVars sub.var).initSymState
        (paramVals.map (Val.applySubst sub))
        (A_in.map (RegionAbs.applySubst sub)) := by
  simp only [FunDecl.initSymState, FunDecl.renameVars,
    State.applySubst_pushAbsList, State.applySubst_set hinj,
    State.bindBotVars_applySubst hinj, State.bindVars_applySubst hinj,
    State.applySubst_empty hinj, Val.applySubst, IdSubst.applyIdent_var, zip_map_fst_map]

theorem FunDecl.finalSymState_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig).applySubst sub =
      (fd.renameVars sub.var).finalSymState
        (v_out.applySubst sub)
        (A_sig.map (RegionAbs.applySubst sub)) := by
  simp only [FunDecl.finalSymState, FunDecl.renameVars,
    State.applySubst_pushAbsList, State.applySubst_set hinj,
    State.bindBotVars_applySubst hinj, State.applySubst_empty hinj, IdSubst.applyIdent_var]

theorem InitSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    InitSym (fd.renameVars sub.var)
      (absIds.map sub.absId)
      (fun ρ => (A_ext ρ).map (Val.applySubst sub))
      (paramVals.map (Val.applySubst sub))
      (Ω₀.applySubst sub) := by
  cases hinit with
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions =>
    rename_i A_out_params A_in
    have hparams_snd : (fd.renameVars sub.var).params.map Prod.snd = fd.params.map Prod.snd := by
      simp [FunDecl.renameVars, List.map_map]
    have hregions : (fd.renameVars sub.var).regions = fd.regions := rfl
    have hlenAbs' : (absIds.map sub.absId).length = (fd.renameVars sub.var).regions.length := by
      simp [hlenAbs, hregions]
    have hnodupAbs' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hext' : InitExternList State.empty ((fd.renameVars sub.var).params.map Prod.snd)
        (fun ρ => (A_ext ρ).map (Val.applySubst sub)) := by
      rw [hparams_snd, ← State.applySubst_empty hinj]
      exact hext.applySubst hinj
    have hparams' : ProjOutputList State.empty ((fd.renameVars sub.var).params.map Prod.snd)
        (paramVals.map (Val.applySubst sub))
        (fun ρ => (A_out_params ρ).map (Val.applySubst sub)) := by
      rw [hparams_snd, ← State.applySubst_empty hinj]
      exact hparams.applySubst hinj
    have hdisj' : ∀ ℓ', AbsMap.containsLoan (fun ρ => (A_ext ρ).map (Val.applySubst sub)) ℓ' →
        ((paramVals.map (Val.applySubst sub)).any (fun v => v.containsLoan ℓ')) = Bool.false ∧
        ¬ AbsMap.containsLoan (fun ρ => (A_out_params ρ).map (Val.applySubst sub)) ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨ℓ, rfl⟩ := hext.containsLoan_image hℓ'
      have hℓ : AbsMap.containsLoan A_ext ℓ :=
        (AbsMap.containsLoan_applySubst_iff hinj.loan A_ext ℓ).mp hℓ'
      obtain ⟨hpv, hAout⟩ := hdisjExtParams ℓ hℓ
      refine ⟨?_, ?_⟩
      · simp only [List.any_map]
        have hfn : (fun v : Val => (v.applySubst sub).containsLoan (sub.loan ℓ)) =
            (fun v : Val => v.containsLoan ℓ) := by
          ext v
          exact Val.containsLoan_applySubst hinj.loan v ℓ
        simpa [Function.comp_def, hfn] using hpv
      · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A_out_params ℓ]
    have hA_in' : A_in.map (RegionAbs.applySubst sub) =
        ((absIds.map sub.absId).zip (fd.renameVars sub.var).regions).map (fun (a, ρ) =>
          { absId := a
            regions := [ρ]
            vals := (A_ext ρ).map (Val.applySubst sub) ++ (A_out_params ρ).map (Val.applySubst sub) }) := by
      rw [hA_in, hregions]
      have hzip := (zip_map_abs_applySubst sub absIds fd.regions
        (fun ρ => A_ext ρ ++ A_out_params ρ)).symm
      simpa [List.map_append] using hzip
    have hnodupVars' : ((fd.renameVars sub.var).retVar ::
        ((fd.renameVars sub.var).params.map Prod.fst ++
          (fd.renameVars sub.var).locals.map Prod.fst)).Nodup := by
      have hvars_eq : (fd.renameVars sub.var).retVar ::
          ((fd.renameVars sub.var).params.map Prod.fst ++
            (fd.renameVars sub.var).locals.map Prod.fst) =
          (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).map sub.var := by
        simp [FunDecl.renameVars, List.map_append, List.map_map, Function.comp_def]
      rw [hvars_eq]
      exact nodup_map_of_injective hinj.var hnodupVars
    rw [FunDecl.initSymState_applySubst hinj]
    exact InitSym.mk hlenAbs' hnodupAbs' hext' hparams' hdisj' hA_in' hnodupVars' hnodupRegions

theorem FinalSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSym (fd.renameVars sub.var)
      (absIds.map sub.absId)
      (fun ρ => (A_ext ρ).map (Val.applySubst sub))
      (Ω₀.applySubst sub)
      (Ω'.applySubst sub)
      (Ω₁.applySubst sub) := by
  cases hfinal with
  | mk hret₀ hret' hA_sig =>
    rename_i v_out A_out_ret A_sig
    have hretTy : (fd.renameVars sub.var).retTy = fd.retTy := rfl
    have hregions : (fd.renameVars sub.var).regions = fd.regions := rfl
    have hret₀' : ProjOutput (Ω₀.applySubst sub) (fd.renameVars sub.var).retTy
        (v_out.applySubst sub) (fun ρ => (A_out_ret ρ).map (Val.applySubst sub)) := by
      rw [hretTy]; exact hret₀.applySubst hinj
    have hret'' : ProjOutput (Ω'.applySubst sub) (fd.renameVars sub.var).retTy
        (v_out.applySubst sub) (fun ρ => (A_out_ret ρ).map (Val.applySubst sub)) := by
      rw [hretTy]; exact hret'.applySubst hinj
    have hA_sig' : A_sig.map (RegionAbs.applySubst sub) =
        ((absIds.map sub.absId).zip (fd.renameVars sub.var).regions).map (fun (a, ρ) =>
          { absId := a
            regions := [ρ]
            vals := (A_out_ret ρ).map (Val.applySubst sub) ++ (A_ext ρ).map (Val.applySubst sub) }) := by
      rw [hA_sig, hregions]
      have hzip := (zip_map_abs_applySubst sub absIds fd.regions
        (fun ρ => A_out_ret ρ ++ A_ext ρ)).symm
      simpa [List.map_append] using hzip
    rw [FunDecl.finalSymState_applySubst hinj]
    exact FinalSym.mk hret₀' hret'' hA_sig'

theorem FunBorrowSpec.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {Ω₀ Ω' Ω₁ : State}
    (hspec : FunBorrowSpec fd Ω₀ Ω' Ω₁) :
    FunBorrowSpec (fd.renameVars sub.var) (Ω₀.applySubst sub) (Ω'.applySubst sub) (Ω₁.applySubst sub) := by
  rcases hspec with ⟨hinit, hfinal⟩
  exact ⟨hinit.applySubst hinj, hfinal.applySubst hinj⟩

theorem initSymWrapHLLC_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val)
    (As : List RegionAbs) (e_body : HLLC.Expr) :
    (initSymWrapHLLC fd absIds paramVals As e_body).applySubst sub =
      initSymWrapHLLC (fd.renameVars sub.var) (absIds.map sub.absId)
        (paramVals.map (Val.applySubst sub)) (As.map (RegionAbs.applySubst sub))
        (e_body.applySubst sub) := by
  dsimp only [initSymWrapHLLC, FunDecl.renameVars]
  rw [zip_map_fst_map]
  have habs : (absIds.foldr (fun absId acc =>
      HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body).applySubst sub =
      (absIds.map sub.absId).foldr (fun absId acc =>
      HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) (e_body.applySubst sub) := by
    induction absIds with
    | nil => rfl
    | cons a ids ih =>
      dsimp only [List.map_cons, List.foldr_cons]
      rw [expr_letIn_applySubst, ih]
      simp only [IdSubst.applyHLLCVar_backVar]
      rfl
  have hparams : ∀ (ps : List (Var × Val)) (acc : HLLC.Expr),
      (ps.foldr (fun (x, v_param) a =>
        bindValSyms (v_param.expandShrLoans As) (.var (progVar x)) a) acc).applySubst sub =
      (ps.map (fun (x, v) => (sub.var x, v.applySubst sub))).foldr (fun (x, v_param) a =>
        bindValSyms (v_param.expandShrLoans (As.map (RegionAbs.applySubst sub))) (.var (progVar x)) a)
        (acc.applySubst sub) := by
    intro ps acc
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨x, v_param⟩
      dsimp only [List.map_cons, List.foldr_cons]
      rw [bindValSyms_applySubst, ← Val.expandShrLoans_applySubst hinj.loan, ih]
      have hvarx : (HLLC.Expr.var (progVar x)).applySubst sub = .var (progVar (sub.var x)) := by
        change HLLC.Expr.var (sub.applyHLLCVar (progVar x)) = _
        rw [IdSubst.applyHLLCVar_progVar]
      rw [hvarx]; rfl
  rw [hparams, habs]

theorem finalContHLLC_applySubst (sub : IdSubst) (fd : FunDecl) (absIds : List AbsId) :
    (finalContHLLC fd absIds).applySubst sub =
      finalContHLLC (fd.renameVars sub.var) (absIds.map sub.absId) := by
  dsimp only [finalContHLLC, FunDecl.renameVars]
  have hany : (fd.params.map (fun (x, τ) => (sub.var x, τ))).any (fun (_, τ) => τ.hasMutBorrows) =
      fd.params.any (fun (_, τ) => τ.hasMutBorrows) := by
    simp [List.any_map, Function.comp_def]
  have heret : (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
      else HLLC.Expr.var (progVar fd.retVar)).applySubst sub =
      (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
      else HLLC.Expr.var (progVar (sub.var fd.retVar))) := by
    cases hu : fd.retTy == .unit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change HLLC.Expr.var (sub.applyHLLCVar (progVar fd.retVar)) = _
      rw [IdSubst.applyHLLCVar_progVar]
    · rfl
  rw [hany]
  cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact heret
  · simp only [↓reduceIte]
    cases absIds with
    | nil => simpa using heret
    | cons a ids =>
      have hpair : ∀ e₁ e₂ : HLLC.Expr, (HLLC.Expr.pair e₁ e₂).applySubst sub =
          .pair (e₁.applySubst sub) (e₂.applySubst sub) := fun _ _ => rfl
      rw [List.map_cons, List.map_cons, List.map_cons]
      dsimp only
      rw [hpair, heret, mkTupleExpr_applySubst]
      congr 1; congr 1
      simp only [List.map_cons, List.map_map]
      have hvb : ∀ b : AbsId, (HLLC.Expr.var (backVar b)).applySubst sub = .var (backVar (sub.absId b)) := by
        intro b; change HLLC.Expr.var (sub.applyHLLCVar (backVar b)) = _; rw [IdSubst.applyHLLCVar_backVar]
      rw [hvb]
      exact congrArg _ (List.map_congr_left (fun b _ => hvb b))

@[simp]
theorem eraseReturnTy_renameVars (ren : Var → Var) (fd : FunDecl) :
    eraseReturnTy (fd.renameVars ren) = eraseReturnTy fd := by
  dsimp only [eraseReturnTy, FunDecl.renameVars]
  have hany : (fd.params.map (fun (x, τ) => (ren x, τ))).any (fun (_, τ) => τ.hasMutBorrows) =
      fd.params.any (fun (_, τ) => τ.hasMutBorrows) := by
    simp [List.any_map, Function.comp_def]
  have hsnd : (fd.params.map (fun (x, τ) => (ren x, τ))).map Prod.snd = fd.params.map Prod.snd := by
    simp [List.map_map]
  rw [hany, hsnd]

/-- Apply an identifier substitution `sub` to a translated `HLLC.FunDecl`. -/
def _root_.LeanDev.HLLC.FunDecl.applySubst (sub : IdSubst) (fd_hllc : HLLC.FunDecl) : HLLC.FunDecl where
  name := fd_hllc.name
  params := fd_hllc.params.map (fun (x, τ) => (sub.applyHLLCVar x, τ))
  retTy := fd_hllc.retTy
  body := fd_hllc.body.applySubst sub

/-- Shift all program variables in an `HLLC.FunDecl` by `k`. -/
def _root_.LeanDev.HLLC.FunDecl.shiftVars (k : Nat) (fd_hllc : HLLC.FunDecl) : HLLC.FunDecl :=
  fd_hllc.applySubst (IdSubst.ofShiftVar k)

@[simp] theorem _root_.LeanDev.HLLC.FunDecl.applySubst_name (sub : IdSubst) (fd_hllc : HLLC.FunDecl) :
    (fd_hllc.applySubst sub).name = fd_hllc.name := rfl
@[simp] theorem _root_.LeanDev.HLLC.FunDecl.applySubst_params (sub : IdSubst) (fd_hllc : HLLC.FunDecl) :
    (fd_hllc.applySubst sub).params = fd_hllc.params.map (fun (x, τ) => (sub.applyHLLCVar x, τ)) := rfl
@[simp] theorem _root_.LeanDev.HLLC.FunDecl.applySubst_retTy (sub : IdSubst) (fd_hllc : HLLC.FunDecl) :
    (fd_hllc.applySubst sub).retTy = fd_hllc.retTy := rfl
@[simp] theorem _root_.LeanDev.HLLC.FunDecl.applySubst_body (sub : IdSubst) (fd_hllc : HLLC.FunDecl) :
    (fd_hllc.applySubst sub).body = fd_hllc.body.applySubst sub := rfl

private theorem zip_map_fst_map_gen {α β γ : Type} (ren : Var → Var) (sv : β → γ)
    (params : List (Var × α)) (vals : List β) :
    (((params.map (fun (x, τ) => (ren x, τ))).map Prod.fst).zip (vals.map sv)) =
      ((params.map Prod.fst).zip vals).map (fun (x, v) => (ren x, sv v)) := by
  induction params generalizing vals with
  | nil => rfl
  | cons p ps ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      rcases p with ⟨x, τ⟩
      simp only [List.map_cons, List.zip_cons_cons, ih vs]

theorem _root_.LeanDev.HLLC.FunDecl.applySubst_body_substMany {sub : IdSubst} (hinj : sub.Injective)
    (fd_hllc : HLLC.FunDecl) (vs : List HLLC.Val) :
    ((fd_hllc.applySubst sub).body).substMany
        (((fd_hllc.applySubst sub).params.map Prod.fst).zip (vs.map (HLLC.Val.applySubst sub))) =
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip vs)).applySubst sub := by
  dsimp only [HLLC.FunDecl.applySubst]
  rw [zip_map_fst_map_gen, HLLC.Expr.applySubst_substMany hinj]
  rfl

theorem _root_.LeanDev.HLLC.FunDecl.applySubst_body_substMany_of_fixed {sub : IdSubst} (hinj : sub.Injective)
    (fd_hllc : HLLC.FunDecl) (vs : List HLLC.Val) (hvs : ∀ v ∈ vs, v.applySubst sub = v) :
    ((fd_hllc.applySubst sub).body).substMany (((fd_hllc.applySubst sub).params.map Prod.fst).zip vs) =
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip vs)).applySubst sub := by
  have hmap : vs.map (HLLC.Val.applySubst sub) = vs := by
    rw [List.map_congr_left hvs]; simp
  have h := HLLC.FunDecl.applySubst_body_substMany hinj fd_hllc vs
  rwa [hmap] at h

/-- **Lemma D.2 (`BorrowChecksHLLC.applySubst`)**:
    Preservation of `BorrowChecksHLLC` under any injective, order-preserving `IdSubst`. -/
theorem BorrowChecksHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective) (hord : sub.OrderPreserving)
    {prog : Prog} {prog_hllc : HLLC.Prog} {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    BorrowChecksHLLC prog prog_hllc (fd.renameVars sub.var) (fd_hllc.applySubst sub) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen,
    hparam_regs, hret_regs, hbody_eq, hname_eq, hparams_eq, hret_eq, hbranches⟩ := hbc
  have hfd_body : (fd.renameVars sub.var).body = fd.body.renameVars sub.var := rfl
  refine ⟨absIds.map sub.absId, fun ρ => (A_ext ρ).map (Val.applySubst sub),
    paramVals.map (Val.applySubst sub), Ω₀.applySubst sub,
    S.map (fun (r, Ω') => (r, Ω'.applySubst sub)), K.map (HLLC.Expr.applySubst sub),
    e_body.applySubst sub, hinit.applySubst hinj, hfd_body ▸ heval.applySubst hinj hord,
    by simp [hlen], ?_, hret_regs, ?_, hname_eq, ?_, ?_, ?_⟩
  · intro p hp
    simp only [FunDecl.renameVars, List.mem_map] at hp
    obtain ⟨⟨x, τ⟩, hmem, rfl⟩ := hp
    exact hparam_regs (x, τ) hmem
  · simp only [HLLC.FunDecl.applySubst_body, hbody_eq, initSymWrapHLLC_applySubst hinj, State.applySubst_abs]
  · simp [HLLC.FunDecl.applySubst_params, hparams_eq, FunDecl.renameVars, List.map_map]
  · simp [HLLC.FunDecl.applySubst_retTy, hret_eq]
  · intro i hi
    have hi_orig : i < S.length := by simpa using hi
    rcases hbranches i hi_orig with ⟨Ω', hS_i, hK_i⟩ | ⟨Ω', Ω₁, hS_i, hfinal, hrel⟩
    · left
      refine ⟨Ω'.applySubst sub, ?_, ?_⟩
      · simp [List.getElem_map, hS_i]
      · simp only [List.getElem_map, hK_i]; rfl
    · right
      refine ⟨Ω'.applySubst sub, Ω₁.applySubst sub, ?_, hfinal.applySubst hinj, ?_⟩
      · simp [List.getElem_map, hS_i]
      · have hrel' := hrel.applySubst hinj hord
        rw [finalContHLLC_applySubst] at hrel'
        simpa [List.getElem_map] using hrel'

theorem BorrowChecksHLLC.renameVars {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {ren : Var → Var}
    (hren : Function.Injective ren)
    (hord : ∀ x y : Var, compare (ren x) (ren y) = compare x y)
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    BorrowChecksHLLC prog prog_hllc (fd.renameVars ren) (fd_hllc.applySubst (IdSubst.ofVar ren)) :=
  hbc.applySubst (IdSubst.Injective.ofVar hren)
    (IdSubst.OrderPreserving.ofMonotoneUnnamed hord (fun _ _ => rfl))

/-- **Lemma D.2 (`BorrowChecksHLLC.shiftVars`)**:
    Shifting all declared and body variables of `fd` and `fd_hllc` by `k` preserves `BorrowChecksHLLC`. -/
theorem BorrowChecksHLLC.shiftVars {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (k : Nat)
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    BorrowChecksHLLC prog prog_hllc (fd.shiftVars k) (fd_hllc.shiftVars k) := by
  rw [FunDecl.shiftVars_eq_renameVars]
  exact hbc.applySubst (IdSubst.Injective.ofShiftVar k) (IdSubst.OrderPreserving.ofShiftVar k)

/-! ### Concrete / Plain Symbolic-Value Instantiation (`State.substSym`) -/

@[simp]
theorem Val.substSym_eq_self_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true)
    (σ : SymId) (w : Val) :
    Val.substSym σ w v = v :=
  Val.substSym_of_not_containsSym (Val.containsSym_false_of_isConcrete hv σ) w

@[simp]
theorem State.findAbs?_substSym (Ω : State) (σ : SymId) (w : Val) (absId : AbsId) :
    (Ω.substSym σ w).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substSym σ w) := by
  simp only [State.findAbs?, State.substSym]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hId : (B.substSym σ w).absId = B.absId := rfl
    rw [hId]
    cases B.absId == absId
    · exact ih
    · rfl

theorem State.lookup_substSym {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).lookup h = some (Val.substSym σ w v) := by
  induction h generalizing v with
  | id i =>
    simp only [State.lookup] at hlook ⊢
    simp [hlook]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substSym] at hlook ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      simp [RegionAbs.substSym, hlook]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      simp [ih hpair, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      simp [ih hpair, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      simp [ih hleft, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      simp [ih hright, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      simp [ih hbor, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      simp [ih hloan, Val.substSym]

theorem State.update_substSym {Ω Ω' : State} {h : Hole} {v : Val}
    (hupd : Ω.update h v = some Ω') (σ : SymId) (w : Val) :
    (Ω.substSym σ w).update h (Val.substSym σ w v) = some (Ω'.substSym σ w) := by
  induction h generalizing v Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    apply State.ext
    · intro i'
      by_cases heq : i' = i
      · subst heq; simp
      · have hbeq : (i' == i) = Bool.false := beq_false_of_ne heq
        simp [hbeq]
    · rfl
  | abs absId idx =>
    simp only [State.update, State.findAbs?_substSym] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind, Option.map_some, RegionAbs.substSym, List.length_map] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [hlt, ↓reduceIte, Option.some.injEq]
      apply State.ext
      · intro i; rfl
      · simp only [State.updateAbsVals, State.substSym, List.map_map]
        congr 1
        ext B
        by_cases hB : B.absId = absId
        · simp [RegionAbs.substSym, hB, List.map_set]
        · simp [RegionAbs.substSym, hB]
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rw [State.lookup_substSym hpair σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rw [State.lookup_substSym hpair σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₁ hleft
      rw [State.lookup_substSym hleft σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₀ hright
      rw [State.lookup_substSym hright σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      rw [State.lookup_substSym hbor σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      rw [State.lookup_substSym hloan σ w]
      exact ih hupd

theorem State.update_lookup_self_of_not_insideAbs_eq {Ω : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some w) :
    Ω.update h w = some Ω := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq]
    apply State.ext
    · intro i'
      by_cases heq : i' = i
      · subst heq; simp [hlook]
      · have hbeq : (i' == i) = Bool.false := beq_false_of_ne heq
        simp [hbeq]
    · rfl
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hnotAbs hleft
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hnotAbs hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      exact ih hnotAbs hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      exact ih hnotAbs hloan

/-- If `σ` is fresh in `Ω`, replacing the value `w` at hole `h` (outside region abstractions)
    with `.sym σ τ` (where `w.sizeof = τ.sizeof`) and then substituting `w` for `σ` recovers `Ω` identically. -/
theorem State.substSym_update_sym_of_freshSym {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId} {τ : Ty}
    (hnotAbs : h.insideAbs = Bool.false)
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some w)
    (hupd : Ω.update h (.sym σ τ) = some Ω') (hsize : w.sizeof = τ.sizeof := by rfl) :
    Ω'.substSym σ w = Ω := by
  have hupd_sym := State.update_substSym hupd σ w
  rw [State.substSym_of_freshSym hfresh w] at hupd_sym
  simp only [Val.substSym, beq_self_eq_true, hsize, Bool.and_self, ↓reduceIte] at hupd_sym
  rw [State.update_lookup_self_of_not_insideAbs_eq hnotAbs hlook] at hupd_sym
  exact Option.some.inj hupd_sym.symm

/-! ### Bundled Symbolic-Value Instantiation (`EnvState.substSymEnv` & `EnvState.substSymBindEnv`) -/

/-- Instantiate symbolic identifier `σ` with `w` in `S.Ω` while erasing `symVar σ` from `S.ρ`. -/
def EnvState.substSymEnv (S : EnvState) (σ : SymId) (w : Val) : EnvState where
  Ω := S.Ω.substSym σ w
  ρ := S.ρ.erase (symVar σ)

/-- Instantiate symbolic identifier `σ` with `w` in `S.Ω`, erasing `symVar σ` and binding
    fresh payload symbolic variable `symVar σ_new ↦ hv_new` in `S.ρ`. -/
def EnvState.substSymBindEnv (S : EnvState) (σ : SymId) (w : Val)
    (σ_new : SymId) (hv_new : HLLC.Val) : EnvState where
  Ω := S.Ω.substSym σ w
  ρ := (S.ρ.erase (symVar σ)).set (symVar σ_new) hv_new

@[simp] theorem EnvState.substSymEnv_Ω (S : EnvState) (σ : SymId) (w : Val) :
    (S.substSymEnv σ w).Ω = S.Ω.substSym σ w := rfl
@[simp] theorem EnvState.substSymEnv_ρ (S : EnvState) (σ : SymId) (w : Val) :
    (S.substSymEnv σ w).ρ = S.ρ.erase (symVar σ) := rfl
@[simp] theorem EnvState.substSymBindEnv_Ω (S : EnvState) (σ : SymId) (w : Val)
    (σ_new : SymId) (hv_new : HLLC.Val) :
    (S.substSymBindEnv σ w σ_new hv_new).Ω = S.Ω.substSym σ w := rfl
@[simp] theorem EnvState.substSymBindEnv_ρ (S : EnvState) (σ : SymId) (w : Val)
    (σ_new : SymId) (hv_new : HLLC.Val) :
    (S.substSymBindEnv σ w σ_new hv_new).ρ = (S.ρ.erase (symVar σ)).set (symVar σ_new) hv_new := rfl

@[simp] theorem EnvState.lookup?_substSymBindEnv_symVar_self (S : EnvState) (σ : SymId) (w : Val)
    (σ_new : SymId) (hv_new : HLLC.Val) :
    (S.substSymBindEnv σ w σ_new hv_new).ρ.lookup? (symVar σ_new) = some hv_new := by
  simp [HLLCEnv.lookup?_set]

theorem EnvState.substSym_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (σ : SymId) (w : Val) :
    (S.substSym σ w).applySubst sub = (S.applySubst sub).substSym (sub.sym σ) (w.applySubst sub) := by
  cases S; simp [EnvState.substSym, EnvState.applySubst, ← State.substSym_applySubst hinj]

theorem EnvState.substSymEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (σ : SymId) (w : Val) :
    (S.substSymEnv σ w).applySubst sub =
      (S.applySubst sub).substSymEnv (sub.sym σ) (w.applySubst sub) := by
  rcases S with ⟨Ω, ρ⟩
  simp [EnvState.substSymEnv, EnvState.applySubst, ← State.substSym_applySubst hinj,
    ← HLLCEnv.erase_applySubst hinj]

theorem EnvState.substSymBindEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (σ : SymId) (w : Val) (σ_new : SymId) (hv_new : HLLC.Val) :
    (S.substSymBindEnv σ w σ_new hv_new).applySubst sub =
      (S.applySubst sub).substSymBindEnv (sub.sym σ) (w.applySubst sub)
        (sub.sym σ_new) (hv_new.applySubst sub) := by
  rcases S with ⟨Ω, ρ⟩
  simp [EnvState.substSymBindEnv, EnvState.applySubst, ← State.substSym_applySubst hinj,
    ← HLLCEnv.set_applySubst hinj, ← HLLCEnv.erase_applySubst hinj]

theorem StateRelEnv.of_lookup?_eq_on_wf {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
    (hS : ({ Ω := Ω, ρ := ρ₀ } : EnvState).WF)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ))
    (habs : ∀ A ∈ Ω.abs, ρ₁.lookup? (backVar A.absId) = ρ₀.lookup? (backVar A.absId))
    (hlive : ∀ id w, Ω id = some w → w.isBot = Bool.false →
      ρ₁.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id))
    (htmp : ∀ idx, ρ₁.lookup? (tmpVar idx) = ρ₀.lookup? (tmpVar idx)) :
    StateRelEnv { Ω := Ω, ρ := ρ₀ } { Ω := Ω, ρ := ρ₁ } ∧
      StateRelEnv { Ω := Ω, ρ := ρ₁ } { Ω := Ω, ρ := ρ₀ } := by
  constructor
  · refine .envEquiv (fun σ hn => ?_) (fun A hA => ?_) (fun id w hg hnb => ?_) (fun idx => (htmp idx).symm)
    · obtain ⟨hv, h₀⟩ := hS.toRhoWF.sym_bound σ hn
      exact ⟨hv, h₀, (hsym σ hn).trans h₀⟩
    · obtain ⟨x, b, h₀⟩ := hS.toRhoWF.abs_bound A hA
      exact ⟨x, b, x, b, h₀, (habs A hA).trans h₀, ClosureEquiv.refl _⟩
    · obtain ⟨hv, h₀, hev⟩ := hS.val_coherent id w hg hnb
      exact ⟨hv, hv, h₀, (hlive id w hg hnb).trans h₀, ValLiveAgree.of_evalValWithPrev hev⟩
  · refine .envEquiv (fun σ hn => ?_) (fun A hA => ?_) (fun id w hg hnb => ?_) htmp
    · obtain ⟨hv, h₀⟩ := hS.toRhoWF.sym_bound σ hn
      exact ⟨hv, (hsym σ hn).trans h₀, h₀⟩
    · obtain ⟨x, b, h₀⟩ := hS.toRhoWF.abs_bound A hA
      exact ⟨x, b, x, b, (habs A hA).trans h₀, h₀, ClosureEquiv.refl _⟩
    · obtain ⟨hv, h₀, hev⟩ := hS.val_coherent id w hg hnb
      exact ⟨hv, hv, (hlive id w hg hnb).trans h₀, h₀, ValLiveAgree.of_evalValWithPrev hev⟩

private theorem Hole.uniqueAbsIn_of_not_insideAbs {h : Hole} {Ω : State}
    (hnotAbs : h.insideAbs = Bool.false) : h.UniqueAbsIn Ω := by
  induction h with
  | id _ => trivial
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h _ ih => exact ih hnotAbs

theorem StateRelEnv.substSymEnv_of_freshSym {S : EnvState} {σ : SymId} (w : Val)
    (hS : S.WF) (hfresh : S.FreshSym σ) :
    StateRelEnv S (S.substSymEnv σ w) ∧ StateRelEnv (S.substSymEnv σ w) S := by
  have hΩ : S.Ω.substSym σ w = S.Ω := State.substSym_of_freshSym hfresh w
  rcases S with ⟨Ω, ρ⟩
  dsimp only [EnvState.substSymEnv] at *
  rw [hΩ]
  exact StateRelEnv.of_lookup?_eq_on_wf hS
    (fun σ' hn => by
      have hne : symVar σ' ≠ symVar σ := fun hc => hn (symVar_inj.mp hc ▸ hfresh)
      simp [HLLCEnv.lookup?_erase, hne])
    (fun A _ => by simp [HLLCEnv.lookup?_erase, (symVar_ne_backVar σ A.absId).symm])
    (fun id _ _ _ => by simp [HLLCEnv.lookup?_erase, identToHLLC_ne_symVar id σ])
    (fun idx => by simp [HLLCEnv.lookup?_erase, (symVar_ne_tmpVar σ idx).symm])

theorem StateRelEnv.substSymEnv_update_sym_of_freshSym {S : EnvState} {Ω_r : State} {ρ_r : HLLCEnv}
    {h : Hole} {w : Val} {σ : SymId} {τ : Ty}
    (hS : S.WF) (hnotAbs : h.insideAbs = Bool.false)
    (hfresh : S.FreshSym σ) (hlook : S.lookup h = some w)
    (hupd : S.Ω.update h (.sym σ τ) = some Ω_r)
    (hρ_r : ∀ k, k ≠ symVar σ → ρ_r.lookup? k = S.ρ.lookup? k)
    (hsize : w.sizeof = τ.sizeof := by rfl) :
    StateRelEnv S ((S.stepTo Ω_r ρ_r).substSymEnv σ w) ∧
      StateRelEnv ((S.stepTo Ω_r ρ_r).substSymEnv σ w) S := by
  have hΩ : Ω_r.substSym σ w = S.Ω :=
    State.substSym_update_sym_of_freshSym hnotAbs hfresh hlook hupd hsize
  rcases S with ⟨Ω, ρ⟩
  dsimp only [EnvState.stepTo, EnvState.substSymEnv] at *
  rw [hΩ]
  exact StateRelEnv.of_lookup?_eq_on_wf hS
    (fun σ' hn => by
      have hne : symVar σ' ≠ symVar σ := fun hc => hn (symVar_inj.mp hc ▸ hfresh)
      simp [HLLCEnv.lookup?_erase, hne, hρ_r _ hne])
    (fun A _ => by
      have hne := (symVar_ne_backVar σ A.absId).symm
      simp [HLLCEnv.lookup?_erase, hne, hρ_r _ hne])
    (fun id _ _ _ => by
      have hne := identToHLLC_ne_symVar id σ
      simp [HLLCEnv.lookup?_erase, hne, hρ_r _ hne])
    (fun idx => by
      have hne := (symVar_ne_tmpVar σ idx).symm
      simp [HLLCEnv.lookup?_erase, hne, hρ_r _ hne])

theorem StateRelEnv.substSymBindEnv_left_of_freshSym {S : EnvState} {Ω_r : State} {ρ_r : HLLCEnv}
    {h : Hole} {v₀ : Val} {hv₀ : HLLC.Val} {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    (hS : S.WF) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : S.lookup h = some (.left v₀ τ₁))
    (hv₀_plain : v₀.isPlainVal = Bool.true)
    (heval₀ : EvalVal S.Ω S.ρ v₀ (some hv₀))
    (hfresh : S.FreshSym σ) (hfresh₀ : S.FreshSym σ₀)
    (hupd : S.Ω.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (hρ_r : ∀ k, k ≠ symVar σ → ρ_r.lookup? k = S.ρ.lookup? k)
    (hsize₀ : v₀.sizeof = τ₀.sizeof := by rfl)
    (hty₀ : v₀.ty = τ₀ := by first | rfl | assumption) :
    StateRelEnv S
      ((S.stepTo Ω_r ρ_r).substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀) := by
  let Ω_sym := Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)
  have hlook₀ : S.lookup (.step h .left) = some v₀ := by
    simp [EnvState.lookup, State.lookup] at hlook ⊢; simp [hlook]
  have hupd_sym : S.Ω.update (.step h .left) (.sym σ₀ τ₀) = some Ω_sym := by
    have hu := State.update_substSym hupd σ (.left (.sym σ₀ τ₀) τ₁)
    rw [State.substSym_of_freshSym hfresh] at hu
    have hsize_sum : (Val.left (.sym σ₀ τ₀) τ₁).sizeof = (Ty.sum τ₀ τ₁).sizeof := rfl
    simp only [Val.substSym, beq_self_eq_true, hsize_sum, Bool.and_self, ↓reduceIte] at hu
    simp only [State.update]; simp only [EnvState.lookup] at hlook; rw [hlook]; exact hu
  have htosym : StateRelEnv S (S.stepTo Ω_sym (S.ρ.set (symVar σ₀) hv₀)) :=
    .toSymbolic hlook₀ hv₀_plain hfresh₀ hupd_sym heval₀ hsize₀ hty₀
      (Hole.uniqueAbsIn_of_not_insideAbs hnotAbs)
  have hwf_sym : (S.stepTo Ω_sym (S.ρ.set (symVar σ₀) hv₀)).WF := htosym.preserves_wf hS
  refine .trans htosym ((StateRelEnv.of_lookup?_eq_on_wf hwf_sym
    (fun σ' hn => ?_) (fun A _ => ?_) (fun id _ _ _ => ?_) (fun idx => ?_)).1)
  · by_cases heq : σ' = σ₀
    · subst heq; simp [HLLCEnv.lookup?_set]
    · have hne₀ : symVar σ' ≠ symVar σ₀ := fun hc => heq (symVar_inj.mp hc)
      rcases EnvState.containsSym_of_update hupd_sym (Classical.not_not.mp hn) with hv | hΩ
      · simp [Val.containsSym] at hv; exact False.elim (heq hv)
      · have hne : symVar σ' ≠ symVar σ := fun hc => hfresh (symVar_inj.mp hc ▸ hΩ)
        simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, hne₀, hne, hρ_r _ hne]
  · simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
      (symVar_ne_backVar σ₀ A.absId).symm, (symVar_ne_backVar σ A.absId).symm,
      hρ_r _ (symVar_ne_backVar σ A.absId).symm]
  · simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
      identToHLLC_ne_symVar id σ₀, identToHLLC_ne_symVar id σ,
      hρ_r _ (identToHLLC_ne_symVar id σ)]
  · simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
      (symVar_ne_tmpVar σ₀ idx).symm, (symVar_ne_tmpVar σ idx).symm,
      hρ_r _ (symVar_ne_tmpVar σ idx).symm]

theorem StateRelEnv.substSymBindEnv_right_of_freshSym {S : EnvState} {Ω_r : State} {ρ_r : HLLCEnv}
    {h : Hole} {v₁ : Val} {hv₁ : HLLC.Val} {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hS : S.WF) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : S.lookup h = some (.right v₁ τ₀))
    (hv₁_plain : v₁.isPlainVal = Bool.true)
    (heval₁ : EvalVal S.Ω S.ρ v₁ (some hv₁))
    (hfresh : S.FreshSym σ) (hfresh₁ : S.FreshSym σ₁)
    (hupd : S.Ω.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (hρ_r : ∀ k, k ≠ symVar σ → ρ_r.lookup? k = S.ρ.lookup? k)
    (hsize₁ : v₁.sizeof = τ₁.sizeof := by rfl)
    (hty₁ : v₁.ty = τ₁ := by first | rfl | assumption) :
    StateRelEnv S
      ((S.stepTo Ω_r ρ_r).substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁) := by
  let Ω_sym := Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)
  have hlook₁ : S.lookup (.step h .right) = some v₁ := by
    simp [EnvState.lookup, State.lookup] at hlook ⊢; simp [hlook]
  have hupd_sym : S.Ω.update (.step h .right) (.sym σ₁ τ₁) = some Ω_sym := by
    have hu := State.update_substSym hupd σ (.right (.sym σ₁ τ₁) τ₀)
    rw [State.substSym_of_freshSym hfresh] at hu
    have hsize_sum : (Val.right (.sym σ₁ τ₁) τ₀).sizeof = (Ty.sum τ₀ τ₁).sizeof := rfl
    simp only [Val.substSym, beq_self_eq_true, hsize_sum, Bool.and_self, ↓reduceIte] at hu
    simp only [State.update]; simp only [EnvState.lookup] at hlook; rw [hlook]; exact hu
  have htosym : StateRelEnv S (S.stepTo Ω_sym (S.ρ.set (symVar σ₁) hv₁)) :=
    .toSymbolic hlook₁ hv₁_plain hfresh₁ hupd_sym heval₁ hsize₁ hty₁
      (Hole.uniqueAbsIn_of_not_insideAbs hnotAbs)
  have hwf_sym : (S.stepTo Ω_sym (S.ρ.set (symVar σ₁) hv₁)).WF := htosym.preserves_wf hS
  refine .trans htosym ((StateRelEnv.of_lookup?_eq_on_wf hwf_sym
    (fun σ' hn => ?_) (fun A _ => ?_) (fun id _ _ _ => ?_) (fun idx => ?_)).1)
  · by_cases heq : σ' = σ₁
    · subst heq; simp [HLLCEnv.lookup?_set]
    · have hne₁ : symVar σ' ≠ symVar σ₁ := fun hc => heq (symVar_inj.mp hc)
      rcases EnvState.containsSym_of_update hupd_sym (Classical.not_not.mp hn) with hv | hΩ
      · simp [Val.containsSym] at hv; exact False.elim (heq hv)
      · have hne : symVar σ' ≠ symVar σ := fun hc => hfresh (symVar_inj.mp hc ▸ hΩ)
        simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, hne₁, hne, hρ_r _ hne]
  · simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
      (symVar_ne_backVar σ₁ A.absId).symm, (symVar_ne_backVar σ A.absId).symm,
      hρ_r _ (symVar_ne_backVar σ A.absId).symm]
  · simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
      identToHLLC_ne_symVar id σ₁, identToHLLC_ne_symVar id σ,
      hρ_r _ (identToHLLC_ne_symVar id σ)]
  · simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase,
      (symVar_ne_tmpVar σ₁ idx).symm, (symVar_ne_tmpVar σ idx).symm,
      hρ_r _ (symVar_ne_tmpVar σ idx).symm]

end LeanDev.LLBCSharp
