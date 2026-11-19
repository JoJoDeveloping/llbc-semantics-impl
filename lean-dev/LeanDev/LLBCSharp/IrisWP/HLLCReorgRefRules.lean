import LeanDev.LLBCSharp.IrisWP.HLLCEvalRules

/-!
# HLLC Reorganization, Abstraction Refinement & Statement Branching `wp` Rules

StepEval-free `HLLC.Iris.wp` rules for:
1. `holeUpdateExprHLLC` and `applyReorgEndMut` (non-abs & abs + closure application).
2. `applyReorgEndAbs`.
3. `ToAbsHLLC`, `MergeAbsHLLC`, and `synthesizeAbsPermCont` (plus closure applications).
4. `initSymWrapHLLC`, `finalContHLLC`, and `ite` / `matchSum` branching helpers.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.HLLC
open LeanDev.HLLC.Iris

/-! ## 0. Length & Temporary-Variable Hygiene Helpers -/

theorem activeLoansMutTyped_length (v : Val) :
    v.activeLoansMutTyped.length = v.activeLoansMut.length := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | loanMut _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp [Val.activeLoansMutTyped, Val.activeLoansMut, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeLoansMutTyped, Val.activeLoansMut] using ih

theorem activeBorrowsMutTyped_length (v : Val) :
    v.activeBorrowsMutTyped.length = v.activeBorrowsMut.length := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | borrowMut ℓ w _ =>
    simp [Val.activeBorrowsMutTyped, Val.activeBorrowsMut]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.activeBorrowsMutTyped, Val.activeBorrowsMut, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeBorrowsMutTyped, Val.activeBorrowsMut] using ih

theorem loansMutTyped_length (A : RegionAbs) :
    A.loansMutTyped.length = A.numLoansMut := by
  simp only [RegionAbs.loansMutTyped, RegionAbs.numLoansMut, RegionAbs.loansMut,
    List.length_flatMap]
  congr 1; apply List.map_congr_left; intro v _; exact activeLoansMutTyped_length v

theorem borrowsMutTyped_length (A : RegionAbs) :
    A.borrowsMutTyped.length = A.numBorrowsMut := by
  simp only [RegionAbs.borrowsMutTyped, RegionAbs.numBorrowsMut, RegionAbs.borrowsMut,
    List.length_flatMap]
  congr 1; apply List.map_congr_left; intro v _; exact activeBorrowsMutTyped_length v

theorem hasVar_tmpVar_holeToExprHLLC_false {h : Hole} {e : HLLC.Expr}
    (htr : holeToExprHLLC h = some e) (idx : Nat) :
    e.hasVar (tmpVar idx) = Bool.false := by
  induction h generalizing e with
  | id x =>
    simp only [holeToExprHLLC, Option.some.injEq] at htr; subst htr
    exact beq_false_of_ne (identToHLLC_ne_tmpVar x idx)
  | abs _ _ => simp [holeToExprHLLC] at htr
  | step h δ ih =>
    cases δ with
    | fst | snd =>
      simp only [holeToExprHLLC, Option.map_eq_some_iff] at htr
      rcases htr with ⟨e', he', he_eq⟩; rw [← he_eq]
      exact @ih e' he'
    | left | right =>
      simp only [holeToExprHLLC, Option.map_eq_some_iff] at htr
      rcases htr with ⟨e', he', he_eq⟩; rw [← he_eq]
      have hsub := @ih e' he'
      by_cases h0 : tmpVar 0 = tmpVar idx
      · rw [← h0] at hsub ⊢; simp [HLLC.Expr.hasVar, hsub]
      · simp [HLLC.Expr.hasVar, hsub, beq_false_of_ne h0]
    | borrowMut | loanShr => exact ih htr

theorem hasVar_tmpVar_holeToExprStateHLLC_false {Ω : State} {h : Hole} {e : HLLC.Expr}
    (htr : holeToExprStateHLLC Ω h = some e) (idx : Nat) :
    e.hasVar (tmpVar idx) = Bool.false := by
  dsimp only [holeToExprStateHLLC] at htr
  split at htr
  · cases htr; exact beq_false_of_ne (symVar_ne_tmpVar _ idx)
  · cases htr; exact beq_false_of_ne (symVar_ne_tmpVar _ idx)
  · cases htr
  · cases htr
  · cases htr
  · exact hasVar_tmpVar_holeToExprHLLC_false htr idx

/-! ## 1. `holeUpdateExprHLLC` & `applyReorgEndMut` `wp` Rules -/

theorem holeUpdateExprHLLC_root_eq {ρ : HLLCEnv} {h : Hole} {rhs e_upd : HLLC.Expr}
    {x_root : Var} {id_root : Ident} {hv_v hv_upd : HLLC.Val}
    (htr : holeUpdateExprHLLC h rhs = some (x_root, e_upd))
    (hval : holeUpdateVal? ρ h hv_v = some (id_root, hv_upd)) :
    x_root = identToHLLC id_root := by
  induction h generalizing rhs e_upd hv_v with
  | id x =>
    simp only [holeUpdateExprHLLC, Option.some.injEq, Prod.mk.injEq] at htr
    simp only [holeUpdateVal?, Option.some.injEq, Prod.mk.injEq] at hval
    rw [← htr.1, ← hval.1]
  | abs _ _ => simp [holeUpdateExprHLLC] at htr
  | step h δ ih =>
    cases δ with
    | borrowMut | loanShr | left | right => exact ih htr hval
    | fst =>
      dsimp only [holeUpdateExprHLLC] at htr
      cases he : holeToExprHLLC h with
      | none => simp [he] at htr
      | some e =>
        simp only [he] at htr
        dsimp only [holeUpdateVal?] at hval
        cases hep : evalHolePrev? ρ h with
        | none => simp [hep] at hval
        | some w =>
          cases w with
          | pair _ _ => simp only [hep] at hval; exact ih htr hval
          | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [hep] at hval
    | snd =>
      dsimp only [holeUpdateExprHLLC] at htr
      cases he : holeToExprHLLC h with
      | none => simp [he] at htr
      | some e =>
        simp only [he] at htr
        dsimp only [holeUpdateVal?] at hval
        cases hep : evalHolePrev? ρ h with
        | none => simp [hep] at hval
        | some w =>
          cases w with
          | pair _ _ => simp only [hep] at hval; exact ih htr hval
          | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [hep] at hval

theorem wp_substMany_holeUpdateExprHLLC {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv} {h : Hole} {rhs e_upd : HLLC.Expr}
    {x_root : Var} {id_root : Ident} {hv_v hv_upd : HLLC.Val}
    (htr : holeUpdateExprHLLC h rhs = some (x_root, e_upd))
    (hval : holeUpdateVal? ρ h hv_v = some (id_root, hv_upd))
    (hrhs : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (rhs.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_v)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e_upd.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv_upd)) := by
  induction h generalizing rhs e_upd hv_v Φ with
  | id x =>
    simp only [holeUpdateExprHLLC, Option.some.injEq, Prod.mk.injEq] at htr
    simp only [holeUpdateVal?, Option.some.injEq, Prod.mk.injEq] at hval
    rw [← htr.2, ← hval.2]; exact hrhs Φ
  | abs _ _ => simp [holeUpdateExprHLLC] at htr
  | step h δ ih =>
    cases δ with
    | borrowMut | loanShr => exact ih htr hval hrhs Φ
    | left =>
      refine ih htr hval (fun Ψ => ?_) Φ
      simp only [substMany_inl, wpWith_inl, hrhs, bindVal_val, fupd_idem_eq]
    | right =>
      refine ih htr hval (fun Ψ => ?_) Φ
      simp only [substMany_inr, wpWith_inr, hrhs, bindVal_val, fupd_idem_eq]
    | fst =>
      dsimp only [holeUpdateExprHLLC] at htr
      cases he : holeToExprHLLC h with
      | none => simp [he] at htr
      | some e =>
        simp only [he] at htr
        dsimp only [holeUpdateVal?] at hval
        cases hep : evalHolePrev? ρ h with
        | none => simp [hep] at hval
        | some w =>
          cases w with
          | pair va vb =>
            simp only [hep] at hval
            refine ih htr hval (fun Ψ => ?_) Φ
            simp only [substMany_pair, substMany_snd, wpWith_pair, hrhs, bindVal_val, wpWith_snd]
            rw [wp_substMany_holeToExprHLLC he hep]
            simp only [bindVal_val, fupd_idem_eq]
          | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [hep] at hval
    | snd =>
      dsimp only [holeUpdateExprHLLC] at htr
      cases he : holeToExprHLLC h with
      | none => simp [he] at htr
      | some e =>
        simp only [he] at htr
        dsimp only [holeUpdateVal?] at hval
        cases hep : evalHolePrev? ρ h with
        | none => simp [hep] at hval
        | some w =>
          cases w with
          | pair va vb =>
            simp only [hep] at hval
            refine ih htr hval (fun Ψ => ?_) Φ
            simp only [substMany_pair, substMany_fst, wpWith_pair, wpWith_fst]
            rw [wp_substMany_holeToExprHLLC he hep]
            simp only [bindVal_val, fupd_idem_eq]
            rw [hrhs]
            simp only [bindVal_val, fupd_idem_eq]
          | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [hep] at hval

theorem wp_substMany_applyReorgEndMut_nonAbs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {h_loan h_borrow : Hole} {e_v e_upd : HLLC.Expr} {x_root : Var} {id_root : Ident}
    {hv_v hv_upd : HLLC.Val} {k : HLLC.Expr}
    (htr : holeToExprStateHLLC Ω h_borrow = some e_v)
    (hnotAbs : ∀ absId idx, h_loan.root ≠ .abs absId idx)
    (hupdExpr : holeUpdateExprHLLC h_loan e_v = some (x_root, e_upd))
    (hupdVal : holeUpdateVal? ρ h_loan hv_v = some (id_root, hv_upd))
    (he_v : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_v.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_v)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (ρ.set (identToHLLC id_root) hv_upd)) Φ := by
  have hroot : x_root = identToHLLC id_root := holeUpdateExprHLLC_root_eq hupdExpr hupdVal
  have hnotAbs' : ∀ absId idx, h_loan.root ≠ .abs absId idx := hnotAbs
  dsimp only [applyReorgEndMut]
  cases hr : h_loan.root with
  | abs absId idx => exact False.elim (hnotAbs' absId idx hr)
  | id _ =>
    simp only [htr, hupdExpr]
    rw [wp_substMany_letIn_bind, wp_substMany_holeUpdateExprHLLC hupdExpr hupdVal he_v,
      bindVal_val, fupd_wpWith, hroot]

theorem wp_substMany_applyReorgEndMut_nonAbs_applyHoleUpdateEnv {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State}
    {ρ : HLLCEnv} {h_loan h_borrow : Hole} {e_v e_upd : HLLC.Expr} {x_root : Var}
    {id_root : Ident} {hv_v hv_upd : HLLC.Val} {k : HLLC.Expr}
    (htr : holeToExprStateHLLC Ω h_borrow = some e_v)
    (hnotAbs : ∀ absId idx, h_loan.root ≠ .abs absId idx)
    (hupdExpr : holeUpdateExprHLLC h_loan e_v = some (x_root, e_upd))
    (hupdVal : holeUpdateVal? ρ h_loan hv_v = some (id_root, hv_upd))
    (he_v : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_v.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_v)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (applyHoleUpdateEnv ρ h_loan (some hv_v))) Φ := by
  simp only [applyHoleUpdateEnv, Option.bind_some, hupdVal]
  exact wp_substMany_applyReorgEndMut_nonAbs htr hnotAbs hupdExpr hupdVal he_v Φ

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction hl with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih⟩
    rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
    exact absurd (hf _ _ heq) fun heq' => h b hb heq'.symm

theorem nodup_map_tmpVar_range (base n : Nat) :
    ((List.range n).map (fun i => tmpVar (base + i))).Nodup :=
  nodup_map_of_inj (fun _ _ h => by have := tmpVar_inj.mp h; omega) List.nodup_range

theorem forall₂_lookup?_setList_of_nodup (ρ : HLLCEnv) {xs : List Var} {vs : List HLLC.Val}
    (hnodup : xs.Nodup) (hlen : xs.length = vs.length) :
    List.Forall₂ (fun x hv => (setList ρ (xs.zip vs)).lookup? x = some hv) xs vs := by
  induction xs generalizing ρ vs with
  | nil => cases vs <;> simp_all
  | cons x xs ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      simp only [List.zip_cons_cons, setList_cons]
      refine .cons ?_ (ih (ρ.set x v) hnodup.2 hlen)
      refine (lookup?_setList_of_not_mem _ _ ?_).trans (by simp)
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨y, _⟩, hzip, rfl⟩
      exact hnodup.1 (List.of_mem_zip hzip).1

theorem substMany_setList_of_hasVar_false (ρ : HLLCEnv) (bs : List (Var × HLLC.Val))
    {e : HLLC.Expr} (hno : ∀ p ∈ bs, e.hasVar p.1 = Bool.false) :
    e.substMany (setList ρ bs) = e.substMany ρ := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons p bs ih =>
    rw [setList_cons, ih _ (fun q hq => hno q (.tail _ hq)),
      substMany_set_of_hasVar_false (hno p (.head _))]

theorem hasVar_mkTupleExpr_false (es : List HLLC.Expr) (z : Var)
    (hes : ∀ e ∈ es, e.hasVar z = Bool.false) :
    (mkTupleExpr es).hasVar z = Bool.false := by
  match es with
  | [] => rfl
  | [e] => exact hes e (.head _)
  | e :: e' :: rest =>
    simp only [mkTupleExpr, HLLC.Expr.hasVar, hes e (.head _), Bool.false_or]
    exact hasVar_mkTupleExpr_false (e' :: rest) z (fun a ha => hes a (.tail _ ha))

def lookupLoanVal (table : List ((Loan × HLLC.Ty) × HLLC.Val)) (p : Loan × HLLC.Ty) : HLLC.Val :=
  match table.findSome? (fun (q, v) => if q == p then some v else none) with
  | some v => v
  | none => defaultValOfHLLCTy p.2

theorem hasVar_lookupLoanExpr_false (table : List ((Loan × HLLC.Ty) × HLLC.Expr))
    (p : Loan × HLLC.Ty) (z : Var)
    (ht : ∀ entry ∈ table, entry.2.hasVar z = Bool.false) :
    (lookupLoanExpr table p).hasVar z = Bool.false := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨q, e⟩
    dsimp only [lookupLoanExpr] at ih ⊢
    by_cases hq : q == p
    · simp only [List.findSome?_cons, hq, ↓reduceIte]
      exact ht (q, e) (.head _)
    · simp only [List.findSome?_cons, hq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun a ha => ht a (.tail _ ha))

theorem wp_substMany_lookupLoanExpr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    {table_e : List ((Loan × HLLC.Ty) × HLLC.Expr)} {table_v : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (ht : List.Forall₂ (fun a b => a.1 = b.1 ∧ ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (a.2.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val b.2))) table_e table_v)
    (p : Loan × HLLC.Ty) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((lookupLoanExpr table_e p).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (lookupLoanVal table_v p))) := by
  induction table_e generalizing table_v with
  | nil =>
    cases ht
    simp only [lookupLoanExpr, lookupLoanVal, List.findSome?_nil, substMany_val, wpWith_val]
  | cons p_e rest_e ih =>
    cases ht with
    | cons hhd hrest =>
      rcases hhd with ⟨hq, he⟩
      simp only [lookupLoanExpr, lookupLoanVal, List.findSome?_cons]
      rw [← hq]
      by_cases hmatch : p_e.1 == p
      · simp only [hmatch, ↓reduceIte, he]
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; exact ih hrest

theorem wp_app_val_expr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} (f : HLLC.Val) {ea : HLLC.Expr} {va : HLLC.Val}
    (ha : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ea Ψ = iprop(|={E}=> Ψ (.val va)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (.app (.val f) ea) Φ =
      HLLC.Iris.wpWith MSpecs E prog (.app (.val f) (.val va)) Φ := by
  simp only [wpWith_app, wpWith_val, bindVal_val, ha]

private theorem forall₂_map_var_zip_lookup {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    {qs : List (Loan × HLLC.Ty)} {xs : List Var} {vs : List HLLC.Val}
    (hlen : qs.length = xs.length)
    (hfor : List.Forall₂ (fun x hv => ρ.lookup? x = some hv) xs vs) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (a.2.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val b.2)))
      ((qs.zip xs).map fun (q, x) => (q, HLLC.Expr.var x)) (qs.zip vs) := by
  induction qs generalizing xs vs with
  | nil =>
    cases xs with
    | nil => cases hfor; exact .nil
    | cons _ _ => cases hlen
  | cons q qs ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs =>
      cases hfor with
      | cons hx hrest =>
        simp only [List.zip_cons_cons, List.map_cons]
        refine .cons ⟨rfl, fun Ψ => ?_⟩ (ih (Nat.succ.inj hlen) hrest)
        simp only [substMany_var_of_lookup?_some hx, wpWith_val]

theorem wp_substMany_applyReorgEndMut_abs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω Ω₁ Ω' : State} {ρ : HLLCEnv}
    {h_loan h_borrow : Hole} {absId : AbsId} {idx : Nat} {A A' : RegionAbs}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} {e_v k : HLLC.Expr}
    (htr : holeToExprStateHLLC Ω h_borrow = some e_v)
    (hroot : h_loan.root = .abs absId idx)
    (hA : Ω.findAbs? absId = some A)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ' v))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hA' : Ω'.findAbs? absId = some A')
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyReorgEndMut Ω h_loan h_borrow k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (ρ.set (backVar absId)
        (.lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ e_v).substMany (ρ.erase (tmpVar 0))))))
        Φ := by
  simp only [applyReorgEndMut, htr, hroot, hA, hloan, hbor, hupd₁, hupd₂, hA']
  change HLLC.Iris.wpWith MSpecs E prog
    ((HLLC.Expr.letIn (backVar absId)
      (.lam (tmpVar 0) (mkReorgEndMutClosureBody absId A A' ℓ τ e_v)) k).substMany ρ) Φ = _
  rw [wp_substMany_letIn_bind, substMany_lam, wpWith_lam, bindVal_val, fupd_wpWith]

private theorem forall₂_map_pair {α β γ : Type} {f : α → β} {g : α → γ} {R : β → γ → Prop}
    (l : List α) (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem wp_app_endMutClosure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (absId : AbsId) (A A' : RegionAbs) (ℓ : Loan) (τ : Ty)
    {e_v : HLLC.Expr} {hv_v oldClosure : HLLC.Val} {remHVs : List HLLC.Val}
    (hlook : ρ.lookup? (backVar absId) = some oldClosure)
    (he_v : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_v.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_v)))
    (he_v_noTmp : ∀ j, e_v.hasVar (tmpVar j) = Bool.false)
    (hlen : remHVs.length = A'.numLoansMut) (Φ : Post GF) :
    let fullTable := ((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip remHVs
    let fullHVs := A.loansMutTyped.map (lookupLoanVal fullTable)
    HLLC.Iris.wpWith MSpecs E prog
      (.app (.val (.lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ e_v).substMany (ρ.erase (tmpVar 0)))))
        (.val (mkTupleVal remHVs))) Φ =
      HLLC.Iris.wpWith MSpecs E prog (.app (.val oldClosure) (.val (mkTupleVal fullHVs))) Φ := by
  dsimp only [mkReorgEndMutClosureBody]
  rw [wpWith_app_val, subst_substMany_erase]
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal remHVs)
  let m' := A'.numLoansMut
  let remVars := (List.range m').map (fun j => tmpVar (1 + j))
  let remTable := (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
  let fullTable := ((ℓ, eraseTySharp τ), e_v) :: remTable
  let fullArgs := A.loansMutTyped.map (lookupLoanExpr fullTable)
  have hvars : ∀ x ∈ remVars, ∀ j, 1 + m' ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno_inner : ∀ j, 1 + m' ≤ j →
      (HLLC.Expr.app (.var (backVar absId)) (mkTupleExpr fullArgs)).hasVar (tmpVar j) =
        Bool.false := by
    intro j hj
    simp only [HLLC.Expr.hasVar, beq_false_of_ne (backVar_ne_tmpVar absId j), Bool.false_or]
    refine hasVar_mkTupleExpr_false fullArgs (tmpVar j) (fun a ha => ?_)
    rcases List.mem_map.mp ha with ⟨q, _, rfl⟩
    refine hasVar_lookupLoanExpr_false fullTable q (tmpVar j) (fun entry he => ?_)
    rcases List.mem_cons.mp he with rfl | hmem
    · exact he_v_noTmp j
    · rcases List.mem_map.mp hmem with ⟨⟨q', x⟩, hzip, rfl⟩
      exact beq_false_of_ne (hvars x (List.of_mem_zip hzip).2 j hj)
  have hlen_rem : remVars.length = remHVs.length := by simp [remVars, m', hlen]
  change HLLC.Iris.wpWith MSpecs E prog
      ((letTuple remVars (.var (tmpVar 0))
        (.app (.var (backVar absId)) (mkTupleExpr fullArgs)) (1 + m')).substMany ρ₀) Φ = _
  have hρ0_tmp : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal remHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0_tmp, wpWith_val,
    bindVal_val, fupd_wpWith, wp_substMany_letTuple_val hlen_rem hvars hno_inner Φ]
  let ρ₁ := setList ρ₀ (remVars.zip remHVs)
  have hback : ρ₁.lookup? (backVar absId) = some oldClosure := by
    refine (lookup?_setList_of_not_mem _ _ ?_).trans ?_
    · intro hmem; rcases List.mem_map.mp hmem with ⟨⟨x, _⟩, hzip, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hzip).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar absId (1 + i) hi.symm
    · simp only [ρ₀, HLLCEnv.lookup?_set, backVar_ne_tmpVar absId 0, ↓reduceIte]
      exact hlook
  change HLLC.Iris.wpWith MSpecs E prog
      ((HLLC.Expr.app (.var (backVar absId)) (mkTupleExpr fullArgs)).substMany ρ₁) Φ = _
  simp only [substMany_app, substMany_var_of_lookup?_some hback]
  refine wp_app_val_expr oldClosure (fun Ψ => ?_) Φ
  have he_v1 : ∀ Ψ' : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e_v.substMany ρ₁) Ψ' = iprop(|={E}=> Ψ' (.val hv_v)) := by
    intro Ψ'
    have hs1 : e_v.substMany ρ₁ = e_v.substMany ρ₀ := by
      refine substMany_setList_of_hasVar_false ρ₀ (remVars.zip remHVs) (fun p hp => ?_)
      rcases List.mem_map.mp (List.of_mem_zip hp).1 with ⟨i, _, hi⟩
      rw [← hi]; exact he_v_noTmp (1 + i)
    have hs0 : e_v.substMany ρ₀ = e_v.substMany ρ :=
      substMany_set_of_hasVar_false (he_v_noTmp 0) ρ (mkTupleVal remHVs)
    rw [hs1, hs0]; exact he_v Ψ'
  have hfor_rem : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) remVars remHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m') hlen_rem
  have hlen_typed : A'.loansMutTyped.length = remVars.length := by
    simp [remVars, m', loansMutTyped_length]
  have htable_for :
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ∀ Ψ' : Post GF,
        HLLC.Iris.wpWith MSpecs E prog (a.2.substMany ρ₁) Ψ' = iprop(|={E}=> Ψ' (.val b.2)))
        fullTable (((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip remHVs) :=
    .cons ⟨rfl, he_v1⟩ (forall₂_map_var_zip_lookup hlen_typed hfor_rem)
  refine wp_substMany_mkTupleExpr_vals (es := fullArgs) ?_ Ψ
  exact forall₂_map_pair A.loansMutTyped (fun q _ => wp_substMany_lookupLoanExpr htable_for q)

/-! ## 2. `applyReorgEndAbs` `wp` Rules -/

private theorem hasVar_tmpVar_foldr_endAbs_alias (pairs : List (Unnamed × SymId × Ty))
    (k_shr : HLLC.Expr) (idx : Nat) (hk : k_shr.hasVar (tmpVar idx) = Bool.false) :
    (pairs.foldr (fun (u, σ, _) acc =>
      HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).hasVar (tmpVar idx) =
        Bool.false := by
  induction pairs with
  | nil => exact hk
  | cons p rest ih =>
    rcases p with ⟨u, σ, _⟩
    simp only [List.foldr_cons, HLLC.Expr.hasVar,
      beq_false_of_ne (symVar_ne_tmpVar σ idx), Bool.false_or, ih, Bool.and_false]

private theorem wp_substMany_endAbs_foldr_alias {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog}
    (pairs : List (Unnamed × SymId × Ty)) (symHVs : List HLLC.Val)
    (k_shr : HLLC.Expr) (ρ : HLLCEnv)
    (hfor : List.Forall₂ (fun p hv => ρ.lookup? (symVar p.2.1) = some hv) pairs symHVs)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((pairs.foldr (fun (u, σ, _) acc =>
          HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k_shr.substMany (setList ρ ((pairs.map fun (u, _, _) => anonVar u).zip symHVs))) Φ := by
  induction pairs generalizing symHVs ρ with
  | nil => cases hfor; rfl
  | cons p rest ih =>
    cases hfor with
    | cons hhd hrest =>
      rcases p with ⟨u, σ, τ⟩
      rw [List.foldr_cons, wp_substMany_letIn_bind, substMany_var_of_lookup?_some hhd, wpWith_val,
        bindVal_val, fupd_wpWith, List.map_cons, List.zip_cons_cons, setList_cons]
      refine ih _ _ (List.Forall₂.imp (fun {p' _} hp' => ?_) hrest)
      simp only [HLLCEnv.lookup?_set, (anonVar_ne_symVar u p'.2.1).symm, ↓reduceIte]
      exact hp'

private theorem forall₂_of_map_left {α β γ : Type} {f : α → β} {R : β → γ → Prop}
    {S : α → γ → Prop} {l : List α} {ys : List γ} (h : List.Forall₂ R (l.map f) ys)
    (hconv : ∀ a c, R (f a) c → S a c) : List.Forall₂ S l ys := by
  induction l generalizing ys with
  | nil => cases h; exact .nil
  | cons a l ih => cases h with | cons ha hl => exact .cons (hconv a _ ha) (ih hl)

theorem wp_substMany_applyReorgEndAbs_mono {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty)) (k_shr : HLLC.Expr)
    {f_back : HLLC.Val} (hlook : ρ.lookup? (backVar A.absId) = some f_back)
    (hnodup : (pairs.map fun p => p.2.1).Nodup)
    (hk : ∀ j, 1 ≤ j → k_shr.hasVar (tmpVar j) = Bool.false)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (.app (.val f_back) (.val (.lit .unit)))
      (bindVal Φ fun v_tup => iprop(
        ∃ symHVs : List HLLC.Val,
          ⌜v_tup = mkTupleVal symHVs ∧ symHVs.length = pairs.length⌝ ∗
          HLLC.Iris.wpWith MSpecs E prog
            (k_shr.substMany
              (setList
                (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip symHVs))
                ((pairs.map fun (u, _, _) => anonVar u).zip symHVs))) Φ)) ⊢
      HLLC.Iris.wpWith MSpecs E prog ((applyReorgEndAbs A pairs k_shr).substMany ρ) Φ := by
  dsimp only [applyReorgEndAbs]
  rw [wp_substMany_letTuple_bind]
  simp only [substMany_app, substMany_var_of_lookup?_some hlook, substMany_val]
  refine wpWith_mono (fun r => ?_)
  cases r with
  | panic => exact .rfl
  | val v_tup =>
    simp only [bindVal_val]
    iintro ⟨%symHVs, %hspec, Hwp⟩
    rcases hspec with ⟨rfl, hlen⟩
    have hvars : ∀ x ∈ pairs.map (fun (_, σ, _) => symVar σ), ∀ j, 1 ≤ j → x ≠ tmpVar j := by
      intro x hx j hj
      rcases List.mem_map.mp hx with ⟨⟨_, σ, _⟩, _, rfl⟩
      exact symVar_ne_tmpVar σ j
    have hk_alias : ∀ j, 1 ≤ j →
        (pairs.foldr (fun (u, σ, _) acc =>
          HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).hasVar (tmpVar j) =
            Bool.false :=
      fun j hj => hasVar_tmpVar_foldr_endAbs_alias pairs k_shr j (hk j hj)
    rw [wp_substMany_letTuple_val (by simp [hlen]) hvars hk_alias Φ]
    have hnodup_sym : (pairs.map fun (_, σ, _) => symVar σ).Nodup := by
      have hcomp : (pairs.map fun (_, σ, _) => symVar σ) = (pairs.map fun p => p.2.1).map symVar := by
        simp [List.map_map, Function.comp_def]
      rw [hcomp]
      exact nodup_map_of_inj (fun _ _ h => symVar_inj.mp h) hnodup
    have hfor : List.Forall₂ (fun p hv =>
        (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip symHVs)).lookup? (symVar p.2.1) =
          some hv) pairs symHVs :=
      forall₂_of_map_left
        (forall₂_lookup?_setList_of_nodup ρ hnodup_sym (by simp [hlen]))
        (fun _ _ hp => hp)
    rw [wp_substMany_endAbs_foldr_alias pairs symHVs k_shr _ hfor Φ]
    iexact Hwp

theorem wp_substMany_applyReorgEndAbs_elim {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty)) (k_shr : HLLC.Expr)
    {f_back : HLLC.Val} (hlook : ρ.lookup? (backVar A.absId) = some f_back)
    (hnodup : (pairs.map fun p => p.2.1).Nodup)
    (hk : ∀ j, 1 ≤ j → k_shr.hasVar (tmpVar j) = Bool.false)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyReorgEndAbs A pairs k_shr).substMany ρ) Φ ⊢
      iprop(∃ Ψ_end : Post GF,
        HLLC.Iris.wpWith MSpecs E prog (.app (.val f_back) (.val (mkTupleVal []))) Ψ_end ∗
        (∀ symHVs : List HLLC.Val,
          ⌜symHVs.length = pairs.length⌝ -∗
          Ψ_end (.val (mkTupleVal symHVs)) -∗
          HLLC.Iris.wpWith MSpecs E prog
            (k_shr.substMany
              (setList
                (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip symHVs))
                ((pairs.map fun (u, _, _) => anonVar u).zip symHVs))) Φ)) := by
  dsimp only [applyReorgEndAbs, mkTupleVal]
  rw [wp_substMany_letTuple_bind]
  simp only [substMany_app, substMany_var_of_lookup?_some hlook, substMany_val]
  iintro Hwp
  iexists (bindVal Φ fun v_tup =>
    HLLC.Iris.wpWith MSpecs E prog
      ((letTuple (pairs.map fun (_, σ, _) => symVar σ) (.val v_tup)
        (pairs.foldr (fun (u, σ, _) acc =>
          HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr) 1).substMany ρ) Φ)
  iframe Hwp
  iintro %symHVs %hlen
  dsimp only [bindVal]
  have hvars : ∀ x ∈ pairs.map (fun (_, σ, _) => symVar σ), ∀ j, 1 ≤ j → x ≠ tmpVar j := by
    intro x hx j _
    rcases List.mem_map.mp hx with ⟨⟨_, σ, _⟩, _, rfl⟩
    exact symVar_ne_tmpVar σ j
  have hk_alias : ∀ j, 1 ≤ j →
      (pairs.foldr (fun (u, σ, _) acc =>
        HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).hasVar (tmpVar j) =
          Bool.false :=
    fun j hj => hasVar_tmpVar_foldr_endAbs_alias pairs k_shr j (hk j hj)
  rw [wp_substMany_letTuple_val (by simp [hlen]) hvars hk_alias Φ]
  have hnodup_sym : (pairs.map fun (_, σ, _) => symVar σ).Nodup := by
    have hcomp : (pairs.map fun (_, σ, _) => symVar σ) = (pairs.map fun p => p.2.1).map symVar := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    exact nodup_map_of_inj (fun _ _ h => symVar_inj.mp h) hnodup
  have hfor : List.Forall₂ (fun p hv =>
      (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip symHVs)).lookup? (symVar p.2.1) =
        some hv) pairs symHVs :=
    forall₂_of_map_left
      (forall₂_lookup?_setList_of_nodup ρ hnodup_sym (by simp [hlen]))
      (fun _ _ hp => hp)
  rw [wp_substMany_endAbs_foldr_alias pairs symHVs k_shr _ hfor Φ]
  iintro HΨ
  iexact HΨ

theorem wp_substMany_applyReorgEndAbs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty)) (k_shr : HLLC.Expr)
    {f_back : HLLC.Val} {symHVs : List HLLC.Val}
    (hlook : ρ.lookup? (backVar A.absId) = some f_back)
    (hnodup : (pairs.map fun p => p.2.1).Nodup) (hlen : symHVs.length = pairs.length)
    (hk : ∀ j, 1 ≤ j → k_shr.hasVar (tmpVar j) = Bool.false)
    (happ : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.app (.val f_back) (.val (.lit .unit))) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal symHVs))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyReorgEndAbs A pairs k_shr).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k_shr.substMany
          (setList
            (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip symHVs))
            ((pairs.map fun (u, _, _) => anonVar u).zip symHVs))) Φ := by
  dsimp only [applyReorgEndAbs]
  rw [wp_substMany_letTuple_bind]
  simp only [substMany_app, substMany_var_of_lookup?_some hlook, substMany_val, happ, bindVal_val,
    fupd_wpWith]
  have hvars : ∀ x ∈ pairs.map (fun (_, σ, _) => symVar σ), ∀ j, 1 ≤ j → x ≠ tmpVar j := by
    intro x hx j hj
    rcases List.mem_map.mp hx with ⟨⟨_, σ, _⟩, _, rfl⟩
    exact symVar_ne_tmpVar σ j
  have hk_alias : ∀ j, 1 ≤ j →
      (pairs.foldr (fun (u, σ, _) acc =>
        HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).hasVar (tmpVar j) =
          Bool.false :=
    fun j hj => hasVar_tmpVar_foldr_endAbs_alias pairs k_shr j (hk j hj)
  rw [wp_substMany_letTuple_val (by simp [hlen]) hvars hk_alias Φ]
  have hnodup_sym : (pairs.map fun (_, σ, _) => symVar σ).Nodup := by
    have hcomp : (pairs.map fun (_, σ, _) => symVar σ) = (pairs.map fun p => p.2.1).map symVar := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    exact nodup_map_of_inj (fun _ _ h => symVar_inj.mp h) hnodup
  have hfor : List.Forall₂ (fun p hv =>
      (setList ρ ((pairs.map fun (_, σ, _) => symVar σ).zip symHVs)).lookup? (symVar p.2.1) =
        some hv) pairs symHVs :=
    forall₂_of_map_left
      (forall₂_lookup?_setList_of_nodup ρ hnodup_sym (by simp [hlen]))
      (fun _ _ hp => hp)
  exact wp_substMany_endAbs_foldr_alias pairs symHVs k_shr _ hfor Φ

/-! ## 3. `ToAbsHLLC`, `MergeAbsHLLC`, & `synthesizeAbsPermCont` `wp` Rules -/

def reconstructVal? : Val → HLLC.Val → List ((Loan × HLLC.Ty) × HLLC.Val) → Option HLLC.Val
  | .loanMut ℓ τ, _, table => some (lookupLoanVal table (ℓ, eraseTySharp τ))
  | .pair v₀ v₁, hv_u, table =>
    if (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty then some hv_u
    else match hv_u with
      | .pair hv₀ hv₁ => pairHLLCOpt (reconstructVal? v₀ hv₀ table) (reconstructVal? v₁ hv₁ table)
      | _ => none
  | .left v _, hv_u, table =>
    if v.activeLoansMut.isEmpty then some hv_u
    else match hv_u with
      | .inl hv' => (reconstructVal? v hv' table).map .inl
      | _ => none
  | .right v _, hv_u, table =>
    if v.activeLoansMut.isEmpty then some hv_u
    else match hv_u with
      | .inr hv' => (reconstructVal? v hv' table).map .inr
      | _ => none
  | .borrowMut _ v, hv_u, table => reconstructVal? v hv_u table
  | .loanShr _ v, hv_u, table => reconstructVal? v hv_u table
  | _, hv_u, _ => some hv_u

private theorem wp_substMany_lookupLoanVarExpr {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    {table_vars : List ((Loan × HLLC.Ty) × Var)} {table_v : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (ht : List.Forall₂ (fun a b => a.1 = b.1 ∧ ρ.lookup? a.2 = some b.2) table_vars table_v)
    (p : Loan × HLLC.Ty) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((lookupLoanVarExpr table_vars p).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (lookupLoanVal table_v p))) := by
  refine wp_substMany_lookupLoanExpr (table_e := table_vars.map fun (q, x) => (q, .var x)) ?_ p Φ
  induction ht with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ⟨h.1, fun Ψ => ?_⟩ ih
    simp only [substMany_var_of_lookup?_some h.2, wpWith_val]

theorem wp_substMany_reconstructBorrowedVal {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (v : Val) {e_u : HLLC.Expr} {hv_u hv_out : HLLC.Val}
    {table_vars : List ((Loan × HLLC.Ty) × Var)} {table_v : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (ht : List.Forall₂ (fun a b => a.1 = b.1 ∧ ρ.lookup? a.2 = some b.2) table_vars table_v)
    (he_u : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_u)))
    (hrec : reconstructVal? v hv_u table_v = some hv_out) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((reconstructBorrowedVal v e_u table_vars).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv_out)) := by
  induction v generalizing e_u hv_u hv_out Φ with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hrec; exact he_u Φ
  | loanMut ℓ τ =>
    simp only [reconstructVal?, Option.some.injEq] at hrec; subst hrec
    exact wp_substMany_lookupLoanVarExpr ht (ℓ, eraseTySharp τ) Φ
  | borrowMut _ v ih | loanShr _ v ih => exact ih he_u hrec Φ
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [reconstructBorrowedVal, reconstructVal?] at hrec ⊢
    cases heq : (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      cases hv_u with
      | pair hv₀ hv₁ =>
        dsimp only at hrec
        cases hr₀ : reconstructVal? v₀ hv₀ table_v <;> cases hr₁ : reconstructVal? v₁ hv₁ table_v <;>
          simp [pairHLLCOpt, hr₀, hr₁] at hrec
        rename_i a b; subst hrec
        simp only [substMany_pair, wpWith_pair]
        have hfst : ∀ Ψ : Post GF,
            HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.fst e_u).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₀)) := by
          intro Ψ; simp only [substMany_fst, wpWith_fst, he_u, bindVal_val, fupd_idem_eq]
        have hsnd : ∀ Ψ : Post GF,
            HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.snd e_u).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₁)) := by
          intro Ψ; simp only [substMany_snd, wpWith_snd, he_u, bindVal_val, fupd_idem_eq]
        rw [ih₀ hfst hr₀, bindVal_val, ih₁ hsnd hr₁, bindVal_val, fupd_idem_eq, fupd_idem_eq]
      | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp at hrec
    · simp only [heq, ↓reduceIte] at hrec ⊢; cases hrec; exact he_u Φ
  | left v τ ih =>
    simp only [reconstructBorrowedVal, reconstructVal?] at hrec ⊢
    cases heq : v.activeLoansMut.isEmpty
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      cases hv_u with
      | inl hv' =>
        simp only [Option.map_eq_some_iff] at hrec
        rcases hrec with ⟨a, hr, rfl⟩
        simp only [substMany_inl, wpWith_inl]
        rw [ih (fun Ψ => wp_substMany_unwrapInl he_u Ψ) hr, bindVal_val, fupd_idem_eq]
      | lit _ | rawPtr _ _ | pair _ _ | inr _ | lam _ _ => simp at hrec
    · simp only [heq, ↓reduceIte] at hrec ⊢; cases hrec; exact he_u Φ
  | right v τ ih =>
    simp only [reconstructBorrowedVal, reconstructVal?] at hrec ⊢
    cases heq : v.activeLoansMut.isEmpty
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      cases hv_u with
      | inr hv' =>
        simp only [Option.map_eq_some_iff] at hrec
        rcases hrec with ⟨a, hr, rfl⟩
        simp only [substMany_inr, wpWith_inr]
        rw [ih (fun Ψ => wp_substMany_unwrapInr he_u Ψ) hr, bindVal_val, fupd_idem_eq]
      | lit _ | rawPtr _ _ | pair _ _ | inl _ | lam _ _ => simp at hrec
    · simp only [heq, ↓reduceIte] at hrec ⊢; cases hrec; exact he_u Φ

theorem hasVar_tmpVar_reconstructBorrowedVal_false (v : Val) (e_u : HLLC.Expr)
    (table : List ((Loan × HLLC.Ty) × Var)) {j : Nat} (hj : 1 ≤ j)
    (he_u : e_u.hasVar (tmpVar j) = Bool.false)
    (ht : ∀ entry ∈ table, entry.2 ≠ tmpVar j) :
    (reconstructBorrowedVal v e_u table).hasVar (tmpVar j) = Bool.false := by
  have hne0 : tmpVar 0 ≠ tmpVar j := mt tmpVar_inj.mp (by omega)
  have hbeq0 : (tmpVar 0 == tmpVar j) = Bool.false := beq_false_of_ne hne0
  induction v generalizing e_u with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact he_u
  | loanMut ℓ τ =>
    refine hasVar_lookupLoanExpr_false (table.map fun (q, x) => (q, .var x)) _ (tmpVar j)
      (fun entry hm => ?_)
    rcases List.mem_map.mp hm with ⟨⟨q, x⟩, hx, rfl⟩
    exact beq_false_of_ne (ht (q, x) hx)
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih e_u he_u
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [reconstructBorrowedVal]
    cases hem : (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, HLLC.Expr.hasVar,
        ih₀ (.fst e_u) he_u, ih₁ (.snd e_u) he_u, Bool.or_self]
    · simp only [↓reduceIte, he_u]
  | left v' _ ih =>
    dsimp only [reconstructBorrowedVal]
    cases hem : v'.activeLoansMut.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
        (by simp [HLLC.Expr.hasVar, he_u, hbeq0])
    · simp only [↓reduceIte, he_u]
  | right v' _ ih =>
    dsimp only [reconstructBorrowedVal]
    cases hem : v'.activeLoansMut.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))
        (by simp [HLLC.Expr.hasVar, he_u, hbeq0])
    · simp only [↓reduceIte, he_u]

def extractBorrowsMutVals? : Val → HLLC.Val → List ((Loan × HLLC.Ty) × HLLC.Val) → Option (List HLLC.Val)
  | .borrowMut _ w, hv_u, table => (reconstructVal? w hv_u table).map fun hv => [hv]
  | .pair v₀ v₁, .pair hv₀ hv₁, table =>
    (extractBorrowsMutVals? v₀ hv₀ table).bind fun xs =>
      (extractBorrowsMutVals? v₁ hv₁ table).map fun ys => xs ++ ys
  | .left v _, .inl hv', table => extractBorrowsMutVals? v hv' table
  | .right v _, .inr hv', table => extractBorrowsMutVals? v hv' table
  | .loanShr _ v, hv_u, table => extractBorrowsMutVals? v hv_u table
  | .pair _ _, _, _ | .left _ _, _, _ | .right _ _, _, _ => none
  | _, _, _ => some []

theorem wp_substMany_extractBorrowsMutExprs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (v : Val) {e_u : HLLC.Expr} {hv_u : HLLC.Val} {hvs : List HLLC.Val}
    {table_vars : List ((Loan × HLLC.Ty) × Var)} {table_v : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (ht : List.Forall₂ (fun a b => a.1 = b.1 ∧ ρ.lookup? a.2 = some b.2) table_vars table_v)
    (he_u : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_u)))
    (hext : extractBorrowsMutVals? v hv_u table_v = some hvs) :
    List.Forall₂ (fun e hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)))
      (extractBorrowsMutExprs v e_u table_vars) hvs := by
  induction v generalizing e_u hv_u hvs with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hext; exact .nil
  | borrowMut _ w =>
    simp only [extractBorrowsMutVals?, Option.map_eq_some_iff] at hext
    rcases hext with ⟨hv_out, hr, rfl⟩
    exact .cons (wp_substMany_reconstructBorrowedVal w ht he_u hr) .nil
  | loanShr _ v ih => exact ih he_u hext
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv_u with
    | pair hv₀ hv₁ =>
      simp only [extractBorrowsMutVals?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hext
      rcases hext with ⟨xs, hxs, ys, hys, rfl⟩
      have hfst : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.fst e_u).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₀)) := by
        intro Ψ; simp only [substMany_fst, wpWith_fst, he_u, bindVal_val, fupd_idem_eq]
      have hsnd : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.snd e_u).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv₁)) := by
        intro Ψ; simp only [substMany_snd, wpWith_snd, he_u, bindVal_val, fupd_idem_eq]
      exact List.Forall₂.append (ih₀ hfst hxs) (ih₁ hsnd hys)
    | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [extractBorrowsMutVals?] at hext
  | left v' _ ih =>
    cases hv_u with
    | inl hv' => exact ih (fun Ψ => wp_substMany_unwrapInl he_u Ψ) hext
    | lit _ | rawPtr _ _ | pair _ _ | inr _ | lam _ _ => simp [extractBorrowsMutVals?] at hext
  | right v' _ ih =>
    cases hv_u with
    | inr hv' => exact ih (fun Ψ => wp_substMany_unwrapInr he_u Ψ) hext
    | lit _ | rawPtr _ _ | pair _ _ | inl _ | lam _ _ => simp [extractBorrowsMutVals?] at hext

theorem hasVar_tmpVar_extractBorrowsMutExprs_false (v : Val) (e_u : HLLC.Expr)
    (table : List ((Loan × HLLC.Ty) × Var)) {j : Nat} (hj : 1 ≤ j)
    (he_u : e_u.hasVar (tmpVar j) = Bool.false)
    (ht : ∀ entry ∈ table, entry.2 ≠ tmpVar j) :
    ∀ e ∈ extractBorrowsMutExprs v e_u table, e.hasVar (tmpVar j) = Bool.false := by
  have hne0 : tmpVar 0 ≠ tmpVar j := mt tmpVar_inj.mp (by omega)
  have hbeq0 : (tmpVar 0 == tmpVar j) = Bool.false := beq_false_of_ne hne0
  induction v generalizing e_u with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro e he; cases he
  | borrowMut _ w =>
    intro e he
    simp only [extractBorrowsMutExprs, List.mem_singleton] at he; subst he
    exact hasVar_tmpVar_reconstructBorrowedVal_false w e_u table hj he_u ht
  | loanShr _ _ ih => exact ih e_u he_u
  | pair v₀ v₁ ih₀ ih₁ =>
    intro e he
    simp only [extractBorrowsMutExprs, List.mem_append] at he
    rcases he with h₀ | h₁
    · exact ih₀ (.fst e_u) he_u e h₀
    · exact ih₁ (.snd e_u) he_u e h₁
  | left v' _ ih =>
    exact ih (.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
      (by simp [HLLC.Expr.hasVar, he_u, hbeq0])
  | right v' _ ih =>
    exact ih (.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))
      (by simp [HLLC.Expr.hasVar, he_u, hbeq0])

theorem wp_app_toAbsUnitClosure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} (idx : Nat) (va : HLLC.Val) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (.app (.val (.lam (tmpVar idx) (.val (.lit .unit)))) (.val va)) Φ =
      iprop(|={E}=> Φ (.val (.lit .unit))) := by
  simp only [wpWith_app_val, HLLC.Expr.subst, wpWith_val]

private theorem forall₂_zip_lookup (ρ : HLLCEnv) (qs : List (Loan × HLLC.Ty))
    (xs : List Var) (vs : List HLLC.Val)
    (hlen_x : qs.length = xs.length) (hlen_v : qs.length = vs.length)
    (hfor : List.Forall₂ (fun x hv => ρ.lookup? x = some hv) xs vs) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ ρ.lookup? a.2 = some b.2) (qs.zip xs) (qs.zip vs) := by
  induction qs generalizing xs vs with
  | nil => cases xs <;> cases vs <;> simp_all
  | cons q qts ih =>
    cases xs with
    | nil => cases hlen_x
    | cons x xs =>
      cases vs with
      | nil => cases hlen_v
      | cons v vs =>
        cases hfor with
        | cons hx hr => exact .cons ⟨rfl, hx⟩ (ih xs vs (Nat.succ.inj hlen_x) (Nat.succ.inj hlen_v) hr)

theorem wp_app_toAbsMutBorrowClosure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (e_u : HLLC.Expr) (v : Val) (As : List RegionAbs) (idx : Nat)
    {hv_u hv_out : HLLC.Val} {loanHVs : List HLLC.Val}
    (he_u : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_u)))
    (he_no : ∀ j, idx ≤ j → e_u.hasVar (tmpVar j) = Bool.false)
    (hlen : loanHVs.length = ((As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length)
    (hrec : reconstructVal? v hv_u
      (((As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).zip loanHVs) = some hv_out)
    (Φ : Post GF) :
    let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
    let q := loansTyped.length
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    let body := letTuple loanVars (.var (tmpVar idx))
      (reconstructBorrowedVal v e_u (loansTyped.zip loanVars)) (idx + 1 + q)
    HLLC.Iris.wpWith MSpecs E prog
      (.app (.val (.lam (tmpVar idx) (body.substMany (ρ.erase (tmpVar idx)))))
        (.val (mkTupleVal loanHVs))) Φ =
      iprop(|={E}=> Φ (.val hv_out)) := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
  let q := loansTyped.length
  let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
  let ρ₀ := ρ.set (tmpVar idx) (mkTupleVal loanHVs)
  have hvars : ∀ x ∈ loanVars, ∀ j, idx + 1 + q ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno_out : ∀ j, idx + 1 + q ≤ j →
      (reconstructBorrowedVal v e_u (loansTyped.zip loanVars)).hasVar (tmpVar j) = Bool.false := by
    intro j hj
    refine hasVar_tmpVar_reconstructBorrowedVal_false v e_u (loansTyped.zip loanVars) (by omega)
      (he_no j (by omega)) (fun entry hm => hvars entry.2 (List.of_mem_zip hm).2 j hj)
  have hlen_l : loanVars.length = loanHVs.length := by
    dsimp only [loanVars, q]; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar idx) = some (mkTupleVal loanHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_l hvars hno_out Φ]
  let ρ₁ := setList ρ₀ (loanVars.zip loanHVs)
  have he_u1 : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ₁) Ψ = iprop(|={E}=> Ψ (.val hv_u)) := by
    intro Ψ
    have hs1 : e_u.substMany ρ₁ = e_u.substMany ρ₀ := by
      refine substMany_setList_of_hasVar_false ρ₀ (loanVars.zip loanHVs) (fun p hp => ?_)
      rcases List.mem_map.mp (List.of_mem_zip hp).1 with ⟨i, _, hi⟩
      rw [← hi]; exact he_no (idx + 1 + i) (by omega)
    have hs0 : e_u.substMany ρ₀ = e_u.substMany ρ :=
      substMany_set_of_hasVar_false (he_no idx (Nat.le_refl _)) ρ (mkTupleVal loanHVs)
    rw [hs1, hs0]; exact he_u Ψ
  have hfor_l : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) loanVars loanHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range (idx + 1) q) hlen_l
  have hlen_lt : loansTyped.length = loanVars.length := by
    dsimp only [loanVars, q]; rw [List.length_map, List.length_range]
  have htab := forall₂_zip_lookup ρ₁ loansTyped loanVars loanHVs hlen_lt hlen.symm hfor_l
  exact wp_substMany_reconstructBorrowedVal v htab he_u1 hrec Φ

theorem wp_app_toAbsSharedLoanClosure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (e_u : HLLC.Expr) (v : Val) (idx : Nat)
    {hv_u : HLLC.Val} {loanHVs outHVs : List HLLC.Val}
    (he_u : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_u)))
    (he_no : ∀ j, idx ≤ j → e_u.hasVar (tmpVar j) = Bool.false)
    (hlen : loanHVs.length = v.activeLoansMutTyped.length)
    (hext : extractBorrowsMutVals? v hv_u (v.activeLoansMutTyped.zip loanHVs) = some outHVs)
    (Φ : Post GF) :
    let loansTyped := v.activeLoansMutTyped
    let q := loansTyped.length
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    let body := letTuple loanVars (.var (tmpVar idx))
      (mkTupleExpr (extractBorrowsMutExprs v e_u (loansTyped.zip loanVars))) (idx + 1 + q)
    HLLC.Iris.wpWith MSpecs E prog
      (.app (.val (.lam (tmpVar idx) (body.substMany (ρ.erase (tmpVar idx)))))
        (.val (mkTupleVal loanHVs))) Φ =
      iprop(|={E}=> Φ (.val (mkTupleVal outHVs))) := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let loansTyped := v.activeLoansMutTyped
  let q := loansTyped.length
  let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
  let ρ₀ := ρ.set (tmpVar idx) (mkTupleVal loanHVs)
  have hvars : ∀ x ∈ loanVars, ∀ j, idx + 1 + q ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno_out : ∀ j, idx + 1 + q ≤ j →
      (mkTupleExpr (extractBorrowsMutExprs v e_u (loansTyped.zip loanVars))).hasVar (tmpVar j) =
        Bool.false := by
    intro j hj
    refine hasVar_mkTupleExpr_false _ (tmpVar j) (fun e he => ?_)
    exact hasVar_tmpVar_extractBorrowsMutExprs_false v e_u (loansTyped.zip loanVars) (by omega)
      (he_no j (by omega)) (fun entry hm => hvars entry.2 (List.of_mem_zip hm).2 j hj) e he
  have hlen_l : loanVars.length = loanHVs.length := by
    dsimp only [loanVars, q]; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar idx) = some (mkTupleVal loanHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_l hvars hno_out Φ]
  let ρ₁ := setList ρ₀ (loanVars.zip loanHVs)
  have he_u1 : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ₁) Ψ = iprop(|={E}=> Ψ (.val hv_u)) := by
    intro Ψ
    have hs1 : e_u.substMany ρ₁ = e_u.substMany ρ₀ := by
      refine substMany_setList_of_hasVar_false ρ₀ (loanVars.zip loanHVs) (fun p hp => ?_)
      rcases List.mem_map.mp (List.of_mem_zip hp).1 with ⟨i, _, hi⟩
      rw [← hi]; exact he_no (idx + 1 + i) (by omega)
    have hs0 : e_u.substMany ρ₀ = e_u.substMany ρ :=
      substMany_set_of_hasVar_false (he_no idx (Nat.le_refl _)) ρ (mkTupleVal loanHVs)
    rw [hs1, hs0]; exact he_u Ψ
  have hfor_l : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) loanVars loanHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range (idx + 1) q) hlen_l
  have hlen_lt : loansTyped.length = loanVars.length := by
    dsimp only [loanVars, q]; rw [List.length_map, List.length_range]
  have htab := forall₂_zip_lookup ρ₁ loansTyped loanVars loanHVs hlen_lt hlen.symm hfor_l
  exact wp_substMany_mkTupleExpr_vals
    (wp_substMany_extractBorrowsMutExprs v htab he_u1 hext) Φ

theorem wp_substMany_unwrapInlVar {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv} {e : HLLC.Expr} (x : Var) {hv : HLLC.Val}
    (he : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.inl hv))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.matchSum e x (.var x) x .panic).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  have hnone : (ρ.erase x).lookup? x = none := by simp [HLLCEnv.lookup?_erase]
  simp only [substMany_matchSum, substMany_var_of_lookup?_none hnone, substMany_panic]
  rw [wpWith_matchSum, he, bindVal_val]
  simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte, wpWith_val, fupd_idem_eq]

theorem wp_substMany_unwrapInrVar {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv} {e : HLLC.Expr} (x : Var) {hv : HLLC.Val}
    (he : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.inr hv))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.matchSum e x .panic x (.var x)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  have hnone : (ρ.erase x).lookup? x = none := by simp [HLLCEnv.lookup?_erase]
  simp only [substMany_matchSum, substMany_var_of_lookup?_none hnone, substMany_panic]
  rw [wpWith_matchSum, he, bindVal_val]
  simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte, wpWith_val, fupd_idem_eq]

theorem wp_substMany_synthesizeToAbsMutBorrow {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (e_u : HLLC.Expr) (v : Val) (As : List RegionAbs) (absId : AbsId) (k : HLLC.Expr)
    (idx : Nat) (Φ : Post GF) :
    let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
    let q := loansTyped.length
    let param := tmpVar idx
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    let body := letTuple loanVars (.var param) (reconstructBorrowedVal v e_u (loansTyped.zip loanVars))
      (idx + 1 + q)
    HLLC.Iris.wpWith MSpecs E prog ((synthesizeToAbsMutBorrow e_u v As absId k idx).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany (ρ.set (backVar absId) (.lam param (body.substMany (ρ.erase param))))) Φ := by
  dsimp only [synthesizeToAbsMutBorrow]
  rw [wp_substMany_letIn_bind, substMany_lam, wpWith_lam, bindVal_val, fupd_wpWith]

theorem wp_substMany_synthesizeToAbsSharedLoan {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (e_u : HLLC.Expr) (v : Val) (absId : AbsId) (k : HLLC.Expr) (idx : Nat) (Φ : Post GF) :
    let loansTyped := v.activeLoansMutTyped
    let q := loansTyped.length
    let param := tmpVar idx
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    let body := letTuple loanVars (.var param)
      (mkTupleExpr (extractBorrowsMutExprs v e_u (loansTyped.zip loanVars))) (idx + 1 + q)
    HLLC.Iris.wpWith MSpecs E prog ((synthesizeToAbsSharedLoan e_u v absId k idx).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany (ρ.set (backVar absId) (.lam param (body.substMany (ρ.erase param))))) Φ := by
  dsimp only [synthesizeToAbsSharedLoan]
  rw [wp_substMany_letIn_bind, substMany_lam, wpWith_lam, bindVal_val, fupd_wpWith]

def ValToAbsShape : Val → HLLC.Val → Prop
  | .left v' _, .inl hv' => ValToAbsShape v' hv'
  | .right v' _, .inr hv' => ValToAbsShape v' hv'
  | .pair v_l v_r, .pair hv_l hv_r => ValToAbsShape v_l hv_l ∧ ValToAbsShape v_r hv_r
  | .left _ _, _ | .right _ _, _ | .pair _ _, _ => False
  | _, _ => True

inductive ToAbsClosureEnv :
    HLLC.Expr → Val → HLLC.Val → List RegionAbs → Nat → HLLCEnv → HLLCEnv → Prop where
  | empty {e_u v hv_u idx ρ} :
      ToAbsClosureEnv e_u v hv_u [] idx ρ ρ
  | plain {e_u v hv_u absId regions idx ρ} :
      ToAbsClosureEnv e_u v hv_u [{ absId := absId, regions := regions, vals := [v] }] idx ρ
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | sumLeft {e_u v' τ₁ hv' As idx ρ ρ_out} :
      ToAbsClosureEnv (.var (tmpVar idx)) v' hv' As (idx + 2) (ρ.set (tmpVar idx) hv') ρ_out →
      ToAbsClosureEnv e_u (.left v' τ₁) (.inl hv') As idx ρ ρ_out
  | sumRight {e_u v' τ₀ hv' As idx ρ ρ_out} :
      ToAbsClosureEnv (.var (tmpVar idx)) v' hv' As (idx + 2) (ρ.set (tmpVar idx) hv') ρ_out →
      ToAbsClosureEnv e_u (.right v' τ₀) (.inr hv') As idx ρ ρ_out
  | pair {e_u v_l v_r hv_l hv_r As_l As_r idx ρ ρ₁ ρ_out} :
      ToAbsClosureEnv (.var (tmpVar idx)) v_l hv_l As_l (idx + 2)
        ((ρ.set (tmpVar idx) hv_l).set (tmpVar (idx + 1)) hv_r) ρ₁ →
      ToAbsClosureEnv (.var (tmpVar (idx + 1))) v_r hv_r As_r (idx + 2) ρ₁ ρ_out →
      ToAbsClosureEnv e_u (.pair v_l v_r) (.pair hv_l hv_r) (As_l ++ As_r) idx ρ ρ_out
  | sharedBorrow {e_u hv_u absId regions ℓ τ idx ρ} :
      ToAbsClosureEnv e_u (.borrowShr ℓ τ) hv_u
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] idx ρ
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | sharedLoan {e_u : HLLC.Expr} {hv_u : HLLC.Val} {absId : AbsId} {regions : List RegionVar}
      {ℓ : Loan} {v : Val} {idx : Nat} {ρ : HLLCEnv} :
      ToAbsClosureEnv e_u (.loanShr ℓ v) hv_u
        [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] idx ρ
        (ρ.set (backVar absId)
          (let loansTyped := v.activeLoansMutTyped
           let q := loansTyped.length
           let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
           let body := letTuple loanVars (.var (tmpVar idx))
             (mkTupleExpr (extractBorrowsMutExprs v e_u (loansTyped.zip loanVars))) (idx + 1 + q)
           .lam (tmpVar idx) (body.substMany (ρ.erase (tmpVar idx)))))
  | mutLoan {e_u hv_u absId regions ℓ τ idx ρ} :
      ToAbsClosureEnv e_u (.loanMut ℓ τ) hv_u
        [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }] idx ρ
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | mutBorrow {e_u : HLLC.Expr} {hv_u : HLLC.Val} {absId : AbsId} {regions : List RegionVar}
      {ℓ : Loan} {τ : Ty} {v : Val} {As : List RegionAbs} {idx : Nat} {ρ : HLLCEnv} :
      ToAbsClosureEnv e_u (.borrowMut ℓ v) hv_u
        [{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }]
        idx ρ (ρ.set (backVar absId)
          (let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
           let q := loansTyped.length
           let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
           let body := letTuple loanVars (.var (tmpVar idx))
             (reconstructBorrowedVal v e_u (loansTyped.zip loanVars)) (idx + 1 + q)
           .lam (tmpVar idx) (body.substMany (ρ.erase (tmpVar idx)))))

theorem ToAbsClosureEnv.lookup?_of_ne {e_u : HLLC.Expr} {v : Val} {hv_u : HLLC.Val}
    {As : List RegionAbs} {idx : Nat} {ρ ρ_out : HLLCEnv}
    (h : ToAbsClosureEnv e_u v hv_u As idx ρ ρ_out)
    {y : Var} (hnb : ∀ a, y ≠ backVar a) (hnt : ∀ j, idx ≤ j → y ≠ tmpVar j) :
    ρ_out.lookup? y = ρ.lookup? y := by
  induction h with
  | empty => rfl
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow =>
    simp [HLLCEnv.lookup?_set, hnb]
  | sumLeft _ ih =>
    refine (ih (fun j hj => hnt j (by omega))).trans ?_
    simp only [HLLCEnv.lookup?_set, hnt _ (Nat.le_refl _), ↓reduceIte]
  | sumRight _ ih =>
    refine (ih (fun j hj => hnt j (by omega))).trans ?_
    simp only [HLLCEnv.lookup?_set, hnt _ (Nat.le_refl _), ↓reduceIte]
  | pair _ _ ihl ihr =>
    refine (ihr (fun j hj => hnt j (by omega))).trans ?_
    refine (ihl (fun j hj => hnt j (by omega))).trans ?_
    simp only [HLLCEnv.lookup?_set, hnt _ (Nat.le_refl _), hnt _ (Nat.le_succ _), ↓reduceIte]

theorem wp_substMany_toAbsHLLC {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog}
    {e_u : HLLC.Expr} {v : Val} {hv_u : HLLC.Val} {As : List RegionAbs} {k k_out : HLLC.Expr}
    {idx : Nat} {ρ : HLLCEnv}
    (htr : ToAbsHLLC e_u v As k idx k_out)
    (he_u : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e_u.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_u)))
    (he_no : ∀ j, idx ≤ j → e_u.hasVar (tmpVar j) = Bool.false)
    (hshape : ValToAbsShape v hv_u) :
    ∃ ρ_out : HLLCEnv,
      ToAbsClosureEnv e_u v hv_u As idx ρ ρ_out ∧
      ∀ Φ : Post GF,
        HLLC.Iris.wpWith MSpecs E prog (k_out.substMany ρ) Φ =
          HLLC.Iris.wpWith MSpecs E prog (k.substMany ρ_out) Φ := by
  induction htr generalizing hv_u ρ with
  | empty _ => exact ⟨ρ, .empty, fun _ => rfl⟩
  | plain absId regions _ =>
    refine ⟨_, .plain, fun Φ => ?_⟩
    rw [wp_substMany_letIn_bind, substMany_val, wpWith_val, bindVal_val, fupd_wpWith]
  | sharedBorrow absId regions ℓ τ =>
    refine ⟨_, .sharedBorrow, fun Φ => ?_⟩
    rw [wp_substMany_letIn_bind, substMany_val, wpWith_val, bindVal_val, fupd_wpWith]
  | mutLoan absId regions ℓ τ =>
    refine ⟨_, .mutLoan, fun Φ => ?_⟩
    rw [wp_substMany_letIn_bind, substMany_val, wpWith_val, bindVal_val, fupd_wpWith]
  | @sharedLoan e_u' absId regions ℓ v k' idx' =>
    refine ⟨_, .sharedLoan, fun Φ => ?_⟩
    exact wp_substMany_synthesizeToAbsSharedLoan e_u' v absId k' idx' Φ
  | @mutBorrow e_u' ℓ v As' absId regions τ k' idx' _ _ _ _ _ =>
    refine ⟨_, .mutBorrow, fun Φ => ?_⟩
    exact wp_substMany_synthesizeToAbsMutBorrow e_u' v As' absId k' idx' Φ
  | @sumLeft e_u' v' τ₁ As' k' k_out' idx' hinner ih =>
    cases hv_u with
    | inl hv' =>
      have he1 : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.var (tmpVar idx')).substMany (ρ.set (tmpVar idx') hv')) Ψ =
            iprop(|={E}=> Ψ (.val hv')) := by
        intro Ψ
        have hloc : (ρ.set (tmpVar idx') hv').lookup? (tmpVar idx') = some hv' := by simp
        simp only [substMany_var_of_lookup?_some hloc, wpWith_val]
      have hno1 : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false :=
        fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
      obtain ⟨ρ_out, hcl, hwp⟩ := ih he1 hno1 hshape
      refine ⟨ρ_out, .sumLeft hcl, fun Φ => ?_⟩
      rw [wp_substMany_letIn_bind, wp_substMany_unwrapInlVar (tmpVar (idx' + 1)) he_u,
        bindVal_val, fupd_wpWith, hwp Φ]
    | lit _ | rawPtr _ _ | pair _ _ | inr _ | lam _ _ => cases hshape
  | @sumRight e_u' v' τ₀ As' k' k_out' idx' hinner ih =>
    cases hv_u with
    | inr hv' =>
      have he1 : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.var (tmpVar idx')).substMany (ρ.set (tmpVar idx') hv')) Ψ =
            iprop(|={E}=> Ψ (.val hv')) := by
        intro Ψ
        have hloc : (ρ.set (tmpVar idx') hv').lookup? (tmpVar idx') = some hv' := by simp
        simp only [substMany_var_of_lookup?_some hloc, wpWith_val]
      have hno1 : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false :=
        fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
      obtain ⟨ρ_out, hcl, hwp⟩ := ih he1 hno1 hshape
      refine ⟨ρ_out, .sumRight hcl, fun Φ => ?_⟩
      rw [wp_substMany_letIn_bind, wp_substMany_unwrapInrVar (tmpVar (idx' + 1)) he_u,
        bindVal_val, fupd_wpWith, hwp Φ]
    | lit _ | rawPtr _ _ | pair _ _ | inl _ | lam _ _ => cases hshape
  | @pair e_u' v_l v_r As_l As_r k' k_r k_out' idx' hl hr _ ihl ihr =>
    cases hv_u with
    | pair hv_l hv_r =>
      rcases hshape with ⟨hsl, hsr⟩
      let ρ₂ := (ρ.set (tmpVar idx') hv_l).set (tmpVar (idx' + 1)) hv_r
      have hel : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.var (tmpVar idx')).substMany ρ₂) Ψ =
            iprop(|={E}=> Ψ (.val hv_l)) := by
        intro Ψ
        have hl_eq : ρ₂.lookup? (tmpVar idx') = some hv_l := by
          simp only [ρ₂, HLLCEnv.lookup?_set,
            mt tmpVar_inj.mp (Nat.ne_of_lt (Nat.lt_succ_self idx')), ↓reduceIte]
        simp only [substMany_var_of_lookup?_some hl_eq, wpWith_val]
      have hnol : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false :=
        fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
      obtain ⟨ρ_mid, hcl_l, hwp_l⟩ := ihl hel hnol hsl
      have her : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.var (tmpVar (idx' + 1))).substMany ρ_mid) Ψ =
            iprop(|={E}=> Ψ (.val hv_r)) := by
        intro Ψ
        have hm_eq : ρ_mid.lookup? (tmpVar (idx' + 1)) = some hv_r := by
          refine (ToAbsClosureEnv.lookup?_of_ne hcl_l (fun a => (backVar_ne_tmpVar a _).symm)
            (fun j hj => mt tmpVar_inj.mp (by omega))).trans ?_
          simp [ρ₂]
        simp only [substMany_var_of_lookup?_some hm_eq, wpWith_val]
      have hnor : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar (idx' + 1))).hasVar (tmpVar j) = Bool.false :=
        fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
      obtain ⟨ρ_out, hcl_r, hwp_r⟩ := ihr her hnor hsr
      refine ⟨ρ_out, .pair hcl_l hcl_r, fun Φ => ?_⟩
      rw [wp_substMany_letIn_bind]
      simp only [substMany_fst, wpWith_fst, he_u, bindVal_val, fupd_wpWith]
      rw [wp_substMany_letIn_bind]
      simp only [substMany_snd, substMany_set_of_hasVar_false (he_no idx' (Nat.le_refl _)),
        wpWith_snd, he_u, bindVal_val, fupd_wpWith]
      exact (hwp_l Φ).trans (hwp_r Φ)
    | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => cases hshape

private theorem forall₂_lookup?_setList_preserve (ρ : HLLCEnv) {xs₁ xs₂ : List Var}
    {vs₁ vs₂ : List HLLC.Val}
    (hdisj : ∀ x ∈ xs₁, ∀ y ∈ xs₂, x ≠ y)
    (hfor : List.Forall₂ (fun x hv => ρ.lookup? x = some hv) xs₁ vs₁) :
    List.Forall₂ (fun x hv => (setList ρ (xs₂.zip vs₂)).lookup? x = some hv) xs₁ vs₁ := by
  induction xs₁ generalizing vs₁ with
  | nil => cases hfor; exact .nil
  | cons x xs ih =>
    cases hfor with
    | cons hx hrest =>
      refine .cons ?_ (ih (fun a ha y hy => hdisj a (.tail _ ha) y hy) hrest)
      refine (lookup?_setList_of_not_mem _ _ ?_).trans hx
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨y, _⟩, hzip, rfl⟩
      exact hdisj y (.head _) y (List.of_mem_zip hzip).1 rfl

theorem wp_substMany_synthesizeMergeAbsCont {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) (Φ : Post GF) :
    let m := A.numLoansMut
    let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut
    let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    let body :=
      letTuple inVars (.var (tmpVar 0))
        (letTuple outVars₁ call₁
          (letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
            (tmpScratch + inVars.length + outVars₁.length))
          (tmpScratch + inVars.length))
        tmpScratch
    HLLC.Iris.wpWith MSpecs E prog ((synthesizeMergeAbsCont A₀ A₁ A k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany (ρ.set (backVar A.absId) (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0))))))
        Φ := by
  dsimp only [synthesizeMergeAbsCont]
  rw [wp_substMany_letIn_bind, substMany_lam, wpWith_lam, bindVal_val, fupd_wpWith]

theorem wp_substMany_mergeAbsHLLC {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    {A₀ A₁ A : RegionAbs} {k k_out : HLLC.Expr}
    (hm : MergeAbsHLLC A₀ A₁ A k k_out) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (k_out.substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((synthesizeMergeAbsCont A₀ A₁ A k).substMany ρ) Φ := by
  cases hm; rfl

private theorem hasVar_tmpVar_ge_mergeAbs_inner (A₀ A₁ A : RegionAbs) :
    let m := A.numLoansMut
    let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut
    let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    ∀ j, tmpScratch ≤ j →
      ((mkTupleExpr mergedOutExprs).hasVar (tmpVar j) = Bool.false) ∧
      ((letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
        (tmpScratch + inVars.length + outVars₁.length)).hasVar (tmpVar j) = Bool.false) ∧
      ((letTuple outVars₁ call₁
        (letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)).hasVar (tmpVar j) = Bool.false) := by
  dsimp only
  intro j hj
  have hlt_in : ∀ x ∈ (List.range A.numLoansMut).map (fun i => tmpVar (1 + i)), x ≠ tmpVar j := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hlt_o1 : ∀ x ∈ (List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i)),
      x ≠ tmpVar j := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hlt_o0 : ∀ x ∈ (List.range A₀.numBorrowsMut).map
      (fun i => tmpVar (1 + A.numLoansMut + A₁.numBorrowsMut + i)), x ≠ tmpVar j := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hvar_tbl : ∀ {table : List ((Loan × HLLC.Ty) × Var)},
      (∀ entry ∈ table, entry.2 ≠ tmpVar j) →
      ∀ {qs : List (Loan × HLLC.Ty)},
        (mkTupleExpr (qs.map (lookupLoanVarExpr table))).hasVar (tmpVar j) = Bool.false := by
    intro table ht qs
    refine hasVar_mkTupleExpr_false _ (tmpVar j) (fun e he => ?_)
    rcases List.mem_map.mp he with ⟨q, _, rfl⟩
    refine hasVar_lookupLoanExpr_false _ q (tmpVar j) (fun entry hm => ?_)
    rcases List.mem_map.mp hm with ⟨⟨q', x⟩, hx, rfl⟩
    exact beq_false_of_ne (ht (q', x) hx)
  have hm :
      (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
        (A₀.borrowsMutTyped.zip ((List.range A₀.numBorrowsMut).map
          (fun i => tmpVar (1 + A.numLoansMut + A₁.numBorrowsMut + i))) ++
        A₁.borrowsMutTyped.zip ((List.range A₁.numBorrowsMut).map
          (fun i => tmpVar (1 + A.numLoansMut + i))))))).hasVar (tmpVar j) = Bool.false := by
    refine hvar_tbl (fun entry hm => ?_)
    rcases List.mem_append.mp hm with h₀ | h₁
    · exact hlt_o0 entry.2 (List.of_mem_zip h₀).2
    · exact hlt_o1 entry.2 (List.of_mem_zip h₁).2
  have hc0 :
      (HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
        (A₁.borrowsMutTyped.zip ((List.range A₁.numBorrowsMut).map
          (fun i => tmpVar (1 + A.numLoansMut + i))) ++
        A.loansMutTyped.zip ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i)))))))).hasVar
          (tmpVar j) = Bool.false := by
    simp only [HLLC.Expr.hasVar, beq_false_of_ne (backVar_ne_tmpVar A₀.absId j), Bool.false_or]
    refine hvar_tbl (fun entry hm => ?_)
    rcases List.mem_append.mp hm with h₁ | hi
    · exact hlt_o1 entry.2 (List.of_mem_zip h₁).2
    · exact hlt_in entry.2 (List.of_mem_zip hi).2
  have hc1 :
      (HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr
        (A.loansMutTyped.zip ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i)))))))).hasVar
          (tmpVar j) = Bool.false := by
    simp only [HLLC.Expr.hasVar, beq_false_of_ne (backVar_ne_tmpVar A₁.absId j), Bool.false_or]
    exact hvar_tbl (fun entry hm => hlt_in entry.2 (List.of_mem_zip hm).2)
  refine ⟨hm, letTuple_hasVar_false _ _ _ _ hc0 (.inr hm),
    letTuple_hasVar_false _ _ _ _ hc1 (.inr (letTuple_hasVar_false _ _ _ _ hc0 (.inr hm)))⟩

private theorem range_tmpVar_disj {b₁ n₁ b₂ n₂ : Nat} (hle : b₁ + n₁ ≤ b₂) :
    ∀ x ∈ (List.range n₁).map (fun i => tmpVar (b₁ + i)),
    ∀ y ∈ (List.range n₂).map (fun i => tmpVar (b₂ + i)), x ≠ y := by
  intro x hx y hy
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
  rw [List.mem_range] at hi
  exact mt tmpVar_inj.mp (by omega)

theorem wp_app_mergeAbsClosure_mono {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A₀ A₁ A : RegionAbs) {f₁ f₀ : HLLC.Val} {inHVs : List HLLC.Val}
    (hlook₁ : ρ.lookup? (backVar A₁.absId) = some f₁)
    (hlook₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlen : inHVs.length = A.numLoansMut) (Φ : Post GF) :
    let m := A.numLoansMut
    let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut
    let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    let body :=
      letTuple inVars (.var (tmpVar 0))
        (letTuple outVars₁ call₁
          (letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
            (tmpScratch + inVars.length + outVars₁.length))
          (tmpScratch + inVars.length))
        tmpScratch
    let argsFor₁_vals := A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip inHVs))
    HLLC.Iris.wpWith MSpecs E prog (.app (.val f₁) (.val (mkTupleVal argsFor₁_vals)))
      (bindVal Φ fun v₁ => iprop(
        ∃ outHVs₁ : List HLLC.Val,
          ⌜v₁ = mkTupleVal outHVs₁ ∧ outHVs₁.length = n₁⌝ ∗
          let argsFor₀_vals := A₀.loansMutTyped.map (lookupLoanVal
            (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs))
          HLLC.Iris.wpWith MSpecs E prog (.app (.val f₀) (.val (mkTupleVal argsFor₀_vals)))
            (bindVal Φ fun v₀ => iprop(
              ∃ outHVs₀ : List HLLC.Val,
                ⌜v₀ = mkTupleVal outHVs₀ ∧ outHVs₀.length = n₀⌝ ∗
                let mergedOut_vals := A.borrowsMutTyped.map (lookupLoanVal
                  (A₀.borrowsMutTyped.zip outHVs₀ ++ A₁.borrowsMutTyped.zip outHVs₁))
                iprop(|={E}=> Φ (.val (mkTupleVal mergedOut_vals))))))) ⊢
      HLLC.Iris.wpWith MSpecs E prog
        (.app (.val (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))))
          (.val (mkTupleVal inHVs))) Φ := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal inHVs)
  have hvars_in : ∀ x ∈ inVars, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno := hasVar_tmpVar_ge_mergeAbs_inner A₀ A₁ A
  have hlen_in : inVars.length = inHVs.length := by dsimp [inVars, m]; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal inHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_in hvars_in (fun j hj => (hno j hj).2.2) Φ]
  let ρ₁ := setList ρ₀ (inVars.zip inHVs)
  have hback₁ : ρ₁.lookup? (backVar A₁.absId) = some f₁ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₁.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A₁.absId 0] using hlook₁
  have hback₀ : ρ₁.lookup? (backVar A₀.absId) = some f₀ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₀.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A₀.absId 0] using hlook₀
  have hfor_in : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) inVars inHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m) hlen_in
  have hlen_lt : A.loansMutTyped.length = inVars.length := by
    dsimp [inVars, m]; rw [List.length_map, List.length_range, loansMutTyped_length]
  have htab_in := forall₂_zip_lookup ρ₁ A.loansMutTyped inVars inHVs hlen_lt
    ((loansMutTyped_length A).trans hlen.symm) hfor_in
  have harg₁_ev : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A₁.loansMutTyped.map
        (lookupLoanVarExpr (A.loansMutTyped.zip inVars)))).substMany ρ₁) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal (A₁.loansMutTyped.map
          (lookupLoanVal (A.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A₁.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_in q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback₁,
    wp_app_val_expr f₁ harg₁_ev]
  refine wpWith_mono (fun r₁ => ?_)
  cases r₁ with
  | panic => exact .rfl
  | val v₁ =>
    simp only [bindVal_val]
    iintro ⟨%outHVs₁, %hspec₁, Hwp₁⟩
    rcases hspec₁ with ⟨rfl, hlen₁⟩
    have hlen_o1 : outVars₁.length = outHVs₁.length := by
      dsimp [outVars₁, n₁]; rw [List.length_map, List.length_range, hlen₁]
    have hvars_o1 : ∀ x ∈ outVars₁, ∀ j, tmpScratch + inVars.length ≤ j → x ≠ tmpVar j := by
      intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
    have hno_o1 : ∀ j, tmpScratch + inVars.length ≤ j →
        (letTuple outVars₀
          (HLLC.Expr.app (.var (backVar A₀.absId))
            (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
              (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)))))
          (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
            (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁))))
          (tmpScratch + inVars.length + outVars₁.length)).hasVar (tmpVar j) = Bool.false :=
      fun j hj => (hno j (by omega)).2.1
    rw [wp_substMany_letTuple_val hlen_o1 hvars_o1 hno_o1 Φ]
    let ρ₂ := setList ρ₁ (outVars₁.zip outHVs₁)
    have hback₀' : ρ₂.lookup? (backVar A₀.absId) = some f₀ := by
      refine (lookup?_setList_of_not_mem _ _ (fun hm => by
        rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
        rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
        exact backVar_ne_tmpVar A₀.absId (1 + m + i) hi.symm)).trans hback₀
    have hfor_in₂ := forall₂_lookup?_setList_preserve ρ₁ (vs₂ := outHVs₁)
      (range_tmpVar_disj (b₁ := 1) (n₁ := m) (b₂ := 1 + m) (n₂ := n₁) (Nat.le_refl _)) hfor_in
    have htab_in₂ := forall₂_zip_lookup ρ₂ A.loansMutTyped inVars inHVs hlen_lt
      ((loansMutTyped_length A).trans hlen.symm) hfor_in₂
    have hfor_o1 : List.Forall₂ (fun x hv => ρ₂.lookup? x = some hv) outVars₁ outHVs₁ :=
      forall₂_lookup?_setList_of_nodup ρ₁ (nodup_map_tmpVar_range (1 + m) n₁) hlen_o1
    have hlen_o1t : A₁.borrowsMutTyped.length = outVars₁.length := by
      dsimp [outVars₁, n₁]; rw [List.length_map, List.length_range, borrowsMutTyped_length]
    have hlen_o1h : A₁.borrowsMutTyped.length = outHVs₁.length := by
      rw [borrowsMutTyped_length]; exact hlen₁.symm
    have htab_o1 := forall₂_zip_lookup ρ₂ A₁.borrowsMutTyped outVars₁ outHVs₁ hlen_o1t hlen_o1h hfor_o1
    have htab_0 :
        List.Forall₂ (fun a b => a.1 = b.1 ∧ ρ₂.lookup? a.2 = some b.2)
          (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)
          (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs) :=
      List.Forall₂.append htab_o1 htab_in₂
    have harg₀_ev : ∀ Ψ : Post GF,
        HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
          (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)))).substMany ρ₂) Ψ =
          iprop(|={E}=> Ψ (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal
            (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs)))))) :=
      fun Ψ => wp_substMany_mkTupleExpr_vals
        (forall₂_map_pair A₀.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_0 q)) Ψ
    rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback₀',
      wp_app_val_expr f₀ harg₀_ev]
    iapply (wpWith_mono (fun r₀ => ?_))
    rotate_left
    · iexact Hwp₁
    · cases r₀ with
      | panic => exact .rfl
      | val v₀ =>
        simp only [bindVal_val]
        iintro ⟨%outHVs₀, %hspec₀, Hwp₀⟩
        rcases hspec₀ with ⟨rfl, hlen₀⟩
        have hlen_o0 : outVars₀.length = outHVs₀.length := by
          dsimp [outVars₀, n₀]; rw [List.length_map, List.length_range, hlen₀]
        have hvars_o0 : ∀ x ∈ outVars₀, ∀ j,
            tmpScratch + inVars.length + outVars₁.length ≤ j → x ≠ tmpVar j := by
          intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
        have hno_o0 : ∀ j, tmpScratch + inVars.length + outVars₁.length ≤ j →
            (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
              (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁)))).hasVar
                (tmpVar j) = Bool.false :=
          fun j hj => (hno j (by omega)).1
        rw [wp_substMany_letTuple_val hlen_o0 hvars_o0 hno_o0 Φ]
        let ρ₃ := setList ρ₂ (outVars₀.zip outHVs₀)
        have hfor_o1' := forall₂_lookup?_setList_preserve ρ₂ (vs₂ := outHVs₀)
          (range_tmpVar_disj (b₁ := 1 + m) (n₁ := n₁) (b₂ := 1 + m + n₁) (n₂ := n₀) (Nat.le_refl _))
          hfor_o1
        have htab_o1' := forall₂_zip_lookup ρ₃ A₁.borrowsMutTyped outVars₁ outHVs₁ hlen_o1t hlen_o1h hfor_o1'
        have hfor_o0 : List.Forall₂ (fun x hv => ρ₃.lookup? x = some hv) outVars₀ outHVs₀ :=
          forall₂_lookup?_setList_of_nodup ρ₂ (nodup_map_tmpVar_range (1 + m + n₁) n₀) hlen_o0
        have hlen_o0t : A₀.borrowsMutTyped.length = outVars₀.length := by
          dsimp [outVars₀, n₀]; rw [List.length_map, List.length_range, borrowsMutTyped_length]
        have hlen_o0h : A₀.borrowsMutTyped.length = outHVs₀.length := by
          rw [borrowsMutTyped_length]; exact hlen₀.symm
        have htab_o0 := forall₂_zip_lookup ρ₃ A₀.borrowsMutTyped outVars₀ outHVs₀ hlen_o0t hlen_o0h hfor_o0
        have htab_m := List.Forall₂.append htab_o0 htab_o1'
        rw [wp_substMany_mkTupleExpr_vals
          (forall₂_map_pair A.borrowsMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_m q)) Φ]
        iexact Hwp₀

theorem wp_app_mergeAbsClosure_elim {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A₀ A₁ A : RegionAbs) {f₁ f₀ : HLLC.Val} {inHVs : List HLLC.Val}
    (hlook₁ : ρ.lookup? (backVar A₁.absId) = some f₁)
    (hlook₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlen : inHVs.length = A.numLoansMut) (Φ : Post GF) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    let body := letTuple inVars (.var (tmpVar 0)) (letTuple outVars₁
      (HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁))
      (letTuple outVars₀ (HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀))
        (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
      (tmpScratch + inVars.length)) tmpScratch
    let argsFor₁_vals := A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip inHVs))
    HLLC.Iris.wpWith MSpecs E prog
      (.app (.val (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))))
        (.val (mkTupleVal inHVs))) Φ ⊢
      iprop(∃ Ψ₁ : Post GF,
        HLLC.Iris.wpWith MSpecs E prog (.app (.val f₁) (.val (mkTupleVal argsFor₁_vals))) Ψ₁ ∗
        (∀ outHVs₁ : List HLLC.Val,
          ⌜outHVs₁.length = n₁⌝ -∗
          Ψ₁ (.val (mkTupleVal outHVs₁)) -∗
          ∃ Ψ₀ : Post GF,
            HLLC.Iris.wpWith MSpecs E prog
              (.app (.val f₀) (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal
                (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs)))))) Ψ₀ ∗
            (∀ outHVs₀ : List HLLC.Val,
              ⌜outHVs₀.length = n₀⌝ -∗
              Ψ₀ (.val (mkTupleVal outHVs₀)) ={E}=∗
              Φ (.val (mkTupleVal (A.borrowsMutTyped.map (lookupLoanVal
                (A₀.borrowsMutTyped.zip outHVs₀ ++ A₁.borrowsMutTyped.zip outHVs₁)))))))) := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal inHVs)
  have hvars_in : ∀ x ∈ inVars, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno := hasVar_tmpVar_ge_mergeAbs_inner A₀ A₁ A
  have hlen_in : inVars.length = inHVs.length := by dsimp [inVars, m]; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal inHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_in hvars_in (fun j hj => (hno j hj).2.2) Φ]
  let ρ₁ := setList ρ₀ (inVars.zip inHVs)
  have hback₁ : ρ₁.lookup? (backVar A₁.absId) = some f₁ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₁.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A₁.absId 0] using hlook₁
  have hback₀ : ρ₁.lookup? (backVar A₀.absId) = some f₀ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₀.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A₀.absId 0] using hlook₀
  have hfor_in : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) inVars inHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m) hlen_in
  have hlen_lt : A.loansMutTyped.length = inVars.length := by
    dsimp [inVars, m]; rw [List.length_map, List.length_range, loansMutTyped_length]
  have htab_in := forall₂_zip_lookup ρ₁ A.loansMutTyped inVars inHVs hlen_lt
    ((loansMutTyped_length A).trans hlen.symm) hfor_in
  have harg₁_ev : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A₁.loansMutTyped.map
        (lookupLoanVarExpr (A.loansMutTyped.zip inVars)))).substMany ρ₁) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal (A₁.loansMutTyped.map
          (lookupLoanVal (A.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A₁.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_in q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback₁,
    wp_app_val_expr f₁ harg₁_ev]
  iintro Hwp₁
  iexists (bindVal Φ fun v₁ =>
    HLLC.Iris.wpWith MSpecs E prog
      ((letTuple outVars₁ (.val v₁)
        (letTuple outVars₀
          (HLLC.Expr.app (.var (backVar A₀.absId))
            (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
              (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)))))
          (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
            (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁))))
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)).substMany ρ₁) Φ)
  iframe Hwp₁
  iintro %outHVs₁ %hlen₁
  dsimp only [bindVal]
  have hlen_o1 : outVars₁.length = outHVs₁.length := by
    dsimp [outVars₁, n₁]; rw [List.length_map, List.length_range, hlen₁]
  have hvars_o1 : ∀ x ∈ outVars₁, ∀ j, tmpScratch + inVars.length ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno_o1 : ∀ j, tmpScratch + inVars.length ≤ j →
      (letTuple outVars₀
        (HLLC.Expr.app (.var (backVar A₀.absId))
          (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
            (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)))))
        (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
          (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁))))
        (tmpScratch + inVars.length + outVars₁.length)).hasVar (tmpVar j) = Bool.false :=
    fun j hj => (hno j (by omega)).2.1
  rw [wp_substMany_letTuple_val hlen_o1 hvars_o1 hno_o1 Φ]
  let ρ₂ := setList ρ₁ (outVars₁.zip outHVs₁)
  have hback₀' : ρ₂.lookup? (backVar A₀.absId) = some f₀ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₀.absId (1 + m + i) hi.symm)).trans hback₀
  have hfor_in₂ := forall₂_lookup?_setList_preserve ρ₁ (vs₂ := outHVs₁)
    (range_tmpVar_disj (b₁ := 1) (n₁ := m) (b₂ := 1 + m) (n₂ := n₁) (Nat.le_refl _)) hfor_in
  have htab_in₂ := forall₂_zip_lookup ρ₂ A.loansMutTyped inVars inHVs hlen_lt
    ((loansMutTyped_length A).trans hlen.symm) hfor_in₂
  have hfor_o1 : List.Forall₂ (fun x hv => ρ₂.lookup? x = some hv) outVars₁ outHVs₁ :=
    forall₂_lookup?_setList_of_nodup ρ₁ (nodup_map_tmpVar_range (1 + m) n₁) hlen_o1
  have hlen_o1t : A₁.borrowsMutTyped.length = outVars₁.length := by
    dsimp [outVars₁, n₁]; rw [List.length_map, List.length_range, borrowsMutTyped_length]
  have hlen_o1h : A₁.borrowsMutTyped.length = outHVs₁.length := by
    rw [borrowsMutTyped_length]; exact hlen₁.symm
  have htab_o1 := forall₂_zip_lookup ρ₂ A₁.borrowsMutTyped outVars₁ outHVs₁ hlen_o1t hlen_o1h hfor_o1
  have htab_0 :
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ρ₂.lookup? a.2 = some b.2)
        (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)
        (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs) :=
    List.Forall₂.append htab_o1 htab_in₂
  have harg₀_ev : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
        (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)))).substMany ρ₂) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal
          (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A₀.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_0 q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback₀',
    wp_app_val_expr f₀ harg₀_ev]
  iintro HΨ₁
  iexists (bindVal Φ fun v₀ =>
    HLLC.Iris.wpWith MSpecs E prog
      ((letTuple outVars₀ (.val v₀)
        (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
          (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁))))
        (tmpScratch + inVars.length + outVars₁.length)).substMany ρ₂) Φ)
  iframe HΨ₁
  iintro %outHVs₀ %hlen₀
  dsimp only [bindVal]
  have hlen_o0 : outVars₀.length = outHVs₀.length := by
    dsimp [outVars₀, n₀]; rw [List.length_map, List.length_range, hlen₀]
  have hvars_o0 : ∀ x ∈ outVars₀, ∀ j,
      tmpScratch + inVars.length + outVars₁.length ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno_o0 : ∀ j, tmpScratch + inVars.length + outVars₁.length ≤ j →
      (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
        (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁)))).hasVar
          (tmpVar j) = Bool.false :=
    fun j hj => (hno j (by omega)).1
  rw [wp_substMany_letTuple_val hlen_o0 hvars_o0 hno_o0 Φ]
  let ρ₃ := setList ρ₂ (outVars₀.zip outHVs₀)
  have hfor_o1' := forall₂_lookup?_setList_preserve ρ₂ (vs₂ := outHVs₀)
    (range_tmpVar_disj (b₁ := 1 + m) (n₁ := n₁) (b₂ := 1 + m + n₁) (n₂ := n₀) (Nat.le_refl _))
    hfor_o1
  have htab_o1' := forall₂_zip_lookup ρ₃ A₁.borrowsMutTyped outVars₁ outHVs₁ hlen_o1t hlen_o1h hfor_o1'
  have hfor_o0 : List.Forall₂ (fun x hv => ρ₃.lookup? x = some hv) outVars₀ outHVs₀ :=
    forall₂_lookup?_setList_of_nodup ρ₂ (nodup_map_tmpVar_range (1 + m + n₁) n₀) hlen_o0
  have hlen_o0t : A₀.borrowsMutTyped.length = outVars₀.length := by
    dsimp [outVars₀, n₀]; rw [List.length_map, List.length_range, borrowsMutTyped_length]
  have hlen_o0h : A₀.borrowsMutTyped.length = outHVs₀.length := by
    rw [borrowsMutTyped_length]; exact hlen₀.symm
  have htab_o0 := forall₂_zip_lookup ρ₃ A₀.borrowsMutTyped outVars₀ outHVs₀ hlen_o0t hlen_o0h hfor_o0
  have htab_m := List.Forall₂.append htab_o0 htab_o1'
  rw [wp_substMany_mkTupleExpr_vals
    (forall₂_map_pair A.borrowsMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_m q)) Φ]
  iintro HΨ₀
  iexact HΨ₀

theorem wp_app_mergeAbsClosure {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A₀ A₁ A : RegionAbs) {f₁ f₀ : HLLC.Val} {inHVs outHVs₁ outHVs₀ : List HLLC.Val}
    (hlook₁ : ρ.lookup? (backVar A₁.absId) = some f₁)
    (hlook₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlen : inHVs.length = A.numLoansMut)
    (hlen₁ : outHVs₁.length = A₁.numBorrowsMut)
    (hlen₀ : outHVs₀.length = A₀.numBorrowsMut)
    (happ₁ : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.app (.val f₁) (.val (mkTupleVal
        (A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip inHVs)))))) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal outHVs₁))))
    (happ₀ : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.app (.val f₀) (.val (mkTupleVal
        (A₀.loansMutTyped.map (lookupLoanVal
          (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs)))))) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal outHVs₀))))
    (Φ : Post GF) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    let body := letTuple inVars (.var (tmpVar 0)) (letTuple outVars₁
      (HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁))
      (letTuple outVars₀ (HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀))
        (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
      (tmpScratch + inVars.length)) tmpScratch
    let mergedOut_vals := A.borrowsMutTyped.map (lookupLoanVal
      (A₀.borrowsMutTyped.zip outHVs₀ ++ A₁.borrowsMutTyped.zip outHVs₁))
    HLLC.Iris.wpWith MSpecs E prog (.app (.val (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))))
      (.val (mkTupleVal inHVs))) Φ = iprop(|={E}=> Φ (.val (mkTupleVal mergedOut_vals))) := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal inHVs)
  have hvars_in : ∀ x ∈ inVars, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno := hasVar_tmpVar_ge_mergeAbs_inner A₀ A₁ A
  have hlen_in : inVars.length = inHVs.length := by dsimp [inVars, m]; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal inHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_in hvars_in (fun j hj => (hno j hj).2.2) Φ]
  let ρ₁ := setList ρ₀ (inVars.zip inHVs)
  have hback₁ : ρ₁.lookup? (backVar A₁.absId) = some f₁ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₁.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A₁.absId 0] using hlook₁
  have hback₀ : ρ₁.lookup? (backVar A₀.absId) = some f₀ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₀.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A₀.absId 0] using hlook₀
  have hfor_in : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) inVars inHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m) hlen_in
  have hlen_lt : A.loansMutTyped.length = inVars.length := by
    dsimp [inVars, m]; rw [List.length_map, List.length_range, loansMutTyped_length]
  have htab_in := forall₂_zip_lookup ρ₁ A.loansMutTyped inVars inHVs hlen_lt ((loansMutTyped_length A).trans hlen.symm) hfor_in
  have harg₁_ev : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A₁.loansMutTyped.map
      (lookupLoanVarExpr (A.loansMutTyped.zip inVars)))).substMany ρ₁) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal (A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals (forall₂_map_pair A₁.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_in q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback₁,
    wp_app_val_expr f₁ harg₁_ev, happ₁, bindVal_val, fupd_wpWith]
  have hlen_o1 : outVars₁.length = outHVs₁.length := by dsimp [outVars₁, n₁]; rw [List.length_map, List.length_range, hlen₁]
  have hvars_o1 : ∀ x ∈ outVars₁, ∀ j, tmpScratch + inVars.length ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  rw [wp_substMany_letTuple_val hlen_o1 hvars_o1 (fun j hj => (hno j (by omega)).2.1) Φ]
  let ρ₂ := setList ρ₁ (outVars₁.zip outHVs₁)
  have hback₀' : ρ₂.lookup? (backVar A₀.absId) = some f₀ := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A₀.absId (1 + m + i) hi.symm)).trans hback₀
  have hfor_in₂ := forall₂_lookup?_setList_preserve ρ₁ (vs₂ := outHVs₁)
    (range_tmpVar_disj (b₁ := 1) (n₁ := m) (b₂ := 1 + m) (n₂ := n₁) (Nat.le_refl _)) hfor_in
  have htab_in₂ := forall₂_zip_lookup ρ₂ A.loansMutTyped inVars inHVs hlen_lt ((loansMutTyped_length A).trans hlen.symm) hfor_in₂
  have hfor_o1 : List.Forall₂ (fun x hv => ρ₂.lookup? x = some hv) outVars₁ outHVs₁ :=
    forall₂_lookup?_setList_of_nodup ρ₁ (nodup_map_tmpVar_range (1 + m) n₁) hlen_o1
  have hlen_o1t : A₁.borrowsMutTyped.length = outVars₁.length := by dsimp [outVars₁, n₁]; rw [List.length_map, List.length_range, borrowsMutTyped_length]
  have hlen_o1h : A₁.borrowsMutTyped.length = outHVs₁.length := by rw [borrowsMutTyped_length]; exact hlen₁.symm
  have htab_0 := List.Forall₂.append (forall₂_zip_lookup ρ₂ A₁.borrowsMutTyped outVars₁ outHVs₁ hlen_o1t hlen_o1h hfor_o1) htab_in₂
  have harg₀_ev : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A₀.loansMutTyped.map
      (lookupLoanVarExpr (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars)))).substMany ρ₂) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip outHVs₁ ++ A.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals (forall₂_map_pair A₀.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_0 q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback₀',
    wp_app_val_expr f₀ harg₀_ev, happ₀, bindVal_val, fupd_wpWith]
  have hlen_o0 : outVars₀.length = outHVs₀.length := by dsimp [outVars₀, n₀]; rw [List.length_map, List.length_range, hlen₀]
  have hvars_o0 : ∀ x ∈ outVars₀, ∀ j, tmpScratch + inVars.length + outVars₁.length ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  rw [wp_substMany_letTuple_val hlen_o0 hvars_o0 (fun j hj => (hno j (by omega)).1) Φ]
  let ρ₃ := setList ρ₂ (outVars₀.zip outHVs₀)
  have hfor_o1' := forall₂_lookup?_setList_preserve ρ₂ (vs₂ := outHVs₀)
    (range_tmpVar_disj (b₁ := 1 + m) (n₁ := n₁) (b₂ := 1 + m + n₁) (n₂ := n₀) (Nat.le_refl _)) hfor_o1
  have hlen_o0t : A₀.borrowsMutTyped.length = outVars₀.length := by dsimp [outVars₀, n₀]; rw [List.length_map, List.length_range, borrowsMutTyped_length]
  have hlen_o0h : A₀.borrowsMutTyped.length = outHVs₀.length := by rw [borrowsMutTyped_length]; exact hlen₀.symm
  have htab_m := List.Forall₂.append
    (forall₂_zip_lookup ρ₃ A₀.borrowsMutTyped outVars₀ outHVs₀ hlen_o0t hlen_o0h
      (forall₂_lookup?_setList_of_nodup ρ₂ (nodup_map_tmpVar_range (1 + m + n₁) n₀) hlen_o0))
    (forall₂_zip_lookup ρ₃ A₁.borrowsMutTyped outVars₁ outHVs₁ hlen_o1t hlen_o1h hfor_o1')
  exact wp_substMany_mkTupleExpr_vals (forall₂_map_pair A.borrowsMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_m q)) Φ

theorem wp_substMany_synthesizeAbsPermCont {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (vals' : List Val) (k : HLLC.Expr) (Φ : Post GF) :
    let A' : RegionAbs := { A with vals := vals' }
    let m' := A'.loansMutTyped.length
    let n := A.borrowsMutTyped.length
    let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
    let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
    let inTable' := A'.loansMutTyped.zip inVars'
    let outTable := A.borrowsMutTyped.zip outVars
    let argsForA := A.loansMutTyped.map (lookupLoanVarExpr inTable')
    let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
    let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
    let tmpScratch := 1 + m' + n + 1
    let body :=
      letTuple inVars' (.var (tmpVar 0))
        (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length))
        tmpScratch
    HLLC.Iris.wpWith MSpecs E prog ((synthesizeAbsPermCont A vals' k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany (ρ.set (backVar A.absId) (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0))))))
        Φ := by
  dsimp only [synthesizeAbsPermCont]
  rw [wp_substMany_letIn_bind, substMany_lam, wpWith_lam, bindVal_val, fupd_wpWith]

private theorem hasVar_tmpVar_ge_absPerm_inner (A : RegionAbs) (vals' : List Val) :
    let A' : RegionAbs := { A with vals := vals' }
    let m' := A'.loansMutTyped.length
    let n := A.borrowsMutTyped.length
    let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
    let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
    let argsForA := A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))
    let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))
    let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
    let tmpScratch := 1 + m' + n + 1
    ∀ j, tmpScratch ≤ j →
      ((mkTupleExpr outExprs').hasVar (tmpVar j) = Bool.false) ∧
      ((letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)).hasVar (tmpVar j) =
        Bool.false) := by
  dsimp only
  intro j hj
  have hvar_tbl : ∀ {table : List ((Loan × HLLC.Ty) × Var)}, (∀ entry ∈ table, entry.2 ≠ tmpVar j) →
      ∀ {qs : List (Loan × HLLC.Ty)}, (mkTupleExpr (qs.map (lookupLoanVarExpr table))).hasVar (tmpVar j) = Bool.false := by
    intro table ht qs; refine hasVar_mkTupleExpr_false _ (tmpVar j) (fun e he => ?_)
    rcases List.mem_map.mp he with ⟨q, _, rfl⟩
    refine hasVar_lookupLoanExpr_false _ q (tmpVar j) (fun entry hm => ?_)
    rcases List.mem_map.mp hm with ⟨⟨q', x⟩, hx, rfl⟩
    exact beq_false_of_ne (ht (q', x) hx)
  have hout : (mkTupleExpr (({ A with vals := vals' } : RegionAbs).borrowsMutTyped.map (lookupLoanVarExpr
      (A.borrowsMutTyped.zip ((List.range A.borrowsMutTyped.length).map
        (fun i => tmpVar (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + i))))))).hasVar
          (tmpVar j) = Bool.false := by
    refine hvar_tbl (fun entry hm => ?_)
    rcases List.mem_map.mp (List.of_mem_zip hm).2 with ⟨i, hi, heq⟩
    rw [List.mem_range] at hi; rw [← heq]; exact mt tmpVar_inj.mp (by omega)
  have hcall : (HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr
      (({ A with vals := vals' } : RegionAbs).loansMutTyped.zip
        ((List.range ({ A with vals := vals' } : RegionAbs).loansMutTyped.length).map (fun i => tmpVar (1 + i)))))))).hasVar
          (tmpVar j) = Bool.false := by
    simp only [HLLC.Expr.hasVar, beq_false_of_ne (backVar_ne_tmpVar A.absId j), Bool.false_or]
    refine hvar_tbl (fun entry hm => ?_)
    rcases List.mem_map.mp (List.of_mem_zip hm).2 with ⟨i, hi, heq⟩
    rw [List.mem_range] at hi; rw [← heq]; exact mt tmpVar_inj.mp (by omega)
  exact ⟨hout, letTuple_hasVar_false _ _ _ _ hcall (.inr hout)⟩

theorem wp_app_absPermClosure_mono {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (vals' : List Val) {f_old : HLLC.Val} {inHVs : List HLLC.Val}
    (hlook : ρ.lookup? (backVar A.absId) = some f_old)
    (hlen : inHVs.length = ({ A with vals := vals' } : RegionAbs).loansMutTyped.length) (Φ : Post GF) :
    let A' : RegionAbs := { A with vals := vals' }
    let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
    let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
    let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
    let argsForA := A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))
    let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))
    let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
    let tmpScratch := 1 + m' + n + 1
    let body := letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
    let argsA_vals := A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip inHVs))
    HLLC.Iris.wpWith MSpecs E prog (.app (.val f_old) (.val (mkTupleVal argsA_vals)))
      (bindVal Φ fun v_out => iprop(
        ∃ outHVs : List HLLC.Val,
          ⌜v_out = mkTupleVal outHVs ∧ outHVs.length = n⌝ ∗
          let out'_vals := A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip outHVs))
          iprop(|={E}=> Φ (.val (mkTupleVal out'_vals))))) ⊢
      HLLC.Iris.wpWith MSpecs E prog
        (.app (.val (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))))
          (.val (mkTupleVal inHVs))) Φ := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let tmpScratch := 1 + m' + n + 1
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal inHVs)
  have hvars_in : ∀ x ∈ inVars', ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno := hasVar_tmpVar_ge_absPerm_inner A vals'
  have hlen_in : inVars'.length = inHVs.length := by dsimp [inVars', m', A']; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal inHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_in hvars_in (fun j hj => (hno j hj).2) Φ]
  let ρ₁ := setList ρ₀ (inVars'.zip inHVs)
  have hback : ρ₁.lookup? (backVar A.absId) = some f_old := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A.absId 0] using hlook
  have hfor_in : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) inVars' inHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m') hlen_in
  have hlen_lt : A'.loansMutTyped.length = inVars'.length := by dsimp [inVars', m']; rw [List.length_map, List.length_range]
  have htab_in := forall₂_zip_lookup ρ₁ A'.loansMutTyped inVars' inHVs hlen_lt hlen.symm hfor_in
  have harg_ev : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A.loansMutTyped.map
        (lookupLoanVarExpr (A'.loansMutTyped.zip inVars')))).substMany ρ₁) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal (A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_in q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback,
    wp_app_val_expr f_old harg_ev]
  refine wpWith_mono (fun r_out => ?_)
  cases r_out with
  | panic => exact .rfl
  | val v_out =>
    simp only [bindVal_val]
    iintro ⟨%outHVs, %hspec, Hwp⟩
    rcases hspec with ⟨rfl, hlen_out⟩
    have hlen_o : outVars.length = outHVs.length := by dsimp [outVars, n]; rw [List.length_map, List.length_range, hlen_out]
    have hvars_o : ∀ x ∈ outVars, ∀ j, tmpScratch + inVars'.length ≤ j → x ≠ tmpVar j := by
      intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
    rw [wp_substMany_letTuple_val hlen_o hvars_o (fun j hj => (hno j (by omega)).1) Φ]
    let ρ₂ := setList ρ₁ (outVars.zip outHVs)
    have hfor_o : List.Forall₂ (fun x hv => ρ₂.lookup? x = some hv) outVars outHVs :=
      forall₂_lookup?_setList_of_nodup ρ₁ (nodup_map_tmpVar_range (1 + m') n) hlen_o
    have hlen_ot : A.borrowsMutTyped.length = outVars.length := by dsimp [outVars, n]; rw [List.length_map, List.length_range]
    have htab_o := forall₂_zip_lookup ρ₂ A.borrowsMutTyped outVars outHVs hlen_ot hlen_out.symm hfor_o
    rw [wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A'.borrowsMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_o q)) Φ]
    iexact Hwp

theorem wp_app_absPermClosure_elim {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (vals' : List Val) {f_old : HLLC.Val} {inHVs : List HLLC.Val}
    (hlook : ρ.lookup? (backVar A.absId) = some f_old)
    (hlen : inHVs.length = ({ A with vals := vals' } : RegionAbs).loansMutTyped.length) (Φ : Post GF) :
    let A' : RegionAbs := { A with vals := vals' }
    let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
    let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
    let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
    let argsForA := A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))
    let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))
    let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
    let tmpScratch := 1 + m' + n + 1
    let body := letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
    let argsA_vals := A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip inHVs))
    HLLC.Iris.wpWith MSpecs E prog
      (.app (.val (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))))
        (.val (mkTupleVal inHVs))) Φ ⊢
      iprop(∃ Ψ_mid : Post GF,
        HLLC.Iris.wpWith MSpecs E prog (.app (.val f_old) (.val (mkTupleVal argsA_vals))) Ψ_mid ∗
        (∀ outHVs : List HLLC.Val,
          ⌜outHVs.length = n⌝ -∗
          Ψ_mid (.val (mkTupleVal outHVs)) ={E}=∗
          Φ (.val (mkTupleVal (A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip outHVs))))))) := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let tmpScratch := 1 + m' + n + 1
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal inHVs)
  have hvars_in : ∀ x ∈ inVars', ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno := hasVar_tmpVar_ge_absPerm_inner A vals'
  have hlen_in : inVars'.length = inHVs.length := by dsimp [inVars', m', A']; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal inHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_in hvars_in (fun j hj => (hno j hj).2) Φ]
  let ρ₁ := setList ρ₀ (inVars'.zip inHVs)
  have hback : ρ₁.lookup? (backVar A.absId) = some f_old := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A.absId 0] using hlook
  have hfor_in : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) inVars' inHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m') hlen_in
  have hlen_lt : A'.loansMutTyped.length = inVars'.length := by dsimp [inVars', m']; rw [List.length_map, List.length_range]
  have htab_in := forall₂_zip_lookup ρ₁ A'.loansMutTyped inVars' inHVs hlen_lt hlen.symm hfor_in
  have harg_ev : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A.loansMutTyped.map
        (lookupLoanVarExpr (A'.loansMutTyped.zip inVars')))).substMany ρ₁) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal (A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_in q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback,
    wp_app_val_expr f_old harg_ev]
  iintro Hwp
  iexists (bindVal Φ fun v_out =>
    HLLC.Iris.wpWith MSpecs E prog
      ((letTuple outVars (.val v_out)
        (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))))
        (tmpScratch + inVars'.length)).substMany ρ₁) Φ)
  iframe Hwp
  iintro %outHVs %hlen_out
  dsimp only [bindVal]
  have hlen_o : outVars.length = outHVs.length := by dsimp [outVars, n]; rw [List.length_map, List.length_range, hlen_out]
  have hvars_o : ∀ x ∈ outVars, ∀ j, tmpScratch + inVars'.length ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  rw [wp_substMany_letTuple_val hlen_o hvars_o (fun j hj => (hno j (by omega)).1) Φ]
  let ρ₂ := setList ρ₁ (outVars.zip outHVs)
  have hfor_o : List.Forall₂ (fun x hv => ρ₂.lookup? x = some hv) outVars outHVs :=
    forall₂_lookup?_setList_of_nodup ρ₁ (nodup_map_tmpVar_range (1 + m') n) hlen_o
  have hlen_ot : A.borrowsMutTyped.length = outVars.length := by dsimp [outVars, n]; rw [List.length_map, List.length_range]
  have htab_o := forall₂_zip_lookup ρ₂ A.borrowsMutTyped outVars outHVs hlen_ot hlen_out.symm hfor_o
  rw [wp_substMany_mkTupleExpr_vals
    (forall₂_map_pair A'.borrowsMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_o q)) Φ]
  iintro HΨ
  iexact HΨ

theorem wp_app_absPermClosure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (A : RegionAbs) (vals' : List Val) {f_old : HLLC.Val} {inHVs outHVs : List HLLC.Val}
    (hlook : ρ.lookup? (backVar A.absId) = some f_old)
    (hlen : inHVs.length = ({ A with vals := vals' } : RegionAbs).loansMutTyped.length)
    (hlen_out : outHVs.length = A.borrowsMutTyped.length)
    (happ : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.app (.val f_old) (.val (mkTupleVal
        (A.loansMutTyped.map (lookupLoanVal (({ A with vals := vals' } : RegionAbs).loansMutTyped.zip inHVs)))))) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal outHVs))))
    (Φ : Post GF) :
    let A' : RegionAbs := { A with vals := vals' }
    let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
    let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
    let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
    let argsForA := A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))
    let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))
    let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
    let tmpScratch := 1 + m' + n + 1
    let body := letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
    let out'_vals := A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip outHVs))
    HLLC.Iris.wpWith MSpecs E prog (.app (.val (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))))
      (.val (mkTupleVal inHVs))) Φ = iprop(|={E}=> Φ (.val (mkTupleVal out'_vals))) := by
  dsimp only
  rw [wpWith_app_val, subst_substMany_erase]
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let tmpScratch := 1 + m' + n + 1
  let ρ₀ := ρ.set (tmpVar 0) (mkTupleVal inHVs)
  have hvars_in : ∀ x ∈ inVars', ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  have hno := hasVar_tmpVar_ge_absPerm_inner A vals'
  have hlen_in : inVars'.length = inHVs.length := by dsimp [inVars', m', A']; rw [List.length_map, List.length_range, hlen]
  have hρ0 : ρ₀.lookup? (tmpVar 0) = some (mkTupleVal inHVs) := by simp [ρ₀]
  rw [wp_substMany_letTuple_bind, substMany_var_of_lookup?_some hρ0, wpWith_val, bindVal_val, fupd_wpWith,
    wp_substMany_letTuple_val hlen_in hvars_in (fun j hj => (hno j hj).2) Φ]
  let ρ₁ := setList ρ₀ (inVars'.zip inHVs)
  have hback : ρ₁.lookup? (backVar A.absId) = some f_old := by
    refine (lookup?_setList_of_not_mem _ _ (fun hm => by
      rcases List.mem_map.mp hm with ⟨⟨x, _⟩, hz, rfl⟩
      rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨i, _, hi⟩
      exact backVar_ne_tmpVar A.absId (1 + i) hi.symm)).trans ?_
    simpa [ρ₀, backVar_ne_tmpVar A.absId 0] using hlook
  have hfor_in : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) inVars' inHVs :=
    forall₂_lookup?_setList_of_nodup ρ₀ (nodup_map_tmpVar_range 1 m') hlen_in
  have hlen_lt : A'.loansMutTyped.length = inVars'.length := by dsimp [inVars', m']; rw [List.length_map, List.length_range]
  have htab_in := forall₂_zip_lookup ρ₁ A'.loansMutTyped inVars' inHVs hlen_lt hlen.symm hfor_in
  have harg_ev : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr (A.loansMutTyped.map
        (lookupLoanVarExpr (A'.loansMutTyped.zip inVars')))).substMany ρ₁) Ψ =
      iprop(|={E}=> Ψ (.val (mkTupleVal (A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip inHVs)))))) :=
    fun Ψ => wp_substMany_mkTupleExpr_vals
      (forall₂_map_pair A.loansMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_in q)) Ψ
  rw [wp_substMany_letTuple_bind, substMany_app, substMany_var_of_lookup?_some hback,
    wp_app_val_expr f_old harg_ev, happ, bindVal_val, fupd_wpWith]
  have hlen_o : outVars.length = outHVs.length := by dsimp [outVars, n]; rw [List.length_map, List.length_range, hlen_out]
  have hvars_o : ∀ x ∈ outVars, ∀ j, tmpScratch + inVars'.length ≤ j → x ≠ tmpVar j := by
    intro x hx j hj; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact mt tmpVar_inj.mp (by omega)
  rw [wp_substMany_letTuple_val hlen_o hvars_o (fun j hj => (hno j (by omega)).1) Φ]
  let ρ₂ := setList ρ₁ (outVars.zip outHVs)
  have hfor_o : List.Forall₂ (fun x hv => ρ₂.lookup? x = some hv) outVars outHVs :=
    forall₂_lookup?_setList_of_nodup ρ₁ (nodup_map_tmpVar_range (1 + m') n) hlen_o
  have hlen_ot : A.borrowsMutTyped.length = outVars.length := by dsimp [outVars, n]; rw [List.length_map, List.length_range]
  have htab_o := forall₂_zip_lookup ρ₂ A.borrowsMutTyped outVars outHVs hlen_ot hlen_out.symm hfor_o
  exact wp_substMany_mkTupleExpr_vals
    (forall₂_map_pair A'.borrowsMutTyped (fun q _ => wp_substMany_lookupLoanVarExpr htab_o q)) Φ

/-! ## 4. `initSymWrapHLLC`, `finalContHLLC`, and `SymEvalStmtHLLC` Branching `wp` Rules -/

private theorem wp_substMany_foldr_idBackClosures {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (absIds : List AbsId) (k : HLLC.Expr)
    (ρ : HLLCEnv) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((absIds.foldr (fun absId acc =>
          HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) k).substMany ρ)
        Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany (setList ρ (absIds.map fun absId =>
          (backVar absId, .lam (tmpVar 0) (.var (tmpVar 0)))))) Φ := by
  induction absIds generalizing ρ with
  | nil => rfl
  | cons absId rest ih =>
    rw [List.foldr_cons, wp_substMany_letIn_val]
    exact ih _

private theorem wp_substMany_foldr_bindValSyms {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (As : List RegionAbs)
    (pairs : List (LLBC.Var × Val)) (paramHVs : List HLLC.Val) (k : HLLC.Expr)
    {ρ : HLLCEnv}
    (hfor : List.Forall₂ (fun p hv =>
      ρ.lookup? (progVar p.1) = some hv ∧ ValLiveAgree (p.2.expandShrLoans As) hv hv) pairs paramHVs)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((pairs.foldr (fun (x, v_param) acc =>
          bindValSyms (v_param.expandShrLoans As) (.var (progVar x)) acc) k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany ((pairs.zip paramHVs).foldl (fun acc (p, hv) =>
          bindValSymsEnv (p.2.expandShrLoans As) hv acc) ρ)) Φ := by
  induction pairs generalizing paramHVs ρ with
  | nil => cases hfor; rfl
  | cons p rest ih =>
    cases hfor with
    | @cons _ hv _ hvs hp hrest =>
      rcases p with ⟨x, v_param⟩
      rcases hp with ⟨hlook, hagree⟩
      dsimp only [List.foldr_cons, List.zip_cons_cons, List.foldl_cons]
      have he : ∀ Ψ : Post GF,
          HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.var (progVar x)).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)) := by
        intro Ψ; rw [substMany_var_of_lookup?_some hlook, wpWith_val]
      have hno : ∀ σ ∈ (v_param.expandShrLoans As).allSyms,
          (HLLC.Expr.var (progVar x)).hasVar (symVar σ) = Bool.false :=
        fun σ _ => beq_false_of_ne (progVar_ne_symVar x σ)
      rw [wp_substMany_bindValSyms he hagree hno Φ]
      refine ih hvs (hrest.imp (fun {p' hv'} h' => ⟨?_, h'.2⟩))
      rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ (fun σ _ => progVar_ne_symVar p'.1 σ)]
      exact h'.1

theorem wp_substMany_initSymWrapHLLC {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (e_body : HLLC.Expr)
    {ρ : HLLCEnv} {paramHVs : List HLLC.Val}
    (hfor : List.Forall₂ (fun p hv =>
      ρ.lookup? (progVar p.1) = some hv ∧ ValLiveAgree (p.2.expandShrLoans As) hv hv)
      ((fd.params.map Prod.fst).zip paramVals) paramHVs)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((initSymWrapHLLC fd absIds paramVals As e_body).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e_body.substMany (setList
        ((((fd.params.map Prod.fst).zip paramVals).zip paramHVs).foldl (fun acc (p, hv) =>
          bindValSymsEnv (p.2.expandShrLoans As) hv acc) ρ)
        (absIds.map fun absId => (backVar absId, .lam (tmpVar 0) (.var (tmpVar 0)))))) Φ := by
  dsimp only [initSymWrapHLLC]
  rw [wp_substMany_foldr_bindValSyms As _ paramHVs _ hfor Φ]
  exact wp_substMany_foldr_idBackClosures absIds e_body _ Φ

private theorem wp_substMany_finalCont_ret {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (fd : FunDecl)
    {ρ : HLLCEnv} {hv_ret : HLLC.Val}
    (hret : if fd.retTy == .unit then hv_ret = .lit .unit
      else ρ.lookup? (progVar fd.retVar) = some hv_ret)
    (Φ : Post GF) :
    let e_ret := if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
      else HLLC.Expr.var (progVar fd.retVar)
    HLLC.Iris.wpWith MSpecs E prog (e_ret.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv_ret)) := by
  intro e_ret
  by_cases hunit : (fd.retTy == .unit) = true
  · simp only [e_ret, hunit, ↓reduceIte] at hret ⊢
    subst hret; rw [substMany_val, wpWith_val]
  · have huf : (fd.retTy == .unit) = Bool.false := Bool.eq_false_iff.mpr hunit
    simp only [e_ret, huf, Bool.false_eq_true, ↓reduceIte] at hret ⊢
    rw [substMany_var_of_lookup?_some hret, wpWith_val]

theorem wp_substMany_finalContHLLC_noPair {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (fd : FunDecl) (absIds : List AbsId)
    {ρ : HLLCEnv} {hv_ret : HLLC.Val}
    (hno : fd.hasMutSignature = Bool.false ∨ absIds = [])
    (hret : if fd.retTy == .unit then hv_ret = .lit .unit
      else ρ.lookup? (progVar fd.retVar) = some hv_ret)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((finalContHLLC fd absIds).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv_ret)) := by
  rcases hno with hf | hemp
  · simp only [finalContHLLC, hf, Bool.false_eq_true, ↓reduceIte]
    exact wp_substMany_finalCont_ret fd hret Φ
  · subst hemp
    by_cases hm : fd.hasMutSignature = true <;>
      simp only [finalContHLLC, hm, ↓reduceIte, Bool.false_eq_true, List.map_nil] <;>
      exact wp_substMany_finalCont_ret fd hret Φ

theorem wp_substMany_finalContHLLC_pair {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (fd : FunDecl) (absIds : List AbsId)
    {ρ : HLLCEnv} {hv_ret : HLLC.Val} {backHVs : List HLLC.Val}
    (hmut : fd.hasMutSignature = true)
    (hne : absIds ≠ [])
    (hret : if fd.retTy == .unit then hv_ret = .lit .unit
      else ρ.lookup? (progVar fd.retVar) = some hv_ret)
    (hbacks : List.Forall₂ (fun id hv => ρ.lookup? (backVar id) = some hv) absIds backHVs)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((finalContHLLC fd absIds).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (.pair hv_ret (mkTupleVal backHVs)))) := by
  cases absIds with
  | nil => exact absurd rfl hne
  | cons id₀ rest =>
    simp only [finalContHLLC, hmut, ↓reduceIte, List.map_cons]
    rw [substMany_pair, wpWith_pair, wp_substMany_finalCont_ret fd hret]
    have hmk : ∀ Ψ : Post GF,
        HLLC.Iris.wpWith MSpecs E prog
          ((mkTupleExpr (HLLC.Expr.var (backVar id₀) ::
            rest.map fun id => HLLC.Expr.var (backVar id))).substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (mkTupleVal backHVs))) := fun Ψ => by
      change HLLC.Iris.wpWith MSpecs E prog ((mkTupleExpr ((id₀ :: rest).map fun id => HLLC.Expr.var (backVar id))).substMany ρ) Ψ = _
      exact wp_substMany_mkTupleExpr_vals (by
        have hgo : ∀ {xs : List AbsId} {ys : List HLLC.Val},
            List.Forall₂ (fun id hv => ρ.lookup? (backVar id) = some hv) xs ys →
            List.Forall₂ (fun e hv => ∀ Ψ' : Post GF,
              HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ' = iprop(|={E}=> Ψ' (.val hv)))
              (xs.map fun id => HLLC.Expr.var (backVar id)) ys := by
          intro xs ys h; induction h with
          | nil => exact .nil
          | @cons _ _ _ _ hab _ ih =>
            exact .cons (fun Ψ' => by rw [substMany_var_of_lookup?_some hab, wpWith_val]) ih
        exact hgo hbacks) Ψ
    simp only [bindVal_val, hmk, fupd_idem_eq]

theorem wp_substMany_finalContHLLC {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (fd : FunDecl) (absIds : List AbsId)
    {ρ : HLLCEnv} {hv_ret : HLLC.Val} {backHVs : List HLLC.Val}
    (hret : if fd.retTy == .unit then hv_ret = .lit .unit
      else ρ.lookup? (progVar fd.retVar) = some hv_ret)
    (hbacks : List.Forall₂ (fun id hv => ρ.lookup? (backVar id) = some hv) absIds backHVs)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((finalContHLLC fd absIds).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (if fd.hasMutSignature && !absIds.isEmpty
        then .pair hv_ret (mkTupleVal backHVs) else hv_ret))) := by
  by_cases hm : fd.hasMutSignature = true
  · cases absIds with
    | nil =>
      simp only [hm, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact wp_substMany_finalContHLLC_noPair fd [] (Or.inr rfl) hret Φ
    | cons id₀ rest =>
      simp only [hm, List.isEmpty_cons, Bool.not_false, Bool.and_true, ↓reduceIte]
      exact wp_substMany_finalContHLLC_pair fd (id₀ :: rest) hm (List.cons_ne_nil _ _) hret hbacks Φ
  · have hmf : fd.hasMutSignature = Bool.false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact wp_substMany_finalContHLLC_noPair fd absIds (Or.inl hmf) hret Φ

theorem wp_substMany_ite_bool {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (ec et ee : HLLC.Expr) (b : Bool)
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (ec.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.lit (.bool b)))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.ite ec et ee).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((if b then et else ee).substMany ρ) Φ := by
  rw [substMany_ite, wpWith_ite, he]
  cases b <;> simp [bindVal_val, fupd_wpWith]

theorem wp_substMany_ite_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (ec et ee : HLLC.Expr)
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (ec.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.lit (.bool true)))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.ite ec et ee).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (et.substMany ρ) Φ :=
  wp_substMany_ite_bool ec et ee true he Φ

theorem wp_substMany_ite_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (ec et ee : HLLC.Expr)
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (ec.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.lit (.bool false)))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.ite ec et ee).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (ee.substMany ρ) Φ :=
  wp_substMany_ite_bool ec et ee false he Φ

theorem wp_substMany_ite_translateOperand_bool {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (Ω : State) (op : Operand) (et ee : HLLC.Expr) (b : Bool)
    (hop : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.lit (.bool b)))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.ite (translateOperand Ω op) et ee).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((if b then et else ee).substMany ρ) Φ :=
  wp_substMany_ite_bool (translateOperand Ω op) et ee b hop Φ

theorem wp_substMany_matchSum_inl {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (e : HLLC.Expr) (x₀ : LLBC.Var) (e₀ : HLLC.Expr) (x₁ : LLBC.Var) (e₁ : HLLC.Expr)
    {hv₀ : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.inl hv₀))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₀.substMany (ρ.set x₀ hv₀)) Φ := by
  rw [substMany_matchSum, wpWith_matchSum, he]
  simp [bindVal_val, fupd_wpWith, subst_substMany_erase]

theorem wp_substMany_matchSum_inr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (e : HLLC.Expr) (x₀ : LLBC.Var) (e₀ : HLLC.Expr) (x₁ : LLBC.Var) (e₁ : HLLC.Expr)
    {hv₁ : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.inr hv₁))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.matchSum e x₀ e₀ x₁ e₁).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₁.substMany (ρ.set x₁ hv₁)) Φ := by
  rw [substMany_matchSum, wpWith_matchSum, he]
  simp [bindVal_val, fupd_wpWith, subst_substMany_erase]

theorem wp_substMany_matchSum_translatePlace_inl {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (Ω : State) (p : Place) (σ₀ σ₁ : SymId) (e₀ e₁ : HLLC.Expr) {hv₀ : HLLC.Val}
    (hp : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.inl hv₀))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((HLLC.Expr.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₀.substMany (ρ.set (symVar σ₀) hv₀)) Φ :=
  wp_substMany_matchSum_inl (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁ hp Φ

theorem wp_substMany_matchSum_translatePlace_inr {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv}
    (Ω : State) (p : Place) (σ₀ σ₁ : SymId) (e₀ e₁ : HLLC.Expr) {hv₁ : HLLC.Val}
    (hp : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.inr hv₁))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((HLLC.Expr.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (e₁.substMany (ρ.set (symVar σ₁) hv₁)) Φ :=
  wp_substMany_matchSum_inr (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁ hp Φ

end LeanDev.LLBCSharp.IrisWP
