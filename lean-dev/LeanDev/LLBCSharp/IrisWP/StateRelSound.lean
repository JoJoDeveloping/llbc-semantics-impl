import LeanDev.LLBCSharp.IrisWP.ReorgSound

/-!
# `StateRelHLLC` Soundness (`StateRelSound`)

Bridges `StateRelHLLC` state refinement steps (`Ω_l ≤ Ω_r`, `k_l ↦ k_r`) to Iris soundness
over `ReorgWF` + `OwnStateFrame` and `HLLC.Iris.wp`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

theorem valHasNoLoanShr_of_forall_not_containsLoanShr {v : LLBCSharp.Val}
    (h : ∀ ℓ, v.containsLoanShr ℓ = Bool.false) : valHasNoLoanShr v = Bool.true := by
  induction v with
  | loanShr ℓ₀ w _ => have := h ℓ₀; simp [LLBCSharp.Val.containsLoanShr] at this
  | pair a b iha ihb =>
    simp only [valHasNoLoanShr, Bool.and_eq_true]
    exact ⟨iha fun ℓ => by have := h ℓ; simp_all [LLBCSharp.Val.containsLoanShr],
      ihb fun ℓ => by have := h ℓ; simp_all [LLBCSharp.Val.containsLoanShr]⟩
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [valHasNoLoanShr]
    exact ih fun ℓ => by have := h ℓ; simp_all [LLBCSharp.Val.containsLoanShr]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

private theorem NestedShrTriple.middle {pre suf mid mid' : List LLBCSharp.Val}
    (h : ∀ z ∈ mid', ∃ y ∈ mid, ∀ ℓs p ℓ, valShrTriples z ℓs p ℓ → valShrTriples y ℓs p ℓ) :
    ∀ ℓs p ℓ, NestedShrTriple (pre ++ mid' ++ suf) ℓs p ℓ → NestedShrTriple (pre ++ mid ++ suf) ℓs p ℓ := by
  rintro ℓs p ℓ ⟨z, hz, hT⟩
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hz), hT⟩
    · obtain ⟨y, hy, hle⟩ := h z hz
      exact ⟨y, List.mem_append_left _ (List.mem_append_right _ hy), hle _ _ _ hT⟩
  · exact ⟨z, List.mem_append_right _ hz, hT⟩

/-! ## Section 1: Pure `tmpVar` Freshness (`StateRelHLLC.hasVar_tmpVar_false`) -/

section TmpVarFreshness

private theorem lookupLoanVarExpr_hasVar_tmpVar_false
    (table : List ((Loan × HLLC.Ty) × Var)) (p : Loan × HLLC.Ty) (j : Nat)
    (ht : ∀ q ∈ table, q.2 ≠ tmpVar j) :
    (lookupLoanVarExpr table p).hasVar (tmpVar j) = Bool.false := by
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [lookupLoanVarExpr, lookupLoanExpr, List.map, List.findSome?]
    cases h : (hd.1 == p)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => ht q (.tail _ hq))
    · simp only [↓reduceIte, HLLC.Expr.hasVar]
      exact beq_false_of_ne (ht hd (.head _))

private theorem reconstructBorrowedVal_hasVar_tmpVar_false
    (v : Val) (e_u : HLLC.Expr) (table : List ((Loan × HLLC.Ty) × Var)) (j : Nat)
    (hj : 1 ≤ j) (he_u : e_u.hasVar (tmpVar j) = Bool.false)
    (ht : ∀ q ∈ table, q.2 ≠ tmpVar j) :
    (reconstructBorrowedVal v e_u table).hasVar (tmpVar j) = Bool.false := by
  induction v generalizing e_u with
  | loanMut ℓ τ =>
    exact lookupLoanVarExpr_hasVar_tmpVar_false table (ℓ, eraseTySharp τ) j ht
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [reconstructBorrowedVal]
    split
    · exact he_u
    · simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff]
      exact ⟨ih₀ (.fst e_u) (by simpa [HLLC.Expr.hasVar] using he_u),
        ih₁ (.snd e_u) (by simpa [HLLC.Expr.hasVar] using he_u)⟩
  | left v' _ ih =>
    dsimp only [reconstructBorrowedVal]
    split
    · exact he_u
    · have hne0 : tmpVar 0 ≠ tmpVar j := fun h => by
        have := tmpVar_inj.mp h; omega
      simp only [HLLC.Expr.hasVar]
      refine ih _ ?_
      simp [HLLC.Expr.hasVar, he_u, hne0]
  | right v' _ ih =>
    dsimp only [reconstructBorrowedVal]
    split
    · exact he_u
    · have hne0 : tmpVar 0 ≠ tmpVar j := fun h => by
        have := tmpVar_inj.mp h; omega
      simp only [HLLC.Expr.hasVar]
      refine ih _ ?_
      simp [HLLC.Expr.hasVar, he_u, hne0]
  | borrowMut _ v' ih | loanShr _ v' ih => exact ih e_u he_u
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => exact he_u

private theorem extractBorrowsMutExprs_hasVar_tmpVar_false
    (v : Val) (e_u : HLLC.Expr) (table : List ((Loan × HLLC.Ty) × Var)) (j : Nat)
    (hj : 1 ≤ j) (he_u : e_u.hasVar (tmpVar j) = Bool.false)
    (ht : ∀ q ∈ table, q.2 ≠ tmpVar j) :
    ∀ e ∈ extractBorrowsMutExprs v e_u table, e.hasVar (tmpVar j) = Bool.false := by
  induction v generalizing e_u with
  | borrowMut _ w =>
    intro e he
    simp only [extractBorrowsMutExprs, List.mem_singleton] at he
    subst he
    exact reconstructBorrowedVal_hasVar_tmpVar_false w e_u table j hj he_u ht
  | pair v₀ v₁ ih₀ ih₁ =>
    intro e he
    simp only [extractBorrowsMutExprs, List.mem_append] at he
    rcases he with h₀ | h₁
    · exact ih₀ (.fst e_u) (by simpa [HLLC.Expr.hasVar] using he_u) e h₀
    · exact ih₁ (.snd e_u) (by simpa [HLLC.Expr.hasVar] using he_u) e h₁
  | left v' _ ih | right v' _ ih =>
    intro e he
    have hne0 : tmpVar 0 ≠ tmpVar j := fun h => by have := tmpVar_inj.mp h; omega
    dsimp only [extractBorrowsMutExprs] at he
    refine ih _ ?_ e he
    simp [HLLC.Expr.hasVar, he_u, hne0]
  | loanShr _ v' ih => exact ih e_u he_u
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    intro e he; simp [extractBorrowsMutExprs] at he

private theorem letTuple_loanVars_lam_hasVar_tmpVar_false
    (idx q : Nat) (outExpr : HLLC.Expr) (j : Nat)
    (hout_ge : ∀ k, idx + 1 + q ≤ k → outExpr.hasVar (tmpVar k) = Bool.false)
    (hout_mem : j ≠ idx →
      tmpVar j ∉ (List.range q).map (fun i => tmpVar (idx + 1 + i)) →
      outExpr.hasVar (tmpVar j) = Bool.false) :
    (HLLC.Expr.lam (tmpVar idx)
      (letTuple ((List.range q).map (fun i => tmpVar (idx + 1 + i)))
        (.var (tmpVar idx)) outExpr (idx + 1 + q))).hasVar (tmpVar j) = Bool.false := by
  cases h : (HLLC.Expr.lam (tmpVar idx)
      (letTuple ((List.range q).map (fun i => tmpVar (idx + 1 + i)))
        (.var (tmpVar idx)) outExpr (idx + 1 + q))).hasVar (tmpVar j) with
  | false => rfl
  | true =>
    simp only [HLLC.Expr.hasVar, bne_iff_ne, Bool.and_eq_true] at h
    rcases h with ⟨hne, hbody⟩
    have hxs : ∀ x ∈ (List.range q).map (fun i => tmpVar (idx + 1 + i)),
        ∀ k, idx + 1 + q ≤ k → x ≠ tmpVar k := by
      intro x hx k hk heq
      rw [List.mem_map] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have := tmpVar_inj.mp heq; omega
    rcases letTuple_hasVar_imp _ (.var (tmpVar idx)) outExpr (idx + 1 + q)
        hbody hxs hout_ge with hpar | ⟨ho, hnot⟩
    · simp only [HLLC.Expr.hasVar, beq_iff_eq] at hpar
      exact False.elim (hne (by rw [hpar]))
    · rw [hout_mem (fun heq => hne (by rw [heq])) hnot] at ho
      cases ho

private theorem loanVars_table_ne_ge (loans : List (Loan × HLLC.Ty)) (idx k : Nat)
    (hk : idx + 1 + loans.length ≤ k) :
    ∀ p ∈ loans.zip ((List.range loans.length).map (fun i => tmpVar (idx + 1 + i))),
      p.2 ≠ tmpVar k := by
  intro p hp heq
  have hmem := List.of_mem_zip hp
  rw [List.mem_map] at hmem
  rcases hmem.2 with ⟨i, hi, hpeq⟩
  rw [List.mem_range] at hi
  have := tmpVar_inj.mp (hpeq.trans heq); omega

private theorem loanVars_table_ne_of_not_mem (loans : List (Loan × HLLC.Ty)) (idx j : Nat)
    (hnot : tmpVar j ∉ (List.range loans.length).map (fun i => tmpVar (idx + 1 + i))) :
    ∀ p ∈ loans.zip ((List.range loans.length).map (fun i => tmpVar (idx + 1 + i))),
      p.2 ≠ tmpVar j := by
  intro p hp heq
  exact hnot (heq ▸ (List.of_mem_zip hp).2)

private theorem toAbsHLLC_hasVar_tmpVar_false
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {k k_out : HLLC.Expr} {idx : Nat}
    (htr : ToAbsHLLC e_u v As k idx k_out) :
    ∀ {j : Nat}, (idx = 0 ∨ 1 ≤ j) →
      (∀ m, idx ≤ m → e_u.hasVar (tmpVar m) = Bool.false) →
      e_u.hasVar (tmpVar j) = Bool.false →
      k.hasVar (tmpVar j) = Bool.false →
      k_out.hasVar (tmpVar j) = Bool.false := by
  induction htr with
  | empty _ => intro j _ _ _ hk; exact hk
  | plain absId _ _ | sharedBorrow absId _ _ _ | mutLoan absId _ _ _ =>
    intro j _ _ _ hk
    simp [HLLC.Expr.hasVar, hk]
  | @sumLeft e_u' v' τ₁ As' k' k_out' idx' _ ih =>
    intro j hj _ he_u hk
    have hmatch : (e_u'.matchSum (tmpVar (idx' + 1)) (.var (tmpVar (idx' + 1)))
        (tmpVar (idx' + 1)) .panic).hasVar (tmpVar j) = Bool.false := by
      simp only [HLLC.Expr.hasVar, he_u, Bool.false_or]
      by_cases h1 : tmpVar j = tmpVar (idx' + 1)
      · simp [h1]
      · simp [Ne.symm h1]
    have he_ge' : ∀ m, idx' + 2 ≤ m → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar m) = Bool.false :=
      fun m hm => by simp [HLLC.Expr.hasVar, show tmpVar idx' ≠ tmpVar m by intro h; have := tmpVar_inj.mp h; omega]
    by_cases h0 : j = idx'
    · subst h0
      have hne : (tmpVar j != tmpVar j && k_out'.hasVar (tmpVar j)) = Bool.false := by simp
      exact Bool.or_eq_false_iff.mpr ⟨hmatch, hne⟩
    · have hj1 : 1 ≤ j := hj.elim (fun h => by subst h; omega) id
      have he' : (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false := by
        simp [HLLC.Expr.hasVar, mt tmpVar_inj.mp (Ne.symm h0)]
      have hne : (tmpVar idx' != tmpVar j && k_out'.hasVar (tmpVar j)) = Bool.false := by
        simp [ih (Or.inr hj1) he_ge' he' hk]
      exact Bool.or_eq_false_iff.mpr ⟨hmatch, hne⟩
  | @sumRight e_u' v' τ₀ As' k' k_out' idx' _ ih =>
    intro j hj _ he_u hk
    have hmatch : (e_u'.matchSum (tmpVar (idx' + 1)) .panic
        (tmpVar (idx' + 1)) (.var (tmpVar (idx' + 1)))).hasVar (tmpVar j) = Bool.false := by
      simp only [HLLC.Expr.hasVar, he_u, Bool.false_or]
      by_cases h1 : tmpVar j = tmpVar (idx' + 1)
      · simp [h1]
      · simp [Ne.symm h1]
    have he_ge' : ∀ m, idx' + 2 ≤ m → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar m) = Bool.false :=
      fun m hm => by simp [HLLC.Expr.hasVar, show tmpVar idx' ≠ tmpVar m by intro h; have := tmpVar_inj.mp h; omega]
    by_cases h0 : j = idx'
    · subst h0
      have hne : (tmpVar j != tmpVar j && k_out'.hasVar (tmpVar j)) = Bool.false := by simp
      exact Bool.or_eq_false_iff.mpr ⟨hmatch, hne⟩
    · have hj1 : 1 ≤ j := hj.elim (fun h => by subst h; omega) id
      have he' : (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false := by
        simp [HLLC.Expr.hasVar, mt tmpVar_inj.mp (Ne.symm h0)]
      have hne : (tmpVar idx' != tmpVar j && k_out'.hasVar (tmpVar j)) = Bool.false := by
        simp [ih (Or.inr hj1) he_ge' he' hk]
      exact Bool.or_eq_false_iff.mpr ⟨hmatch, hne⟩
  | @pair e_u' v_l v_r As_l As_r k' k_r k_out' idx' _ _ _ ihl ihr =>
    intro j hj _ he_u hk
    by_cases h0 : j = idx'
    · subst h0; simp [HLLC.Expr.hasVar, he_u]
    · by_cases h1 : j = idx' + 1
      · subst h1; simp [HLLC.Expr.hasVar, he_u]
      · have hj1 : 1 ≤ j := hj.elim (fun h => by subst h; omega) id
        have he_l : (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false := by
          simp [HLLC.Expr.hasVar, mt tmpVar_inj.mp (Ne.symm h0)]
        have he_r : (HLLC.Expr.var (tmpVar (idx' + 1))).hasVar (tmpVar j) = Bool.false := by
          simp [HLLC.Expr.hasVar, mt tmpVar_inj.mp (Ne.symm h1)]
        have hgel : ∀ m, idx' + 2 ≤ m → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar m) = Bool.false :=
          fun m hm => by simp [HLLC.Expr.hasVar, show tmpVar idx' ≠ tmpVar m by intro h; have := tmpVar_inj.mp h; omega]
        have hger : ∀ m, idx' + 2 ≤ m → (HLLC.Expr.var (tmpVar (idx' + 1))).hasVar (tmpVar m) = Bool.false :=
          fun m hm => by simp [HLLC.Expr.hasVar, show tmpVar (idx' + 1) ≠ tmpVar m by intro h; have := tmpVar_inj.mp h; omega]
        simp [HLLC.Expr.hasVar, he_u, ihl (Or.inr hj1) hgel he_l (ihr (Or.inr hj1) hger he_r hk)]
  | @sharedLoan e_u' absId regions ℓ v k' idx' =>
    intro j hj he_ge he_u hk
    dsimp only [synthesizeToAbsSharedLoan]
    have hlam := letTuple_loanVars_lam_hasVar_tmpVar_false idx' v.activeLoansMutTyped.length _ j
      (fun m hm => hasVar_mkTupleExpr_false _ (tmpVar m) fun e he =>
        extractBorrowsMutExprs_hasVar_tmpVar_false v e_u' _ m (by omega)
          (he_ge m (by omega)) (loanVars_table_ne_ge _ idx' m hm) e he)
      (fun hne hnot =>
        have hj1 : 1 ≤ j := hj.elim (fun h => by subst h; omega) id
        hasVar_mkTupleExpr_false _ (tmpVar j) fun e he =>
          extractBorrowsMutExprs_hasVar_tmpVar_false v e_u' _ j hj1
            he_u (loanVars_table_ne_of_not_mem _ idx' j hnot) e he)
    have hne : (backVar absId != tmpVar j && k'.hasVar (tmpVar j)) = Bool.false := by simp [hk]
    exact Bool.or_eq_false_iff.mpr ⟨hlam, hne⟩
  | @mutBorrow e_u' ℓ v As' absId regions τ k' idx' _ _ _ _ _ =>
    intro j hj he_ge he_u hk
    dsimp only [synthesizeToAbsMutBorrow]
    have hlam := letTuple_loanVars_lam_hasVar_tmpVar_false idx'
      ((As'.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length _ j
      (fun m hm => reconstructBorrowedVal_hasVar_tmpVar_false v e_u' _ m (by omega)
        (he_ge m (by omega)) (loanVars_table_ne_ge _ idx' m hm))
      (fun hne hnot =>
        have hj1 : 1 ≤ j := hj.elim (fun h => by subst h; omega) id
        reconstructBorrowedVal_hasVar_tmpVar_false v e_u' _ j hj1
          he_u (loanVars_table_ne_of_not_mem _ idx' j hnot))
    have hne : (backVar absId != tmpVar j && k'.hasVar (tmpVar j)) = Bool.false := by simp [hk]
    exact Bool.or_eq_false_iff.mpr ⟨hlam, hne⟩

private theorem letTuple_hasVar_false_of_not_mem
    (xs : List LLBC.Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) {z : LLBC.Var}
    (hxs : ∀ x ∈ xs, ∀ k, tmpBase ≤ k → x ≠ tmpVar k)
    (hge : ∀ k, tmpBase ≤ k → body.hasVar (tmpVar k) = Bool.false)
    (he : e_tup.hasVar z = Bool.false)
    (hb : z ∉ xs → body.hasVar z = Bool.false) :
    (letTuple xs e_tup body tmpBase).hasVar z = Bool.false := by
  cases h : (letTuple xs e_tup body tmpBase).hasVar z with
  | false => rfl
  | true =>
    rcases letTuple_hasVar_imp xs e_tup body tmpBase h hxs hge with he' | ⟨hb', hnot⟩
    · rw [he] at he'; cases he'
    · rw [hb hnot] at hb'; cases hb'

private theorem range_tmpVar_ne_ge (base n k : Nat) (hk : base + n ≤ k) :
    ∀ x ∈ (List.range n).map (fun i => tmpVar (base + i)), x ≠ tmpVar k := by
  intro x hx heq
  rw [List.mem_map] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  have := tmpVar_inj.mp heq; omega

private theorem zip_range_tmpVar_ne_ge (base n : Nat) (loans : List (Loan × HLLC.Ty))
    (k : Nat) (hk : base + n ≤ k) :
    ∀ p ∈ loans.zip ((List.range n).map (fun i => tmpVar (base + i))), p.2 ≠ tmpVar k :=
  fun _ hp => range_tmpVar_ne_ge base n k hk _ (List.of_mem_zip hp).2

private theorem mkTuple_lookup_hasVar_tmpVar_false
    (table : List ((Loan × HLLC.Ty) × Var)) (qs : List (Loan × HLLC.Ty)) (j : Nat)
    (ht : ∀ q ∈ table, q.2 ≠ tmpVar j) :
    (mkTupleExpr (qs.map (lookupLoanVarExpr table))).hasVar (tmpVar j) = Bool.false := by
  refine hasVar_mkTupleExpr_false _ (tmpVar j) fun e he => ?_
  rw [List.mem_map] at he
  rcases he with ⟨p, _, rfl⟩
  exact lookupLoanVarExpr_hasVar_tmpVar_false table p j ht

private theorem synthesizeMergeAbsCont_hasVar_tmpVar_false_pos
    (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) {j : Nat} (hj : 1 ≤ j)
    (hk : k.hasVar (tmpVar j) = Bool.false) :
    (synthesizeMergeAbsCont A₀ A₁ A k).hasVar (tmpVar j) = Bool.false := by
  dsimp only [synthesizeMergeAbsCont]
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
  let call₁ := (HLLC.Expr.var (backVar A₁.absId)).app (mkTupleExpr argsFor₁)
  let call₀ := (HLLC.Expr.var (backVar A₀.absId)).app (mkTupleExpr argsFor₀)
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  have hm_ge : ∀ z, tmpScratch ≤ z →
      (mkTupleExpr mergedOutExprs).hasVar (tmpVar z) = Bool.false := by
    intro z hz
    refine mkTuple_lookup_hasVar_tmpVar_false _ _ z fun q hq => ?_
    rcases List.mem_append.mp hq with h0 | h1
    · exact zip_range_tmpVar_ne_ge (1 + m + n₁) n₀ A₀.borrowsMutTyped z (by omega) q h0
    · exact zip_range_tmpVar_ne_ge (1 + m) n₁ A₁.borrowsMutTyped z (by omega) q h1
  let e_o0 := letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
    (tmpScratch + inVars.length + outVars₁.length)
  have ho0_ge : ∀ z, tmpScratch ≤ z → e_o0.hasVar (tmpVar z) = Bool.false := by
    intro z hz
    refine letTuple_hasVar_false_of_not_mem _ _ _ _
      (fun x hx k' hk' => range_tmpVar_ne_ge (1 + m + n₁) n₀ k' (by omega) x hx)
      (fun k' hk' => hm_ge k' (by omega)) ?_ (fun _ => hm_ge z (by omega))
    simp only [call₀, HLLC.Expr.hasVar]
    refine mkTuple_lookup_hasVar_tmpVar_false _ _ z fun q hq => ?_
    rcases List.mem_append.mp hq with h1 | hin
    · exact zip_range_tmpVar_ne_ge (1 + m) n₁ A₁.borrowsMutTyped z (by omega) q h1
    · exact zip_range_tmpVar_ne_ge 1 m A.loansMutTyped z (by omega) q hin
  have hbody : (letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁ e_o0 (tmpScratch + inVars.length)) tmpScratch).hasVar (tmpVar j) =
      Bool.false := by
    refine letTuple_hasVar_false_of_not_mem _ _ _ _
      (fun x hx k' hk' => range_tmpVar_ne_ge 1 m k' (by omega) x hx)
      (fun k' hk' => letTuple_hasVar_false_of_not_mem _ _ _ _
        (fun x hx k'' hk'' => range_tmpVar_ne_ge (1 + m) n₁ k'' (by omega) x hx)
        (fun k'' hk'' => ho0_ge k'' (by omega)) ?_ (fun _ => ho0_ge k' hk'))
      (by simp [HLLC.Expr.hasVar, show tmpVar 0 ≠ tmpVar j by intro h; have := tmpVar_inj.mp h; omega])
      (fun hnot_in => letTuple_hasVar_false_of_not_mem _ _ _ _
        (fun x hx k' hk' => range_tmpVar_ne_ge (1 + m) n₁ k' (by omega) x hx)
        (fun k' hk' => ho0_ge k' (by omega)) ?_ (fun hnot_o1 =>
          letTuple_hasVar_false_of_not_mem _ _ _ _
            (fun x hx k' hk' => range_tmpVar_ne_ge (1 + m + n₁) n₀ k' (by omega) x hx)
            (fun k' hk' => hm_ge k' (by omega)) ?_ (fun hnot_o0 =>
              mkTuple_lookup_hasVar_tmpVar_false _ _ j fun q hq => by
                rcases List.mem_append.mp hq with h0 | h1
                · exact fun heq => hnot_o0 (heq ▸ (List.of_mem_zip h0).2)
                · exact fun heq => hnot_o1 (heq ▸ (List.of_mem_zip h1).2))))
    · simp only [call₁, HLLC.Expr.hasVar]
      exact mkTuple_lookup_hasVar_tmpVar_false _ _ k' (zip_range_tmpVar_ne_ge 1 m A.loansMutTyped k' (by omega))
    · simp only [call₁, HLLC.Expr.hasVar]
      exact mkTuple_lookup_hasVar_tmpVar_false _ _ j fun q hq heq => hnot_in (heq ▸ (List.of_mem_zip hq).2)
    · simp only [call₀, HLLC.Expr.hasVar]
      refine mkTuple_lookup_hasVar_tmpVar_false _ _ j fun q hq => ?_
      rcases List.mem_append.mp hq with h1 | hin
      · exact fun heq => hnot_o1 (heq ▸ (List.of_mem_zip h1).2)
      · exact fun heq => hnot_in (heq ▸ (List.of_mem_zip hin).2)
  have hlam : (HLLC.Expr.lam (tmpVar 0) (letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁ e_o0 (tmpScratch + inVars.length)) tmpScratch)).hasVar (tmpVar j) =
      Bool.false := by
    simp [HLLC.Expr.hasVar, hbody]
  exact Bool.or_eq_false_iff.mpr ⟨hlam, by simp [hk]⟩

private theorem synthesizeMergeAbsCont_hasVar_tmpVar_false
    (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) {j : Nat}
    (hk : k.hasVar (tmpVar j) = Bool.false) :
    (synthesizeMergeAbsCont A₀ A₁ A k).hasVar (tmpVar j) = Bool.false := by
  by_cases hj0 : j = 0
  · subst hj0; simp [synthesizeMergeAbsCont, HLLC.Expr.hasVar, hk]
  · exact synthesizeMergeAbsCont_hasVar_tmpVar_false_pos A₀ A₁ A k (Nat.pos_of_ne_zero hj0) hk

private theorem synthesizeAbsPermCont_hasVar_tmpVar_false_pos
    (A : RegionAbs) (vals' : List Val) (k : HLLC.Expr) {j : Nat} (hj : 1 ≤ j)
    (hk : k.hasVar (tmpVar j) = Bool.false) :
    (synthesizeAbsPermCont A vals' k).hasVar (tmpVar j) = Bool.false := by
  dsimp only [synthesizeAbsPermCont]
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length
  let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'
  let outTable := A.borrowsMutTyped.zip outVars
  let argsForA := A.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let callA := (HLLC.Expr.var (backVar A.absId)).app (mkTupleExpr argsForA)
  let tmpScratch := 1 + m' + n + 1
  have hm_ge : ∀ z, tmpScratch ≤ z →
      (mkTupleExpr outExprs').hasVar (tmpVar z) = Bool.false :=
    fun z hz => mkTuple_lookup_hasVar_tmpVar_false _ _ z (zip_range_tmpVar_ne_ge (1 + m') n A.borrowsMutTyped z (by omega))
  have hbody : (letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch).hasVar
        (tmpVar j) = Bool.false := by
    refine letTuple_hasVar_false_of_not_mem _ _ _ _
      (fun x hx k' hk' => range_tmpVar_ne_ge 1 m' k' (by omega) x hx)
      (fun k' hk' => letTuple_hasVar_false_of_not_mem _ _ _ _
        (fun x hx k'' hk'' => range_tmpVar_ne_ge (1 + m') n k'' (by omega) x hx)
        (fun k'' hk'' => hm_ge k'' (by omega)) ?_ (fun _ => hm_ge k' hk'))
      (by simp [HLLC.Expr.hasVar, show tmpVar 0 ≠ tmpVar j by intro h; have := tmpVar_inj.mp h; omega])
      (fun hnot_in => letTuple_hasVar_false_of_not_mem _ _ _ _
        (fun x hx k' hk' => range_tmpVar_ne_ge (1 + m') n k' (by omega) x hx)
        (fun k' hk' => hm_ge k' (by omega)) ?_ (fun hnot_out =>
          mkTuple_lookup_hasVar_tmpVar_false _ _ j fun q hq heq => hnot_out (heq ▸ (List.of_mem_zip hq).2)))
    · simp only [callA, HLLC.Expr.hasVar]
      exact mkTuple_lookup_hasVar_tmpVar_false _ _ k' (zip_range_tmpVar_ne_ge 1 m' A'.loansMutTyped k' (by omega))
    · simp only [callA, HLLC.Expr.hasVar]
      exact mkTuple_lookup_hasVar_tmpVar_false _ _ j fun q hq heq => hnot_in (heq ▸ (List.of_mem_zip hq).2)
  have hlam : (HLLC.Expr.lam (tmpVar 0) (letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch)).hasVar
        (tmpVar j) = Bool.false := by
    simp [HLLC.Expr.hasVar, hbody]
  exact Bool.or_eq_false_iff.mpr ⟨hlam, by simp [hk]⟩

private theorem synthesizeAbsPermCont_hasVar_tmpVar_false
    (A : RegionAbs) (vals' : List Val) (k : HLLC.Expr) {j : Nat}
    (hk : k.hasVar (tmpVar j) = Bool.false) :
    (synthesizeAbsPermCont A vals' k).hasVar (tmpVar j) = Bool.false := by
  by_cases hj0 : j = 0
  · subst hj0; simp [synthesizeAbsPermCont, HLLC.Expr.hasVar, hk]
  · exact synthesizeAbsPermCont_hasVar_tmpVar_false_pos A vals' k (Nat.pos_of_ne_zero hj0) hk

private theorem holeOrValToExprHLLC_hasVar_tmpVar_false
    {Ω : State} {h : Hole} {v : Val} {e_v : HLLC.Expr}
    (he : HoleOrValToExprHLLC Ω h v e_v) (j : Nat) :
    e_v.hasVar (tmpVar j) = Bool.false := by
  cases he with
  | someHole hsome => exact hasVar_tmpVar_holeToExprStateHLLC_false hsome j
  | noneHole _ htr => exact TranslateValHLLC.hasVar_tmpVar_false htr j

private theorem defaultHLLCVal_hasVar_false (τ : Ty) (x : Var) :
    (HLLC.Expr.val (defaultHLLCVal τ)).hasVar x = Bool.false := by
  induction τ <;> simp [HLLC.Expr.hasVar, *]

theorem StateRelHLLC.hasVar_tmpVar_false {Ω_l Ω_r : State} {k_r k_l : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) :
    (∀ j, k_r.hasVar (tmpVar j) = Bool.false) →
    ∀ j, k_l.hasVar (tmpVar j) = Bool.false := by
  induction hrel with
  | refl => exact fun hk => hk
  | trans _ _ ih₁ ih₂ => exact fun hk => ih₁ (ih₂ hk)
  | toSymbolic _ _ _ _ he | moveValue _ _ _ _ _ _ he
  | reborrowMutBorrow _ _ _ _ he | freshSharedBorrow _ _ he =>
    intro hk j; simp [HLLC.Expr.hasVar, holeOrValToExprHLLC_hasVar_tmpVar_false he j, hk j]
  | freshMutLoan _ _ _ _ he =>
    intro hk j
    simp only [HLLC.Expr.hasVar, holeOrValToExprHLLC_hasVar_tmpVar_false he j, Bool.false_or]
    split
    · split <;> simp [HLLC.Expr.hasVar, hk j]
    · simp [hk j]
  | toAbs _ htoAbs _ _ =>
    intro hk j
    exact toAbsHLLC_hasVar_tmpVar_false htoAbs (Or.inl rfl)
      (fun m _ => by simp [HLLC.Expr.hasVar, anonVar_ne_tmpVar])
      (by simp [HLLC.Expr.hasVar, anonVar_ne_tmpVar]) (hk j)
  | mergeAbs _ _ _ hm =>
    intro hk j; cases hm; exact synthesizeMergeAbsCont_hasVar_tmpVar_false _ _ _ _ (hk j)
  | clearAbs | freshSharedLoan | absEndSharedLoan | absEndDupSharedBorrow
  | absClearValue | absDeconstructPair | absDeconstructSum
  | substLoan | botCongr | borrowCongr => exact fun hk => hk
  | reborrowSharedLoan _ _ _ _ _ _ _ he | reborrowSharedBorrow _ _ _ _ _ _ he =>
    intro hk j
    refine bindValSyms_hasVar_tmpVar_false _ _ _ j (holeOrValToExprHLLC_hasVar_tmpVar_false he j) ?_
    have hlam : (HLLC.Expr.val (.lam (tmpVar 0) (.val (.lit .unit)))).hasVar (tmpVar j) =
        Bool.false := by simp [HLLC.Expr.hasVar]
    exact Bool.or_eq_false_iff.mpr ⟨hlam, by simp [hk j]⟩
  | anonValue _ _ htr =>
    intro hk j
    simp [HLLC.Expr.hasVar, TranslateValHLLC.hasVar_tmpVar_false htr j, hk j]
  | absPerm =>
    intro hk j; exact synthesizeAbsPermCont_hasVar_tmpVar_false _ _ _ (hk j)

/-! ## Section 2: Pure `ReorgWF` Preservation Across `StateRelHLLC` Constructors -/

section StateRelWFPreservation

private theorem stateContainsSymWithTy_of_updateAbsVals
    {Ω : State} {absId : AbsId} {vals' : List Val} {σ : SymId} {τ : Ty}
    (hc : stateContainsSymWithTy (Ω.updateAbsVals absId vals') σ τ) :
    stateContainsSymWithTy Ω σ τ ∨ ∃ w ∈ vals', valContainsSymWithTy w σ τ = Bool.true := by
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨A, hA, w, hw, hws⟩
  · exact .inl (.inl ⟨id, v, hid, hv⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    split at hw
    · exact .inr ⟨w, hw, hws⟩
    · exact .inl (.inr ⟨B, hB, w, hw, hws⟩)

private theorem stateNoNestedRef_updateAbsVals
    {Ω : State} (hnn : StateNoNestedRef Ω) (absId : AbsId) (vals' : List Val)
    (hvals' : ∀ w ∈ vals', absValNoNestedRef w = Bool.true) :
    StateNoNestedRef (Ω.updateAbsVals absId vals') := by
  refine ⟨fun id v hid => hnn.1 id v hid, fun A hA w hw => ?_⟩
  simp only [State.updateAbsVals, List.mem_map] at hA
  rcases hA with ⟨B, hB, rfl⟩
  split at hw
  · exact hvals' w hw
  · exact hnn.2 B hB w hw

private theorem StateRelHLLC.preserves_partialWF {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hΩ : PartialStateWF Ω_l) : PartialStateWF Ω_r :=
  ⟨hrel.preserves_allUniqueAbs hΩ.allUniqueAbs,
   hrel.preserves_noMixedLoans hΩ.noMixedLoans,
   hrel.preserves_uniqueSym hΩ.uniqueSym,
   hrel.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
   hrel.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
   hrel.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
   hrel.preserves_envIsEnvVal hΩ.envIsEnvVal,
   hrel.preserves_sharedLoansTyped hΩ.allUniqueAbs hΩ.sharedLoansTyped⟩

theorem reorgWF_of_stateRel
    {Ω_l Ω_r : State} {k_r k_l : HLLC.Expr} {ρ ρ' : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hrel : StateRelHLLC Ω_l Ω_r k_r k_l)
    (hsym : StateSymWT Ω_r ρ') (hnn : StateNoNestedRef Ω_r) :
    ReorgWF Ω_r ρ' :=
  { wf := StateRelHLLC.preserves_partialWF hrel hwf.wf
    uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
    envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
    sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
      hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
    symWT := hsym
    noNestedRef := hnn }

private theorem ReorgWF.preserves_clearAbs
    {Ω_l : State} {A : RegionAbs} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = []) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.removeAbs A.absId) ρ := by
  refine reorgWF_of_stateRel hwf (.clearAbs (k_r := .val (.lit .unit)) hA hempty huniq)
    (fun σ τ hc => ?_) (hwf.noNestedRef.removeAbs A.absId)
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨B, hB, w, hw, hws⟩
  · exact hwf.symWT σ τ (.inl ⟨id, v, hid, hv⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hwf.symWT σ τ (.inr ⟨B, hB.1, w, hw, hws⟩)

private theorem ReorgWF.preserves_absClearValue
    {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hno : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
    rw [hvals]
    rcases List.mem_append.mp hw with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  refine reorgWF_of_stateRel hwf (.absClearValue (k_r := .val (.lit .unit)) hA hno hvals huniq)
    (fun σ τ hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef A.absId (pre ++ suf)
      fun w hw => hwf.noNestedRef.2 A hmemA w (hsub w hw))
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

private theorem ReorgWF.preserves_absEndDupSharedBorrow
    {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    {ρ : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ w ∈ pre ++ [.borrowShr ℓ τ₁] ++ suf, w ∈ A.vals := fun w hw => by
    rw [hvals]
    simp only [List.mem_append, List.mem_singleton] at hw ⊢
    rcases hw with (hp | rfl) | hs
    · exact .inl (.inl hp)
    · exact .inl (.inr (.head _))
    · exact .inr hs
  refine reorgWF_of_stateRel hwf
    (.absEndDupSharedBorrow (k_r := .val (.lit .unit)) hA hvals hloan huniq)
    (fun σ τ hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _
      fun w hw => hwf.noNestedRef.2 A hmemA w (hsub w hw))
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

private theorem ReorgWF.preserves_absDeconstructPair
    {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hno₀ : v₀.hasNoBorrows = Bool.true) (hno₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hpair_mem : Val.pair v₀ v₁ ∈ A.vals := by rw [hvals]; simp
  have hnn_pair := hwf.noNestedRef.2 A hmemA (.pair v₀ v₁) hpair_mem
  simp only [absValNoNestedRef, Bool.and_eq_true] at hnn_pair
  refine reorgWF_of_stateRel hwf
    (.absDeconstructPair (k_r := .val (.lit .unit)) hA hvals hno₀ hno₁ huniq)
    (fun σ τ hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _ fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (hp | rfl | rfl) | hs
      · exact hwf.noNestedRef.2 A hmemA w (by rw [hvals]; simp [hp])
      · exact hnn_pair.1
      · exact hnn_pair.2
      · exact hwf.noNestedRef.2 A hmemA w (by rw [hvals]; simp [hs]))
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hp | h0 | h1) | hs
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hp], hws⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, .pair v₀ v₁, hpair_mem,
        by subst h0; simp [valContainsSymWithTy, hws]⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, .pair v₀ v₁, hpair_mem,
        by subst h1; simp [valContainsSymWithTy, hws]⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hs], hws⟩)

private theorem ReorgWF.preserves_absDeconstructSum
    {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hw_eq : w = .left v τ ∨ w = .right v τ) (hvals : A.vals = pre ++ [w] ++ suf)
    (hno : v.hasNoBorrows = Bool.true) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hw_mem : w ∈ A.vals := by rw [hvals]; simp
  have hnn_w := hwf.noNestedRef.2 A hmemA w hw_mem
  have hnn_v : absValNoNestedRef v = Bool.true := by
    rcases hw_eq with rfl | rfl <;> simpa [absValNoNestedRef] using hnn_w
  refine reorgWF_of_stateRel hwf
    (.absDeconstructSum (k_r := .val (.lit .unit)) hA hw_eq hvals hno huniq)
    (fun σ τ' hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _ fun u hu => by
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hs
      · exact hwf.noNestedRef.2 A hmemA u (by rw [hvals]; simp [hp])
      · exact hnn_v
      · exact hwf.noNestedRef.2 A hmemA u (by rw [hvals]; simp [hs]))
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨u, hu, hus⟩
  · exact hwf.symWT σ τ' hold
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hp | rfl) | hs
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, u, by rw [hvals]; simp [hp], hus⟩)
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, w, hw_mem, by
        rcases hw_eq with rfl | rfl <;> simpa [valContainsSymWithTy] using hus⟩)
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, u, by rw [hvals]; simp [hs], hus⟩)

private theorem ReorgWF.preserves_absPerm
    {Ω_l : State} {A : RegionAbs} {vals' : List Val} {ρ ρ' : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals') (huniq : Ω_l.UniqueAbsAt A.absId)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ' := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine reorgWF_of_stateRel hwf
    (.absPerm (k_r := .val (.lit .unit)) hA hperm huniq)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ)
    (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _
      fun w hw => hwf.noNestedRef.2 A hmemA w (hperm.mem_iff.mpr hw))
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hperm.mem_iff.mpr hw, hws⟩)

private theorem val_props_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    valSymHasNoBorrows v = Bool.true ∧ ∀ σ τ, valContainsSymWithTy v σ τ = Bool.false := by
  induction v with
  | lit _ => simp [valSymHasNoBorrows, valContainsSymWithTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    obtain ⟨_, b₀⟩ := ih₀ h.1; obtain ⟨_, b₁⟩ := ih₁ h.2
    exact ⟨by simp [valSymHasNoBorrows], fun σ τ => by simp [valContainsSymWithTy, b₀, b₁]⟩
  | left v' _ ih | right v' _ ih =>
    obtain ⟨a, b⟩ := ih h
    exact ⟨a, fun σ τ => by simpa [valContainsSymWithTy] using b σ τ⟩
  | bot _ => exact ⟨rfl, fun _ _ => rfl⟩
  | sym _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at h

private theorem ReorgWF.preserves_anonValue
    {Ω_l : State} {u : Unnamed} {v : Val} {e_v : HLLC.Expr} {ρ ρ' : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) (htr : TranslateValHLLC Ω_l v e_v)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω_l.set (.unnamed u) v) ρ' := by
  obtain ⟨hnn_v, hsym_v⟩ := val_props_of_isAnonClearable hclear
  refine reorgWF_of_stateRel hwf (.anonValue (k_r := .val (.lit .unit)) hfresh hclear htr)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ) ⟨fun id w hid => ?_, fun A hA => hwf.noNestedRef.2 A hA⟩
  · rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
    · simp only [State.set_apply] at hid
      split at hid
      · cases hid; simp [hsym_v σ τ] at hw
      · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hA, w, hw, hws⟩)
  · simp only [State.set_apply] at hid
    split at hid
    · cases hid; exact hnn_v
    · exact hwf.noNestedRef.1 id w hid

private theorem val_isPlainVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp [Val.substLoan, Val.isPlainVal, *]

private theorem val_props_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (∀ σ τ, valContainsSymWithTy (v.substLoan ℓ_new ℓ_old) σ τ = valContainsSymWithTy v σ τ) ∧
    valSymHasNoBorrows (v.substLoan ℓ_new ℓ_old) = valSymHasNoBorrows v ∧
    absValNoNestedRef (v.substLoan ℓ_new ℓ_old) = absValNoNestedRef v := by
  induction v with
  | lit _ | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef, ih₀, ih₁]
  | borrowMut _ w ih =>
    simp [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef,
      absBorrowMutPayloadOK_substLoan, ih.1]

private theorem ReorgWF.preserves_substLoan
    {Ω_l : State} {ℓ_new ℓ_old : Loan} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
    ReorgWF (Ω_l.substLoan ℓ_new ℓ_old) ρ := by
  refine reorgWF_of_stateRel hwf (.substLoan (k_r := .val (.lit .unit)) hfresh hvalid)
    (fun σ τ hc => ?_) ⟨fun id w hid => ?_, fun A hA w hw => ?_⟩
  · rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
    · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
      rcases hid with ⟨u, hu, rfl⟩
      rw [(val_props_substLoan u ℓ_new ℓ_old).1] at hw
      exact hwf.symWT σ τ (.inl ⟨id, u, hu, hw⟩)
    · simp only [State.substLoan, List.mem_map] at hA
      rcases hA with ⟨B, hB, rfl⟩
      simp only [RegionAbs.substLoan, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      rw [(val_props_substLoan u ℓ_new ℓ_old).1] at hws
      exact hwf.symWT σ τ (.inr ⟨B, hB, u, hu, hws⟩)
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    rcases hid with ⟨u, hu, rfl⟩
    rw [(val_props_substLoan u ℓ_new ℓ_old).2.1]
    exact hwf.noNestedRef.1 id u hu
  · simp only [State.substLoan, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    simp only [RegionAbs.substLoan, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩
    rw [(val_props_substLoan u ℓ_new ℓ_old).2.2]
    exact hwf.noNestedRef.2 B hB u hu

private theorem ReorgWF.preserves_botCongr
    {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.bot τ₁))
    (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l) :
    ReorgWF Ω_r ρ := by
  refine reorgWF_of_stateRel hwf
    (.botCongr (k_r := .val (.lit .unit)) hlook hupd heq huniq) (fun σ τ hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨rfl, fun u hu hpi => by
      rw [hlook] at hu; cases hu; cases hpi⟩) hupd)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hbot
  · exact hwf.symWT σ τ hold
  · simp [valContainsSymWithTy] at hbot

private theorem ReorgWF.preserves_borrowCongr
    {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
      (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l) :
    ReorgWF Ω_r ρ := by
  refine reorgWF_of_stateRel hwf
    (.borrowCongr (k_r := .val (.lit .unit)) hv hlook hupd heq huniq) (fun σ τ hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs
      (fun _ => by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (fun _ => ⟨by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl, fun u hu hpi => by
        rw [hlook] at hu; cases hu; rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hpi⟩) hupd)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hbor
  · exact hwf.symWT σ τ hold
  · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [valContainsSymWithTy] at hbor

private theorem ReorgWF.preserves_moveValue
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    {e_v : HLLC.Expr} {ρ ρ' : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω₁.set (.unnamed u) v) ρ' := by
  have hnn₁ : StateNoNestedRef Ω₁ := hwf.noNestedRef.update hwf.wf.allUniqueAbs
    (fun _ => rfl) (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd
  have hnn_v : valSymHasNoBorrows v = Bool.true := hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  refine reorgWF_of_stateRel hwf
    (.moveValue (k_r := .val (.lit .unit)) hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he
      hsize hnotBot hty)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; exact hnn_v
      · exact hnn₁.1 id w hid,
     fun A hA => hnn₁.2 A hA⟩
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hw)
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inl ⟨id, w, hid, hw⟩) with hold | hbot
      · exact hwf.symWT σ τ' hold
      · simp [valContainsSymWithTy] at hbot
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hbot
    · exact hwf.symWT σ τ' hold
    · simp [valContainsSymWithTy] at hbot

private theorem ReorgWF.preserves_toSymbolic
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ₀ : SymId} {τ : Ty} {e_v : HLLC.Expr}
    {ρ : HLLCEnv} {hv : HLLC.Val} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ₀) (hupd : Ω_l.update h (.sym σ₀ τ) = some Ω_r)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l)
    (hval_ty : HLLC.ValHasType [] hv (eraseTySharp τ)) :
    ReorgWF Ω_r (ρ.set (symVar σ₀) hv) := by
  refine reorgWF_of_stateRel hwf
    (.toSymbolic (k_r := .val (.lit .unit)) hlook hplain hfresh hupd he hsize hty huniq)
    (fun σ' τ' hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs
      (fun _ => by simp [valSymHasNoBorrows])
      (fun _ => ⟨by simp [absValNoNestedRef], fun _ _ _ => rfl⟩) hupd)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hsym
  · have hcs : Ω_l.containsSym σ' := by
      rcases hold with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
      · exact .inl ⟨id, w, hid, containsSym_of_valContainsSymWithTy hw⟩
      · exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, containsSym_of_valContainsSymWithTy hws⟩⟩
    have hne : σ' ≠ σ₀ := fun heq => by subst heq; exact hfresh hcs
    simp only [HLLCEnv.lookup?_set, mt symVar_inj.mp hne, ↓reduceIte]
    exact hwf.symWT σ' τ' hold
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    exact ⟨hv, by simp [HLLCEnv.lookup?_set], hval_ty⟩

private theorem ReorgWF.preserves_freshMutLoan
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {e_v : HLLC.Expr} {ρ ρ' : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (hhasAddr : h.hasLLBCAddr = Bool.true)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' := by
  have hnn₁ : StateNoNestedRef Ω₁ := hwf.noNestedRef.update hwf.wf.allUniqueAbs
    (fun _ => rfl) (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd
  have hnn_v : valSymHasNoBorrows v = Bool.true := hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  refine reorgWF_of_stateRel hwf
    (.freshMutLoan (k_r := .val (.lit .unit)) hlook hfreshLoan hupd hfreshAnon he hsize
      hnotInShr hnotInAbs hty hhasAddr)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; exact hnn_v
      · exact hnn₁.1 id w hid,
     fun A hA => hnn₁.2 A hA⟩
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hw)
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inl ⟨id, w, hid, hw⟩) with hold | hlm
      · exact hwf.symWT σ τ' hold
      · simp [valContainsSymWithTy] at hlm
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hlm
    · exact hwf.symWT σ τ' hold
    · simp [valContainsSymWithTy] at hlm

private theorem ReorgWF.preserves_freshSharedLoan
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {ρ : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) (huniq : h.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr) (hcan : v.canTakeImmBor = Bool.true)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hhasAddr : h.hasLLBCAddr = Bool.true) :
    ReorgWF Ω_r ρ := by
  have hnn_v : valSymHasNoBorrows v = Bool.true := hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  refine reorgWF_of_stateRel hwf
    (.freshSharedLoan (k_r := .val (.lit .unit)) hlook hfreshLoan hupd hnotLoanShr huniq
      hnotStepShr hcan hnotInShr hnotInAbs hhasAddr)
    (fun σ τ hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs (w := .loanShr ℓ v) (fun _ => hnn_v)
      (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hls
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook hls)

private theorem ReorgWF.preserves_reborrowMutBorrow
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {e_v : HLLC.Expr} {ρ ρ' : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ' := by
  have hnn_bm : valSymHasNoBorrows (.borrowMut ℓ₀ v) = Bool.true :=
    hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  have hnn₁ : StateNoNestedRef Ω₁ := hwf.noNestedRef.update hwf.wf.allUniqueAbs
    (w := .borrowMut ℓ₁ v) (fun _ => hnn_bm) (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd
  refine reorgWF_of_stateRel hwf
    (.reborrowMutBorrow (k_r := .val (.lit .unit)) hlook hfreshLoan hupd hfreshAnon he
      hsize huniq hty hnotInShr hnotInAbs)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; rfl
      · exact hnn₁.1 id w hid,
     fun A hA => hnn₁.2 A hA⟩
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; simp [valContainsSymWithTy] at hw
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inl ⟨id, w, hid, hw⟩) with hold | hbm
      · exact hwf.symWT σ τ' hold
      · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hbm)
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hbm
    · exact hwf.symWT σ τ' hold
    · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hbm)

private theorem ReorgWF.preserves_freshSharedBorrow
    {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {e_v : HLLC.Expr} {ρ ρ' : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfresh : Ω_l (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hty : EqUpToRegions v.ty τ)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ' := by
  refine reorgWF_of_stateRel hwf
    (.freshSharedBorrow (k_r := .val (.lit .unit)) hlook hfresh he hty)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; rfl
      · exact hwf.noNestedRef.1 id w hid,
     fun A hA => hwf.noNestedRef.2 A hA⟩
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; simp [valContainsSymWithTy] at hw
    · exact hwf.symWT σ τ' (.inl ⟨id, w, hid, hw⟩)
  · exact hwf.symWT σ τ' (.inr ⟨A, hA, w, hw, hws⟩)

private theorem ToAbs.containsSymWithTy_imp {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {w : Val} {σ : SymId} {τ : Ty}
    (hA : A ∈ As) (hw : w ∈ A.vals) (hws : valContainsSymWithTy w σ τ = Bool.true) :
    valContainsSymWithTy v σ τ = Bool.true := by
  induction hto generalizing A w with
  | empty => cases hA
  | plain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hw; subst hw; exact hws
  | sumLeft _ ih => exact ih hA hw hws
  | sumRight _ ih => exact ih hA hw hws
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [valContainsSymWithTy, ihl hl hw hws]
    · simp [valContainsSymWithTy, ihr hr hw hws]
  | sharedBorrow | mutLoan =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hw; subst hw; simp [valContainsSymWithTy] at hws
  | sharedLoan =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hw; subst hw; exact hws
  | @mutBorrow ℓ₀ v₀ As₀ absId regions τ₀ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp [valContainsSymWithTy] at hws
    · rcases List.mem_flatMap.mp hmem with ⟨B, hB, hwB⟩
      exact ih hB hwB hws

private theorem ReorgWF.preserves_toAbs
    {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {k_r k_l : HLLC.Expr} {ρ ρ' : HLLCEnv} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l (.unnamed u) = some v) (hto : ToAbsHLLC (.var (anonVar u)) v As k_r 0 k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnn_as : ∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' := by
  refine reorgWF_of_stateRel hwf
    (.toAbs (k_r := k_r) (k_l := k_l) hlook hto hnodup hfresh)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ)
    ⟨fun id w hid => by
      dsimp only [State.pushAbsList, State.erase] at hid
      change Iris.Std.get? (Iris.Std.delete Ω_l.env (.unnamed u)) id = some w at hid
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hid
      split at hid
      · cases hid
      · exact hwf.noNestedRef.1 id w hid,
     fun A hA w hw => by
      rcases List.mem_append.mp hA with hold | hnew
      · exact hwf.noNestedRef.2 A hold w hw
      · exact hnn_as A hnew w hw⟩
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · change Iris.Std.get? (Iris.Std.delete Ω_l.env (.unnamed u)) id = some w at hid
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hid
    split at hid
    · cases hid
    · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
  · rcases List.mem_append.mp hA with hold | hnew
    · exact hwf.symWT σ τ (.inr ⟨A, hold, w, hw, hws⟩)
    · exact hwf.symWT σ τ (.inl ⟨.unnamed u, v, hlook, ToAbs.containsSymWithTy_imp hto.toToAbs hnew hw hws⟩)

private theorem MergeAbs.vals_mem {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction hm with
  | union => intro w hw; exact List.mem_append.mp hw
  | @mutCancel B₀ B₁ B _ _ p₀ s₀ p₁ s₁ hv₀ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · left; rw [hv₀]
      rcases List.mem_append.mp h0 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · right; rw [hv₁]
      rcases List.mem_append.mp h1 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | @sharedCancel B₀ B₁ B _ _ _ p₁ s₁ _ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · exact .inl h0
    · right; rw [hv₁]
      rcases List.mem_append.mp h1 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs

private theorem ReorgWF.preserves_mergeAbs
    {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : HLLC.Expr} {ρ ρ' : HLLCEnv}
    (hwf : ReorgWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsHLLC A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncancMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' := by
  have hm₀ := List.mem_of_find?_eq_some hA₀
  have hm₁ := List.mem_of_find?_eq_some hA₁
  refine reorgWF_of_stateRel hwf
    (.mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ)
    ⟨fun id w hid => hwf.noNestedRef.1 id w hid, fun B hB w hw => by
      simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
      rcases hB with hB | rfl
      · exact hwf.noNestedRef.2 B hB.1.1 w hw
      · rcases MergeAbs.vals_mem hm.toMergeAbs w hw with hw₀ | hw₁
        · exact hwf.noNestedRef.2 A₀ hm₀ w hw₀
        · exact hwf.noNestedRef.2 A₁ hm₁ w hw₁⟩
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨B, hB, w, hw, hws⟩
  · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
  · simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
    rcases hB with hB | rfl
    · exact hwf.symWT σ τ (.inr ⟨B, hB.1.1, w, hw, hws⟩)
    · rcases MergeAbs.vals_mem hm.toMergeAbs w hw with hw₀ | hw₁
      · exact hwf.symWT σ τ (.inr ⟨A₀, hm₀, w, hw₀, hws⟩)
      · exact hwf.symWT σ τ (.inr ⟨A₁, hm₁, w, hw₁, hws⟩)

end StateRelWFPreservation

/-! ## Section 3: Hole Evaluation & Ownership Helpers for `StateRelHLLC` -/

section StateRelHelpers

/-- Syntactic condition on an LLBC# `Hole` guaranteeing that its corresponding concrete LLBC
    `ValHole` has a physical address (`llbcHoleHasAddr loc vh = true`). -/
def holeHasAddr : Hole → Bool
  | .id (.var _) => Bool.true
  | .id (.unnamed _) => Bool.false
  | .abs _ _ => Bool.false
  | .step _ .borrowMut => Bool.true
  | .step h _ => holeHasAddr h

private theorem llbcHoleHasAddr_toLLBCValHole {h : Hole} {loc : LLBC.Iris.RtLoc}
    (hna : h.insideAbs = Bool.false) (haddr : holeHasAddr h = Bool.true)
    (hvar : ∀ x, h.root = .id (.var x) → ∃ bi, loc = .block bi) :
    llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h)) = Bool.true := by
  induction h with
  | id x =>
    cases x with
    | var x₀ =>
      obtain ⟨bi, rfl⟩ := hvar x₀ rfl
      rfl
    | unnamed _ => simp [holeHasAddr] at haddr
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;> simp only [holeToValHole, toLLBCValHole]
    all_goals first | rfl | exact ih hna haddr (fun x hr => hvar x hr)

private theorem not_containsBorrowShrRes_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · exact hfresh (.inl ⟨id, v, hg, valContainsLoan_of_containsBorrowShrRes ((valContainsBorrowShrRes_eq ℓ v).trans hc)⟩)
  · exact hfresh (.inr ⟨A, hA, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩)

private theorem keep_pure {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ :=
  (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp

private theorem OwnStateWith.update_freshLoanMap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : HLLCEnv} {ℓ : Loan} (ℓ_pl : LLBC.Loan)
    (hfresh : Ω.FreshLoan ℓ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ f_pool',
        ⌜∀ ℓ', (f_pool' ℓ').isSome = (if ℓ' == ℓ then Bool.false else (f_pool ℓ').isSome)⌝ ∗
        OwnStateWith E prog_hllc (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ')
          S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool
          L_ext S_ext Ω ρ := by
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  have hnot_br := not_containsBorrowShrRes_of_freshLoan hfresh
  iintro Hst
  icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes hnot_br) $$ Hst with
    ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
  icases (keep_pure (OwnStateWith.qTargets_none_of_freshLoan hfresh)) $$ Hst with ⟨Hst, %hq⟩
  irevert Hst; unfold OwnStateWith
  iintro ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  ihave Hpool' : shrTokBag (GF := GF) L S f_pool' ls_pool $$ [Hpool]
  · cases hf_ℓ : f_pool ℓ with
    | none =>
      have hfeq : f_pool' = f_pool := funext fun ℓ' => by
        by_cases h : ℓ' = ℓ <;> simp [f_pool', h, hf_ℓ]
      rw [hfeq]; iexact Hpool
    | some q₀ =>
      have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hf_ℓ])
      icases (shrTokBag_extract_single L S hf_ℓ hmem hls).mp $$ Hpool with ⟨_, Hrest⟩
      iexact Hrest
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
    by_cases h : ℓ' = ℓ
    · subst h; simp [f_pool'] at hs
    · exact hcov ℓ' (by simpa [f_pool', h] using hs)
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      f_pool'.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut)) ℓ' =
      f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut)) ℓ' :=
    fun ℓ' hne => by dsimp only [FracMap.add]; simp [f_pool', hne]
  iexists f_pool'
  isplitl []
  · ipureintro; intro ℓ'; by_cases h : ℓ' = ℓ <;> simp [f_pool', h]
  ihave Hmid : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext Ω ρ $$ [Henv Habs Hpool']
  · unfold OwnStateWith; isplitl []
    · ipureintro
      refine ⟨hnoTmp, hnd, hls, hcov', ?_, ?_, ?_, ?_, ?_, hval, hagree, hL_ext, hS_ext⟩
      · intro ℓ' hc
        have hne : ℓ' ≠ ℓ := fun heq => by
          subst heq
          rcases hc with ⟨id, v, hg, hcs⟩ | ⟨A, hA, hcs⟩
          · exact hfresh (.inl ⟨id, v, hg, Val.containsLoan_of_containsLoanShr hcs⟩)
          · exact hfresh (.inr ⟨A, hA, RegionAbs.containsLoan_of_containsLoanShr hcs⟩)
        simpa [f_pool', hne] using hpool_res ℓ' hc
      · rintro ℓ' ⟨id, v, hg, hcs⟩
        have hne : ℓ' ≠ ℓ := fun heq => hfresh (.inl ⟨id, v, hg, heq ▸ Val.containsLoan_of_containsLoanShr hcs⟩)
        rw [hft_ne ℓ' hne]; exact hshr_e ℓ' ⟨id, v, hg, hcs⟩
      · intro ℓ' A hA hcs
        have hne : ℓ' ≠ ℓ := fun heq => hfresh (.inr ⟨A, hA, heq ▸ RegionAbs.containsLoan_of_containsLoanShr hcs⟩)
        rw [hft_ne ℓ' hne]; exact hshr_a ℓ' A hA hcs
      · intro ℓ' q' hq'
        have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hq] at hq'; cases hq'
        rw [hft_ne ℓ' hne]; exact hqt ℓ' q' hq'
      · intro ℓ' hs
        by_cases h : ℓ' = ℓ
        · subst h
          have hfp : f_pool' ℓ' = none := by simp [f_pool']
          dsimp only [FracMap.add] at hs; rw [hfp, hfe_ℓ, hfa_ℓ] at hs; simp [optQpAdd] at hs
        · rw [hft_ne ℓ' h] at hs; exact hS ℓ' hs
    · iframe Hinv Henv Habs Hpool'
  ihave Hout : OwnStateWith (GF := GF) E prog_hllc (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ')
      S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool
      L_ext S_ext Ω ρ $$ [Hmid]
  · iapply (OwnStateWith.congr_loanMap (L := L) (L' := L') (f_pool := f_pool')
      (fun ℓ' hc => by
        have hne : ℓ' ≠ ℓ := fun heq => hfresh (heq ▸ hc)
        simp [L', hne])
      (fun ℓ' _ hs => by
        have hne : ℓ' ≠ ℓ := fun heq => by subst heq; simp [f_pool'] at hs
        simp [L', hne])) $$ Hmid
  irevert Hout; unfold OwnStateWith; iintro Hout; iexact Hout

private theorem evalHolePrev?_of_hllcValLookup? {ρ : HLLCEnv} {h : Hole} {id : Ident}
    {hv_root hu : HLLC.Val} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hρ : ρ.lookup? (identToHLLC id) = some hv_root)
    (hlk : hllcValLookup? hv_root (holeToValHole h) = some hu) :
    evalHolePrev? ρ h = some hu := by
  induction h generalizing hu with
  | id x =>
    dsimp only [Hole.root] at hr; cases hr
    dsimp only [holeToValHole, hllcValLookup?] at hlk; cases hlk
    exact hρ
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;>
      simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrev?, hllcValLookup?] at hna hr hlk ⊢
    all_goals first
      | exact ih hna hr hlk
      | (cases hprev : hllcValLookup? hv_root (holeToValHole h) with
         | none => rw [hprev] at hlk; cases hlk
         | some w =>
           rw [ih hna hr hprev]; rw [hprev] at hlk
           cases w <;> simp_all [fstHLLCOpt, sndHLLCOpt, inlPrevHLLCOpt, inrPrevHLLCOpt])

private theorem valMatchesLLBC_sym_lookup_of_stripLoans {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {v : Val} {u_pl : LLBC.Val} {hu : HLLC.Val}
    (hm : ValMatchesLLBC L S ρ v u_pl hu) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (symVar σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (symVar σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v ih => exact ih hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, fun _ _ _ h => by cases h⟩
  | borrowMut ℓ₀ w _ =>
    rcases hm with ⟨v_in, _, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨fun _ _ h => (by cases h), fun ℓ σ τ h => by cases h; exact hmw.1⟩
    | _ => exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | _ => exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

private theorem OwnValFrac.sym_lookup_of_stripLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : Val} {v_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hu ⊢
      ⌜(∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (symVar σ) = some hu) ∧
       (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (symVar σ) = some hu)⌝ := by
  iintro H
  icases OwnValFrac.valMatchesLLBC $$ H with %hm
  ipureintro
  exact valMatchesLLBC_sym_lookup_of_stripLoans hm

private theorem OwnValFrac.wp_holeToExprStateHLLC {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {h : Hole} {id : Ident} {v : Val} {f : FracMap} {v_llbc : LLBC.Val} {hv_root hu : HLLC.Val}
    {e : HLLC.Expr} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToExprStateHLLC Ω h = some e)
    (hρ : ρ.lookup? (identToHLLC id) = some hv_root)
    (hlk : hllcValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hu ⊢
      ⌜∀ Φ : HLLC.Iris.Post GF, HLLC.Iris.wp E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hu))⌝ := by
  iintro H
  icases OwnValFrac.sym_lookup_of_stripLoans $$ H with ⟨%hs, %hb⟩
  ipureintro
  refine wp_substMany_holeToExprStateHLLC htr ?_ ?_ (fun _ _ => evalHolePrev?_of_hllcValLookup? hna hr hρ hlk)
  · intro σ τ hm; simp only [hlook, Option.map_some, Option.some.injEq] at hm; exact hs σ τ hm
  · intro ℓ σ τ hm; simp only [hlook, Option.map_some, Option.some.injEq] at hm; exact hb ℓ σ τ hm

private theorem translateValHLLC_of_strip_bot_or_loanMut {Ω : State} {v : Val} {τ : Ty} {e : HLLC.Expr}
    (hst : v.stripLoans = .bot τ ∨ ∃ ℓ, v.stripLoans = .loanMut ℓ τ)
    (htr : TranslateValHLLC Ω v e) : e = .val (defaultHLLCVal τ) := by
  induction htr with
  | loanShr _ _ ih => exact ih hst
  | bot _ => rcases hst with h | ⟨_, h⟩ <;> cases h; rfl
  | loanMut _ _ => rcases hst with h | ⟨_, h⟩ <;> cases h; rfl
  | lit _ | sym _ _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ _ | borrowRes _ _ _ | ignored _ =>
    rcases hst with h | ⟨_, h⟩ <;> cases h

theorem evalVal_of_isPlainVal {Ω : State} {ρ : HLLCEnv} {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hsym : ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
      ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)) :
    ∃ hv, EvalVal Ω ρ v (some hv) ∧ HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction v with
  | lit l =>
    refine ⟨.lit (evalLit l), .lit l, ?_⟩
    cases l <;> constructor
  | sym σ τ =>
    obtain ⟨hv, hρ, hty⟩ := hsym σ τ (by simp [valContainsSymWithTy])
    exact ⟨hv, by rw [← hρ]; exact .sym σ τ, hty⟩
  | left v' τ₁ ih =>
    obtain ⟨hv, hev, hty⟩ := ih hplain fun σ τ hc => hsym σ τ (by simpa [valContainsSymWithTy] using hc)
    exact ⟨.inl hv, .left τ₁ hev, .inl hty⟩
  | right v' τ₀ ih =>
    obtain ⟨hv, hev, hty⟩ := ih hplain fun σ τ hc => hsym σ τ (by simpa [valContainsSymWithTy] using hc)
    exact ⟨.inr hv, .right τ₀ hev, .inr hty⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨hv₀, hev₀, hty₀⟩ := ih₀ hplain.1 fun σ τ hc => hsym σ τ (by simp [valContainsSymWithTy, hc])
    obtain ⟨hv₁, hev₁, hty₁⟩ := ih₁ hplain.2 fun σ τ hc => hsym σ τ (by simp [valContainsSymWithTy, hc])
    exact ⟨.pair hv₀ hv₁, .pair hev₀ hev₁, .pair hty₀ hty₁⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

end StateRelHelpers

/-! ## Section 4: Constructor-by-Constructor Soundness for `StateRelHLLC` -/

section StateRelConstructors

private theorem findSome?_updateAbsVals_eq {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hmem : A ∈ Ω.abs)
    (heq : ∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ)) :
    ∀ ℓ, (Ω.updateAbsVals A.absId vals').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  intro ℓ
  unfold State.findSharedLoanVal? State.updateAbsVals
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w => rfl
  | none =>
    have hc : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        (∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ)) →
        (abs.map fun B => if B.absId == A.absId then { B with vals := vals' } else B).findSome?
          (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) =
        abs.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) := by
      intro abs hnd_a hm_a hsame
      induction abs with
      | nil => cases hm_a
      | cons B Bs ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd_a
        simp only [List.map_cons, List.findSome?]
        by_cases hBid : B.absId = A.absId
        · have hBA : B = A := by
            rcases List.mem_cons.mp hm_a with rfl | hBs
            · rfl
            · exact False.elim (hnd_a.1 (hBid ▸ List.mem_map_of_mem hBs))
          subst hBA
          simp only [beq_self_eq_true, ↓reduceIte, hsame ℓ]
          cases h1 : B.vals.findSome? (Val.findSharedLoan? ℓ) with
          | some w => rfl
          | none =>
            dsimp only
            have hnot_in : B.absId ∉ Bs.map RegionAbs.absId := hnd_a.1
            clear ih hm_a hnd_a hsame h1
            induction Bs with
            | nil => rfl
            | cons C Cs ihC =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnot_in
              simp only [List.map_cons, List.findSome?, beq_false_of_ne (Ne.symm hnot_in.1),
                Bool.false_eq_true, ↓reduceIte]
              cases C.vals.findSome? (Val.findSharedLoan? ℓ) with
              | some _ => rfl
              | none => exact ihC hnot_in.2
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
          cases B.vals.findSome? (Val.findSharedLoan? ℓ) with
          | some _ => rfl
          | none => exact ih hnd_a.2 ((List.mem_cons.mp hm_a).elim (fun h => absurd (congrArg RegionAbs.absId h.symm) hBid) id)
    exact hc hnd hmem heq

def srQv (x : Option ShrFrac) (p : List LLBC.ValStep) : Rat :=
  ((optToNFrac x).fn p).val

theorem srQv_nonneg (x : Option ShrFrac) (p : List LLBC.ValStep) : 0 ≤ srQv x p :=
  ((optToNFrac x).fn p).property

theorem srQv_none (p : List LLBC.ValStep) : srQv none p = 0 := by
  dsimp only [srQv, optToNFrac]; rfl

theorem srQv_add (x y : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv (optQpAdd x y) p = srQv x p + srQv y p := by
  cases x with
  | none => simp only [srQv_none, optQpAdd]; grind
  | some qx =>
    cases y with
    | none => simp only [srQv_none, optQpAdd]; grind
    | some qy => rfl

theorem srQv_sub_le (a b : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv a p - srQv b p ≤ srQv (optQpSub a b) p := by
  dsimp only [srQv, optQpSub]
  rw [optToNFrac_nfracToOpt]
  dsimp only [NFrac.sub, Qnn.sub]
  split
  · exact Rat.le_refl
  · grind

theorem srQv_sub_cases (a b : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv (optQpSub a b) p = 0 ∨ srQv (optQpSub a b) p = srQv a p - srQv b p := by
  dsimp only [srQv, optQpSub]
  rw [optToNFrac_nfracToOpt]
  dsimp only [NFrac.sub, Qnn.sub]
  split
  · right; rfl
  · left; rfl

theorem optQpLe_of_srQv_le {x y : Option ShrFrac} (h : ∀ p, srQv x p ≤ srQv y p) :
    optQpLe x y := by
  cases x with
  | none => trivial
  | some qx =>
    cases y with
    | none =>
      obtain ⟨p, hp⟩ := qx.property
      have h0 := h p
      rw [srQv_none] at h0
      dsimp only [srQv, optToNFrac] at h0
      grind
    | some qy => intro p; exact h p

theorem srQv_inj {x y : Option ShrFrac} (h : ∀ p, srQv x p = srQv y p) : x = y := by
  apply optToNFrac_inj
  cases hx : optToNFrac x
  cases hy : optToNFrac y
  congr
  funext p
  exact Subtype.ext (by have := h p; dsimp only [srQv] at this; rw [hx, hy] at this; exact this)

private theorem srQv_le_of_optQpLe {x y : Option ShrFrac} (h : optQpLe x y) (p : List LLBC.ValStep) :
    srQv x p ≤ srQv y p := by
  cases x with
  | none => rw [srQv_none]; exact srQv_nonneg y p
  | some qx =>
    cases y with
    | none => simp [optQpLe] at h
    | some qy => exact h p

private theorem optQpLe_merge_sub (a₀ a₁ d₀ d₁ e₀ e₁ : Option ShrFrac) :
    optQpLe (optQpSub (optQpAdd (optQpAdd a₀ a₁) (optQpAdd d₀ d₁)) (optQpAdd e₀ e₁))
      (optQpAdd (optQpSub (optQpAdd a₀ d₀) e₀) (optQpSub (optQpAdd a₁ d₁) e₁)) := by
  apply optQpLe_of_srQv_le; intro p
  have h₀ := srQv_sub_le (optQpAdd a₀ d₀) e₀ p
  have h₁ := srQv_sub_le (optQpAdd a₁ d₁) e₁ p
  have n₀ := srQv_nonneg (optQpSub (optQpAdd a₀ d₀) e₀) p
  have n₁ := srQv_nonneg (optQpSub (optQpAdd a₁ d₁) e₁) p
  rw [srQv_add]
  rcases srQv_sub_cases (optQpAdd (optQpAdd a₀ a₁) (optQpAdd d₀ d₁)) (optQpAdd e₀ e₁) p with h | h <;> rw [h]
  · grind
  · simp only [srQv_add] at h₀ h₁ ⊢; grind

private theorem optQpLe_add_mono {x₁ y₁ x₂ y₂ : Option ShrFrac}
    (h₁ : optQpLe x₁ y₁) (h₂ : optQpLe x₂ y₂) :
    optQpLe (optQpAdd x₁ x₂) (optQpAdd y₁ y₂) := by
  apply optQpLe_of_srQv_le; intro p
  have ha := srQv_le_of_optQpLe h₁ p
  have hb := srQv_le_of_optQpLe h₂ p
  rw [srQv_add, srQv_add]
  grind

private theorem optQpLe_add_sub_self (a b : Option ShrFrac) :
    optQpLe a (optQpAdd (optQpSub a b) b) := by
  apply optQpLe_of_srQv_le; intro p
  have h := srQv_sub_le a b p
  rw [srQv_add]
  grind

private theorem shrTokBag_combine_add {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (L : Loan → LLBC.Loan) (S : ShrCtx) {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hn₂ : ls₂.Nodup) (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) L S f₁ ls₁ ∗ shrTokBag L S f₂ ls₂ ⊢
      ∃ ls, ⌜ls.Nodup ∧ ∀ ℓ, (FracMap.add f₁ f₂ ℓ).isSome = Bool.true → ℓ ∈ ls⌝ ∗
        shrTokBag L S (FracMap.add f₁ f₂) ls := by
  let ls := ls₁ ++ ls₂.filter (fun x => !ls₁.contains x)
  have hnd : ls.Nodup := List.nodup_append.mpr ⟨hn₁, hn₂.sublist List.filter_sublist, fun x hx y hy heq => by
    subst heq; obtain ⟨_, hnc⟩ := List.mem_filter.mp hy; simp [hx] at hnc⟩
  have hsub₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ hs => List.mem_append_left _ (hcov₁ ℓ hs)
  have hsub₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ hs => by
    by_cases hm : ℓ ∈ ls₁
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hcov₂ ℓ hs, by simp [hm]⟩)
  have hcov : ∀ ℓ, (FracMap.add f₁ f₂ ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ hs => by
    dsimp only [FracMap.add] at hs
    cases h₁ : f₁ ℓ with
    | some _ => exact hsub₁ ℓ (by simp [h₁])
    | none => rw [h₁, optQpAdd_none_left] at hs; exact hsub₂ ℓ hs
  iintro ⟨H₁, H₂⟩
  ihave H₁' := (shrTokBag_relist hn₁ hnd hcov₁ hsub₁).1 $$ H₁
  ihave H₂' := (shrTokBag_relist hn₂ hnd hcov₂ hsub₂).1 $$ H₂
  iexists ls; isplitl []; · ipureintro; exact ⟨hnd, hcov⟩
  iapply (shrTokBag_add L S f₁ f₂ ls).mpr; iframe H₁' H₂'

theorem stateRel_clearAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = []) (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      ⌜ReorgWF (Ω_l.removeAbs A.absId) ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.removeAbs A.absId) ρ := by
  have hmem := List.mem_of_find?_eq_some hA
  have hwf' := hwf.preserves_clearAbs hA hempty huniq
  have hA_no_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsBorrowShrRes, hempty]
  have hA_no_ls : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsLoanShr, hempty]
  have hA_no_loan : ∀ ℓ, A.containsLoan ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsLoan, hempty]
  have hfind_rem : ∀ ℓ, (Ω_l.removeAbs A.absId).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_clearAbs hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA hempty ℓ
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, _⟩, Hst⟩
  icases (OwnStateWith.removeAbs hmem) $$ Hst with ⟨HA, Hpool, Hclose⟩
  have hfout_A : OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
      OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      ⌜(∀ ℓ, fracsReq A.absId ℓ = none) ∧ (∀ ℓ, fracsOut A.absId ℓ = none)⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    dsimp only [OwnAbsEntry, InterpAbs]; iintro ⟨_, %vb, %rh, ⟨_, %hq⟩, _, %hf, _⟩; ipureintro
    refine ⟨fun ℓ => ?_, fun ℓ => ?_⟩
    · cases h : fracsReq A.absId ℓ with | none => rfl | some _ => have := hq ℓ (by simp [h]); rw [hA_no_ls ℓ] at this; cases this
    · cases h : fracsOut A.absId ℓ with | none => rfl | some _ => have := hf ℓ; rw [h, hA_no_br ℓ] at this; cases this
  icases hfout_A $$ HA with ⟨HA, ⟨%hqreq_none, %hfout_none⟩⟩
  have hmut_empty : regionAbsLoanMutTys A = [] := by simp [regionAbsLoanMutTys, hempty]
  have hnum_zero : ([] : List HLLC.Val).length = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A, hmut_empty]; rfl
  icases (OwnAbsEntry.unfold_eval [] hnum_zero) $$ HA with ⟨%vb, %rets, _, Hvs⟩
  ihave Hmi : absMutLoanInputs (GF := GF) L (regionAbsLoanMutTys A) [] $$ []
  · rw [hmut_empty]; dsimp only [absMutLoanInputs]; ipureintro; trivial
  ihave Hsq : shrTokBag (GF := GF) L S (fracsReq A.absId) [] $$ []
  · dsimp only [shrTokBag]; ipureintro; trivial
  imod Hvs $$ %([] : List Loan) %⟨List.nodup_nil, fun ℓ hs => by simp [hqreq_none ℓ] at hs⟩ Hmi Hsq
    with ⟨%_, _, _, _⟩
  imodintro
  have hfold_out : foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsOut = foldAbsFrac Ω_l.abs fracsOut := by
    rw [foldAbsFrac_removeAbs fracsOut hmem hnd]; funext ℓ; dsimp only [FracMap.add]; rw [hfout_none ℓ]; rfl
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω_l.removeAbs A.absId).env fracsEnv)
        (foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsOut)) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsOut)) ℓ := fun ℓ => by
    rw [hfold_out]; try rfl
  have hclshr_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ =>
    ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩, fun h => h.imp id fun ⟨B, hB, hc⟩ => by
      refine ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq); subst hBA; rw [hA_no_ls ℓ] at hc; cases hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ =>
    ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩, fun h => h.imp id fun ⟨B, hB, hc⟩ => by
      refine ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq); subst hBA; rw [hA_no_br ℓ] at hc; cases hc⟩
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  iapply Hclose $$ %f_pool %ls_pool [] Hpool
  ipureintro
  refine ⟨hls, hcov,
    fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
    fun ℓ h => by rw [hft_eq]; exact hshr_e ℓ h,
    fun ℓ B hB hc => by rw [hft_eq]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hc,
    fun ℓ q hq => by
      obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨(hcbor_eq ℓ).mpr hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), by rw [hft_eq]; exact hft⟩,
    fun ℓ hs => by rw [hft_eq] at hs; exact hS ℓ hs,
    fun ℓ v_shr hf => hval ℓ v_shr ((hfind_rem ℓ).symm.trans hf),
    hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ),
    fun ℓ ℓ_pl hLe => by
      rcases (hL_ext ℓ ℓ_pl hLe).1 with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
        have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
        subst hBA; rw [hA_no_loan ℓ] at hc; cases hc⟩

private def FindSharedLoanCompat (ρ : HLLCEnv) (Ω_l Ω_r : State) : Prop :=
  (∀ ℓ_out v_out ℓ_in, Ω_l.findSharedLoanVal? ℓ_out = some v_out →
    v_out.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out', Ω_r.findSharedLoanVal? ℓ_out = some v_out' ∧ v_out'.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ_out v_out' ℓ_in, Ω_r.findSharedLoanVal? ℓ_out = some v_out' →
    v_out'.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out, Ω_l.findSharedLoanVal? ℓ_out = some v_out ∧ v_out.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ v_shr', Ω_r.findSharedLoanVal? ℓ = some v_shr' →
    ∃ v_shr, Ω_l.findSharedLoanVal? ℓ = some v_shr ∧
      ∀ {L S u_pl hv_s}, ValMatchesLLBC L S ρ v_shr u_pl hv_s → ValMatchesLLBC L S ρ v_shr' u_pl hv_s)

private theorem FindSharedLoanCompat.of_eq {ρ : HLLCEnv} {Ω_l Ω_r : State}
    (h : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ) :
    FindSharedLoanCompat ρ Ω_l Ω_r :=
  ⟨fun ℓ_out v_out _ hf hcs => ⟨v_out, (h ℓ_out).trans hf, hcs⟩,
   fun ℓ_out v_out' _ hf hcs => ⟨v_out', (h ℓ_out).symm.trans hf, hcs⟩,
   fun ℓ v_shr' hf => ⟨v_shr', (h ℓ).symm.trans hf, id⟩⟩

private theorem regionAbs_containsLoan_iff_parts (A : RegionAbs) (ℓ : Loan) :
    A.containsLoan ℓ = Bool.true ↔
      A.containsLoanShr ℓ = Bool.true ∨ A.containsBorrowShrRes ℓ = Bool.true ∨
      A.containsLoanMut ℓ = Bool.true ∨ A.containsBorrowMut ℓ = Bool.true := by
  simp only [RegionAbs.containsLoan, RegionAbs.containsLoanShr, RegionAbs.containsBorrowShrRes,
    RegionAbs.containsLoanMut, RegionAbs.containsBorrowMut, List.any_eq_true]
  have hv : ∀ v : Val, v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨ v.containsBorrowMut ℓ = Bool.true := by
    intro v; induction v <;> simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut] <;> grind
  constructor
  · rintro ⟨w, hw, hc⟩
    rcases (hv w).mp hc with h1 | h2 | h3 | h4
    · exact .inl ⟨w, hw, h1⟩
    · exact .inr (.inl ⟨w, hw, h2⟩)
    · exact .inr (.inr (.inl ⟨w, hw, h3⟩))
    · exact .inr (.inr (.inr ⟨w, hw, h4⟩))
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨w, hw, h⟩) <;>
      exact ⟨w, hw, (hv w).mpr (by simp [h])⟩

private theorem absBorrowMutPayloadOK_containsBorrowMut_false {z : Val}
    (hz : absBorrowMutPayloadOK z = Bool.true) (ℓ : Loan) : z.containsBorrowMut ℓ = Bool.false := by
  induction z with
  | pair a b iha ihb =>
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hz
    simp [Val.containsBorrowMut, iha hz.1, ihb hz.2]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hz
  | _ => simp_all [absBorrowMutPayloadOK, Val.containsBorrowMut]

private theorem val_containsBorrowMut_iff_activeBorrowMutTys {v : Val}
    (hnn : absValNoNestedRef v = Bool.true) (ℓ : Loan) :
    v.containsBorrowMut ℓ = Bool.true ↔ ∃ τ, (ℓ, τ) ∈ activeBorrowMutTys v := by
  induction v with
  | borrowMut ℓ' z _ =>
    have hz := absBorrowMutPayloadOK_containsBorrowMut_false (z := z) hnn ℓ
    simp only [Val.containsBorrowMut, activeBorrowMutTys, hz, Bool.or_false, beq_iff_eq,
      List.mem_singleton, Prod.mk.injEq]
    exact ⟨fun h => ⟨z.ty, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  | pair a b iha ihb =>
    simp only [absValNoNestedRef, Bool.and_eq_true] at hnn
    simp only [Val.containsBorrowMut, activeBorrowMutTys, Bool.or_eq_true, List.mem_append,
      iha hnn.1, ihb hnn.2]
    exact ⟨fun h => h.elim (fun ⟨τ, ht⟩ => ⟨τ, .inl ht⟩) (fun ⟨τ, ht⟩ => ⟨τ, .inr ht⟩),
           fun ⟨τ, ht⟩ => ht.elim (fun h => .inl ⟨τ, h⟩) (fun h => .inr ⟨τ, h⟩)⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hnn
  | _ => simp [Val.containsBorrowMut, activeBorrowMutTys]

private theorem stateRel_updateAbsVals_agree_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hnnA : ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hwf' : ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ)
    (hcompat : FindSharedLoanCompat ρ Ω_l (Ω_l.updateAbsVals A.absId vals'))
    (hagree_step : ∀ {S}, ShrCtxLocalEvalAgree qTargets Ω_l ρ S →
      ShrCtxLocalEvalAgree qTargets (Ω_l.updateAbsVals A.absId vals') ρ S)
    (htrip : ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId vals') ρ := by
  have hmem := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with vals := vals' }
  have hlmut_eq : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ := by
    have hiff : ∀ B : RegionAbs, ∀ ℓ, B.containsLoanMut ℓ = Bool.true ↔
        ∃ τ, (ℓ, τ) ∈ regionAbsLoanMutTys B := by
      intro B ℓ; simp only [RegionAbs.containsLoanMut, regionAbsLoanMutTys, List.any_eq_true, List.mem_flatMap]
      have hv : ∀ v : Val, v.containsLoanMut ℓ = Bool.true ↔ ∃ τ, (ℓ, τ) ∈ activeLoanMutTys v := by
        intro v; induction v with
        | loanMut ℓ' τ' =>
          simp only [Val.containsLoanMut, activeLoanMutTys, beq_iff_eq, List.mem_singleton,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨τ', h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
        | pair a b iha ihb =>
          simp only [Val.containsLoanMut, activeLoanMutTys, Bool.or_eq_true, List.mem_append, iha, ihb]
          exact ⟨fun h => h.elim (fun ⟨τ, ht⟩ => ⟨τ, .inl ht⟩) (fun ⟨τ, ht⟩ => ⟨τ, .inr ht⟩),
                 fun ⟨τ, ht⟩ => ht.elim (fun h => .inl ⟨τ, h⟩) (fun h => .inr ⟨τ, h⟩)⟩
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
        | _ => simp [Val.containsLoanMut, activeLoanMutTys]
      exact ⟨fun ⟨w, hw, hc⟩ => let ⟨τ, ht⟩ := (hv w).mp hc; ⟨τ, w, hw, ht⟩,
             fun ⟨τ, w, hw, ht⟩ => ⟨w, hw, (hv w).mpr ⟨τ, ht⟩⟩⟩
    intro ℓ; apply Bool.eq_iff_iff.mpr; rw [hiff A' ℓ, hiff A ℓ, hmut]
  have hnnA' : ∀ w ∈ A'.vals, absValNoNestedRef w = Bool.true :=
    hwf'.noNestedRef.2 A' (List.mem_map.mpr ⟨A, hmem, by simp [A']⟩)
  have hbmut_eq : ∀ ℓ, A'.containsBorrowMut ℓ = A.containsBorrowMut ℓ := by
    have hiff : ∀ B : RegionAbs, (∀ w ∈ B.vals, absValNoNestedRef w = Bool.true) → ∀ ℓ,
        B.containsBorrowMut ℓ = Bool.true ↔ ∃ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys B := by
      intro B hB ℓ
      simp only [RegionAbs.containsBorrowMut, regionAbsBorrowMutTys, List.any_eq_true, List.mem_flatMap]
      exact ⟨fun ⟨w, hw, hc⟩ =>
               let ⟨τ, ht⟩ := (val_containsBorrowMut_iff_activeBorrowMutTys (hB w hw) ℓ).mp hc
               ⟨τ, w, hw, ht⟩,
             fun ⟨τ, w, hw, ht⟩ =>
               ⟨w, hw, (val_containsBorrowMut_iff_activeBorrowMutTys (hB w hw) ℓ).mpr ⟨τ, ht⟩⟩⟩
    intro ℓ; apply Bool.eq_iff_iff.mpr; rw [hiff A' hnnA' ℓ, hiff A hnnA ℓ, hbor]
  have hloan_eq : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
    apply Bool.eq_iff_iff.mpr
    rw [regionAbs_containsLoan_iff_parts, regionAbs_containsLoan_iff_parts,
      hlshr ℓ, hbshr ℓ, hlmut_eq ℓ, hbmut_eq ℓ]
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, _⟩, Hst⟩
  icases (OwnStateWith.updateAbsVals hmem) $$ Hst with ⟨HA, Hpool, Hclose⟩
  irevert HA; dsimp only [OwnAbsEntry]
  iintro ⟨#HagA, %v_back, %rawHeld, ⟨%hvb, %hq_req⟩, Hraw, Hinterp⟩
  have hout_id : (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) = fracsOut :=
    funext fun a => by by_cases h : a = A.absId <;> simp [h]
  have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId vals').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId vals'
  have hall_abs : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := by
    clear hpool_res hshr_e hshr_a hqt hS hval hagree hq_req hL_ext
    suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        ∀ B₀ ∈ abs, B₀.absId = A.absId → B₀ = A from h hnd hmem
    intro abs hnd' hm' B₀ hB₀ hBid
    induction abs with
    | nil => cases hm'
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd' hm' hB₀
      rcases hB₀ with rfl | hB₀ <;> rcases hm' with rfl | hm'
      · rfl
      · exact False.elim (hnd'.1 (hBid ▸ List.mem_map_of_mem hm'))
      · exact False.elim (hnd'.1 (hBid.symm ▸ List.mem_map_of_mem hB₀))
      · exact ih hnd'.2 hm' hB₀
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_, fun h => h.imp id fun ⟨B₀, hB₀, hc⟩ => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; rw [hBA] at hc; simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact ⟨A, hmem, (hlshr ℓ) ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B₀, hB₀, hc⟩
    · by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
        exact ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hlshr ℓ).symm ▸ hc⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_, fun h => h.imp id fun ⟨B₀, hB₀, hc⟩ => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; rw [hBA] at hc; simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact ⟨A, hmem, (hbshr ℓ) ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B₀, hB₀, hc⟩
    · by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
        exact ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hbshr ℓ).symm ▸ hc⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, uMap, fracsEnv, loanFracsEnv,
    (fun a => if a == A.absId then fracsReq A.absId else fracsReq a),
    (fun a => if a == A.absId then fracsOut A.absId else fracsOut a),
    f_pool, ls_pool
  iapply Hclose $$ %vals' %(fracsReq A.absId) %(fracsOut A.absId) %f_pool %ls_pool [] [Hraw Hinterp] Hpool
  · ipureintro
    simp only [hout_id, hfold_out]
    refine ⟨hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      hshr_e,
      fun ℓ B hB hc => ?_,
      fun ℓ q hq => ⟨(hcbor_eq ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hclshr_eq ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
      hS,
      fun ℓ v_shr' hf' => ?_,
      hagree_step hagree,
      fun ℓ ℓ_pl hLe => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ A hmem ((hlshr ℓ) ▸ hc)
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hB₀ hc
    · obtain ⟨v_shr, hf, hmv⟩ := hcompat.2.2 ℓ v_shr' hf'
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns_u, hmv hm⟩
    · obtain ⟨hcl, hnshr, hnmut, _⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_⟩
      · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
        · exact .inl hE
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
            exact .inr ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hloan_eq ℓ).symm ▸ hc⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
      · rw [hlshr ℓ]; exact Bool.eq_false_iff.mpr fun h => hnshr (.inr ⟨A, hmem, h⟩)
      · rw [hlmut_eq ℓ]; exact Bool.eq_false_iff.mpr fun h => hnmut (.inr ⟨A, hmem, h⟩)
  · ihave HA' : OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A' $$ [Hraw Hinterp]
    · iapply (OwnAbsEntry.congr_abs (A := A) (A' := A') rfl hmut hbor hbshr
        (fun ℓ hs => by rw [hlshr ℓ]; exact hq_req ℓ hs) htrip)
      dsimp only [OwnAbsEntry]; isplitl []; · iexact HagA
      iexists v_back, rawHeld
      isplitl []; · ipureintro; exact ⟨hvb, hq_req⟩
      · iframe Hraw Hinterp
    irevert HA'; dsimp only [OwnAbsEntry]; iintro HA'; iexact HA'

private theorem stateRel_updateAbsVals_congr_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hnnA : ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hwf' : ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ)
    (hfind : ∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ))
    (htrip : ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId vals') ρ := by
  have hnd : (Ω_l.abs.map RegionAbs.absId).Nodup := by
    have hmap : List.map RegionAbs.absId (Ω_l.updateAbsVals A.absId vals').abs =
        List.map RegionAbs.absId Ω_l.abs := by
      simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun B _ => ?_
      dsimp only [Function.comp_def]
      cases h : B.absId == A.absId
      · simp
      · simp [beq_iff_eq.mp h]
    exact hmap ▸ hwf'.wf.allUniqueAbs
  have hfind_st := findSome?_updateAbsVals_eq hnd (List.mem_of_find?_eq_some hA) hfind
  exact stateRel_updateAbsVals_agree_sound hA hnnA hwf' hmut hbor hbshr hlshr
    (FindSharedLoanCompat.of_eq hfind_st)
    (fun hagree => hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)) htrip

private theorem findSome?_append_middle_none {α β : Type} (f : α → Option β) (xs ys : List α) {z : α}
    (hz : f z = none) : (xs ++ [z] ++ ys).findSome? f = (xs ++ ys).findSome? f := by
  induction xs with
  | nil => simp [hz]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem findSome?_append_middle_two {α β : Type} (f : α → Option β) (xs ys : List α) {a b : α}
    (hb : f b = none) : (xs ++ [a, b] ++ ys).findSome? f = (xs ++ [a] ++ ys).findSome? f := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.findSome?]
    cases f a with
    | none => simp [hb]
    | some _ => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem findSome?_append_middle_congr {α β : Type} (f : α → Option β) (xs ys : List α) {a b : α}
    (hab : f a = f b) : (xs ++ [a] ++ ys).findSome? f = (xs ++ [b] ++ ys).findSome? f := by
  induction xs with
  | nil => simp only [List.nil_append, List.singleton_append, List.findSome?, hab]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem val_props_of_hasNoBorrows {v : Val} (h : v.hasNoBorrows = Bool.true) :
    activeBorrowMutTys v = [] ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [activeBorrowMutTys, Val.containsBorrowShrRes]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at h
    obtain ⟨a₀, b₀⟩ := ih₀ h.1; obtain ⟨a₁, b₁⟩ := ih₁ h.2
    exact ⟨by simp [activeBorrowMutTys, a₀, a₁], fun ℓ => by simp [Val.containsBorrowShrRes, b₀, b₁]⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    obtain ⟨a, b⟩ := ih h
    exact ⟨a, fun ℓ => by simpa [Val.containsBorrowShrRes] using b ℓ⟩
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [Val.hasNoBorrows] at h

private theorem val_props_of_hasNoLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.findSharedLoan? ℓ = none) := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ =>
    simp [activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes, Val.containsLoanShr, Val.findSharedLoan?]
  | left _ _ ih | right _ _ ih =>
    obtain ⟨a, b, c, d, e⟩ := ih h; exact ⟨a, b, c, d, e⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    obtain ⟨a₀, b₀, c₀, d₀, e₀⟩ := ih₀ h.1; obtain ⟨a₁, b₁, c₁, d₁, e₁⟩ := ih₁ h.2
    exact ⟨by simp [activeLoanMutTys, a₀, a₁], by simp [activeBorrowMutTys, b₀, b₁],
      fun ℓ => by simp [Val.containsBorrowShrRes, c₀, c₁],
      fun ℓ => by simp [Val.containsLoanShr, d₀, d₁],
      fun ℓ => by simp [Val.findSharedLoan?, e₀, e₁]⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h

theorem stateRel_absClearValue_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hno : v.hasNoLoansOrBorrows = Bool.true) (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  obtain ⟨hlm, hbm, hbr, hls, hfl⟩ := val_props_of_hasNoLoansOrBorrows hno
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absClearValue hA hno hvals huniq) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, hlm]
  · simp [regionAbsBorrowMutTys, hvals, hbm]
  · intro ℓ; simp [RegionAbs.containsBorrowShrRes, hvals, hbr ℓ]
  · intro ℓ; simp [RegionAbs.containsLoanShr, hvals, hls ℓ]
  · intro ℓ; rw [hvals]; exact (findSome?_append_middle_none _ pre suf (hfl ℓ)).symm
  · rw [hvals]
    exact NestedShrTriple.of_mem fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h

theorem stateRel_absEndDupSharedBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ := by
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absEndDupSharedBorrow hA hvals hloan huniq) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys]
  · intro ℓ'; simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes]
  · intro ℓ'; simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  · intro ℓ'; rw [hvals]; exact (findSome?_append_middle_two _ pre suf rfl).symm
  · rw [hvals]
    exact NestedShrTriple.middle (mid := [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂]) (mid' := [.borrowShr ℓ τ₁])
      fun z hz => ⟨z, by simp only [List.mem_singleton] at hz; subst hz; simp, fun _ _ _ h => h⟩

theorem stateRel_absDeconstructPair_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hno₀ : v₀.hasNoBorrows = Bool.true) (hno₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ := by
  obtain ⟨hbm₀, hbr₀⟩ := val_props_of_hasNoBorrows hno₀
  obtain ⟨hbm₁, hbr₁⟩ := val_props_of_hasNoBorrows hno₁
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absDeconstructPair hA hvals hno₀ hno₁ huniq) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys, hbm₀, hbm₁]
  · intro ℓ; simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes, hbr₀ ℓ, hbr₁ ℓ]
  · intro ℓ; simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr, Bool.or_assoc]
  · intro ℓ; rw [hvals]; clear hvals
    induction pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.findSome?, Val.findSharedLoan?]
      cases v₀.findSharedLoan? ℓ with
      | some _ => rfl
      | none => cases v₁.findSharedLoan? ℓ <;> rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.findSome?] at ih ⊢
      cases x.findSharedLoan? ℓ with
      | none => exact ih
      | some _ => rfl
  · rw [hvals]
    exact NestedShrTriple.middle (mid := [.pair v₀ v₁]) (mid' := [v₀, v₁]) fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨.pair z v₁, List.mem_singleton.mpr rfl, fun _ _ _ h => .inl h⟩
      · rw [List.mem_singleton] at hz; subst hz
        exact ⟨.pair v₀ z, List.mem_singleton.mpr rfl, fun _ _ _ h => .inr h⟩

theorem stateRel_absDeconstructSum_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hw_eq : w = .left v τ ∨ w = .right v τ) (hvals : A.vals = pre ++ [w] ++ suf)
    (hno : v.hasNoBorrows = Bool.true) (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ := by
  obtain ⟨hbm, hbr⟩ := val_props_of_hasNoBorrows hno
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absDeconstructSum hA hw_eq hvals hno huniq) ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hw_eq with rfl | rfl <;> simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · rcases hw_eq with rfl | rfl <;> simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys, hbm]
  · intro ℓ; rcases hw_eq with rfl | rfl <;> simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes, hbr ℓ]
  · intro ℓ; rcases hw_eq with rfl | rfl <;> simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  · intro ℓ; rw [hvals]
    exact findSome?_append_middle_congr _ pre suf (by rcases hw_eq with rfl | rfl <;> rfl)
  · rw [hvals]
    exact NestedShrTriple.middle (mid := [w]) (mid' := [v]) fun z hz => by
      rw [List.mem_singleton] at hz; subst hz
      exact ⟨w, List.mem_singleton.mpr rfl, fun _ _ _ h => by rcases hw_eq with rfl | rfl <;> exact h⟩

theorem llbcVal_update_self_of_lookup {v u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) : v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp [LLBC.Val.lookup] at hlook; simp [LLBC.Val.update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] <;>
      split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_›

private theorem val_containsLoanShr_false_of_no {u : Val} (h : valHasNoLoanShr u = Bool.true) :
    ∀ ℓ', u.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
  induction u <;> simp_all [Val.containsLoanShr, valHasNoLoanShr]

theorem val_isBot_eq_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hb : w.isBot = u.isBot) :
    v_r'.isBot = v_r.isBot := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · cases hvl; cases hvu; exact hb
  · rw [Val.update_prepend] at hvu
    cases v_r <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hvu <;>
      try contradiction
    all_goals rcases hvu with ⟨_, _, rfl⟩; rfl

private theorem val_prop_eq_of_update_self {p : Val → Bool} {v_r v_r' u w : Val} {vh : ValHole}
    (hp : ∀ {x x' b : Val} {vh₀ : ValHole}, x.update vh₀ b = some x' → p x' = Bool.true →
      p x = Bool.true ∨ p b = Bool.true)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : p w = p u) (huf : p u = Bool.false) :
    p v_r' = p v_r := by
  have hwf_f : p w = Bool.false := heq.trans huf
  have hvu_rev : v_r'.update vh u = some v_r := by
    rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  cases h₁ : p v_r' <;> cases h₂ : p v_r
  · rfl
  · rcases hp hvu_rev h₂ with h | h <;> simp_all
  · rcases hp hvu h₁ with h | h <;> simp_all
  · rfl

theorem val_containsBorrowShrRes_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ) :
    v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsBorrowShrRes] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsBorrowShrRes, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsBorrowShrRes, ih₁ hvl hup]

private theorem ownShrPayload_congr_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v_r v_r' u w : Val} {vh : ValHole}
    (hshr : ∀ {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) L S ρ q a fb fl u u_llbc hu ⊢
        OwnShrPayload L S ρ q a fb fl w u_llbc hu)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    ∀ {q a fb fl v_llbc hv},
      OwnShrPayload (GF := GF) L S ρ q a fb fl v_r v_llbc hv ⊢
        OwnShrPayload L S ρ q a fb fl v_r' v_llbc hv := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%vl₀, %τ₁', %hv₀, %hp, Htag, Hz, Hpad⟩
      iexists vl₀, τ₁', hv₀; isplitl []; · ipureintro; exact hp
      iframe Htag Hpad; iapply (ih hvl hup) $$ Hz
  | right z τ₀ ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%vl₀, %τ₀', %hv₀, %hp, Htag, Hz, Hpad⟩
      iexists vl₀, τ₀', hv₀; isplitl []; · ipureintro; exact hp
      iframe Htag Hpad; iapply (ih hvl hup) $$ Hz
  | borrowMut ℓ₀ z ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%a', %vi, %hp, Haddr, Hc, Hz⟩
      iexists a', vi; isplitl []; · ipureintro; exact hp
      iframe Haddr Hc; iapply (ih hvl hup) $$ Hz
  | loanShr ℓ₀ z ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%qk, %qo, %vi, %fli, %hp, Haddr, Hz⟩
      iexists qk, qo, vi, fli; isplitl []; · ipureintro; exact hp
      iframe Haddr; iapply (ih hvl hup) $$ Hz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        dsimp only [OwnShrPayload]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₁; iapply (ih₀ hvl hup) $$ H₀
      · rcases hvu with ⟨z₁', hup, rfl⟩
        dsimp only [OwnShrPayload]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₀; iapply (ih₁ hvl hup) $$ H₁

private theorem ownValLoanFrac_congr_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v_r v_r' u w : Val} {vh : ValHole}
    (hvlf : ∀ {fb fl u_llbc hu},
      OwnValLoanFrac (GF := GF) L S ρ fb fl u u_llbc hu ⊢
        OwnValLoanFrac L S ρ fb fl w u_llbc hu)
    (hshr : ∀ {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) L S ρ q a fb fl u u_llbc hu ⊢
        OwnShrPayload L S ρ q a fb fl w u_llbc hu)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    ∀ {fb fl v_llbc hv},
      OwnValLoanFrac (GF := GF) L S ρ fb fl v_r v_llbc hv ⊢
        OwnValLoanFrac L S ρ fb fl v_r' v_llbc hv := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vl₀, %τ₁', %hv₀, %hp, Hz⟩
      iexists vl₀, τ₁', hv₀; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | right z τ₀ ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vl₀, %τ₀', %hv₀, %hp, Hz⟩
      iexists vl₀, τ₀', hv₀; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | borrowMut ℓ₀ z ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vi, %hp, Hz⟩
      iexists vi; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | loanShr ℓ₀ z _ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%qk, %qo, %a, %vi, %fli, %hp, Haddr, Hz⟩
      iexists qk, qo, a, vi, fli; isplitl []; · ipureintro; exact hp
      iframe Haddr; iapply (ownShrPayload_congr_at_hole hshr hvl hup) $$ Hz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        dsimp only [OwnValLoanFrac]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₁; iapply (ih₀ hvl hup) $$ H₀
      · rcases hvu with ⟨z₁', hup, rfl⟩
        dsimp only [OwnValLoanFrac]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₀; iapply (ih₁ hvl hup) $$ H₁

private theorem val_containsLoan_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoan ℓ = u.containsLoan ℓ) :
    v_r'.containsLoan ℓ = v_r.containsLoan ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoan] using ih hvl hup
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoan, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoan, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoan, ih₁ hvl hup]

private theorem val_containsLoanMut_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoanMut ℓ = u.containsLoanMut ℓ) :
    v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanMut] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanMut, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanMut, ih₁ hvl hup]

private theorem stateRel_nonAbs_val_congr_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (hwf' : ReorgWF Ω_r ρ)
    (hu_nl : valHasNoLoanShr u = Bool.true)
    (hw_nl : valHasNoLoanShr w = Bool.true)
    (hw_bot : w.isBot = u.isBot)
    (hw_br : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hw_loan : ∀ ℓ, w.containsLoan ℓ = u.containsLoan ℓ)
    (hw_lm : ∀ ℓ, w.containsLoanMut ℓ = u.containsLoanMut ℓ)
    (hw_nobm : valHasNoBorrowMutAndLoans u = Bool.true → valHasNoBorrowMutAndLoans w = Bool.true)
    (hcompat : FindSharedLoanCompat ρ Ω_l Ω_r)
    (hagree_upd : ∀ {S}, ShrCtxLocalEvalAgree qTargets Ω_l ρ S → ShrCtxLocalEvalAgree qTargets Ω_r ρ S)
    (hvlf : ∀ {L S fb fl u_llbc hu},
      OwnValLoanFrac (GF := GF) L S ρ fb fl u u_llbc hu ⊢
        OwnValLoanFrac L S ρ fb fl w u_llbc hu)
    (hshr : ∀ {L S q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) L S ρ q a fb fl u u_llbc hu ⊢
        OwnShrPayload L S ρ q a fb fl w u_llbc hu) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hbot_eq : v_r'.isBot = v_r.isBot := val_isBot_eq_of_update hvl hvu hw_bot
  have hcs_eq : ∀ ℓ', v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ' := fun ℓ' =>
    val_prop_eq_of_update_self (fun hup hc => containsLoanShr_of_val_update hup hc) hvl hvu
      ((val_containsLoanShr_false_of_no hw_nl ℓ').trans (val_containsLoanShr_false_of_no hu_nl ℓ').symm)
      (val_containsLoanShr_false_of_no hu_nl ℓ')
  have hbr_eq : ∀ ℓ', v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ' :=
    fun ℓ' => val_containsBorrowShrRes_of_update hvl hvu (hw_br ℓ')
  have hloan_eq : ∀ ℓ', v_r'.containsLoan ℓ' = v_r.containsLoan ℓ' :=
    fun ℓ' => val_containsLoan_of_update hvl hvu (hw_loan ℓ')
  have hlm_eq : ∀ ℓ', v_r'.containsLoanMut ℓ' = v_r.containsLoanMut ℓ' :=
    fun ℓ' => val_containsLoanMut_of_update hvl hvu (hw_lm ℓ')
  have hclshr_st : ∀ ℓ, (Ω_l.set id v_r').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ =>
    ⟨fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, (hcs_eq ℓ) ▸ hs⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact ⟨id', z', hg', hs⟩) (fun h => h),
     fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [hget] at hg'; cases hg'; exact ⟨id', v_r', State.set_self .., (hcs_eq ℓ).symm ▸ hs⟩
      · exact ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hs⟩) (fun h => h)⟩
  have hcbor_st : ∀ ℓ, (Ω_l.set id v_r').containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ =>
    ⟨fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, (hbr_eq ℓ) ▸ hs⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact ⟨id', z', hg', hs⟩) (fun h => h),
     fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [hget] at hg'; cases hg'; exact ⟨id', v_r', State.set_self .., (hbr_eq ℓ).symm ▸ hs⟩
      · exact ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hs⟩) (fun h => h)⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, _⟩, Hst⟩
  icases (OwnStateWith.focus_id_update_acc hget) $$ Hst with ⟨Hid, Hclose_st⟩
  icases OwnIdEntry.open_raw $$ Hid with
    ⟨%v_llbc, %hv_r, %loc?, ⟨_, _, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
  ihave Hvf' : OwnValLoanFrac L S ρ (fracsEnv id) (loanFracsEnv id) v_r' v_llbc hv_r $$ [Hvf]
  · iapply (ownValLoanFrac_congr_at_hole hvlf hshr hvl hvu) $$ Hvf
  ihave Hid' : OwnIdEntry L S ρ uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') id v_r' $$ [Hclose_id Hpt Hvf']
  · iapply Hclose_id $$ %v_r' %v_llbc %hv_r %(fracsEnv id) %(loanFracsEnv id) [] Hpt Hvf'
    ipureintro
    exact ⟨fun hn => hρ_r (hbot_eq ▸ hn),
      fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn)
        (hw_nobm (valHasNoBorrowMutAndLoans_of_lookup (hno_r hn) hvl)) hvu⟩
  have hfold_eq : foldEnvFrac (Ω_l.set id v_r').env
      (fun id' => if (id' == id) = true then fracsEnv id else fracsEnv id') =
      foldEnvFrac Ω_l.env fracsEnv := by
    dsimp only [State.set]
    rw [foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget, ← foldEnvFrac_delete fracsEnv hget]
  have hfold_loan_eq : foldEnvFrac (Ω_l.set id v_r').env
      (fun id' => if (id' == id) = true then loanFracsEnv id else loanFracsEnv id') =
      foldEnvFrac Ω_l.env loanFracsEnv := by
    dsimp only [State.set]
    rw [foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget, ← foldEnvFrac_delete loanFracsEnv hget]
  ihave Hout : (|={E}=> OwnStateWith E prog_hllc L S uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id')
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext (Ω_l.set id v_r') ρ) $$ [Hclose_st Hid']
  · iapply Hclose_st $$ %v_r' %(fracsEnv id) %(loanFracsEnv id) %uMap %bMap %f_pool %ls_pool [] [] Hid'
    · ipureintro
      simp only [hfold_eq, hfold_loan_eq]
      refine ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, hls, hcov,
        fun ℓ hc => hpool_res ℓ ((hclshr_st ℓ).mp hc),
        fun ℓ ⟨id', z', hg', hcs⟩ => ?_,
        hshr_a,
        fun ℓ q hq => ⟨(hcbor_st ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hclshr_st ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
        hS,
        fun ℓ v_shr' hf' => ?_,
        hagree_upd hagree,
        fun ℓ ℓ_pl hLe => ?_⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; exact hshr_e ℓ ⟨id', v_r, hget, (hcs_eq ℓ) ▸ hcs⟩
        · rw [State.set_ne _ _ hid'] at hg'; exact hshr_e ℓ ⟨id', z', hg', hcs⟩
      · obtain ⟨v_shr, hf, hmv⟩ := hcompat.2.2 ℓ v_shr' hf'
        obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
        exact ⟨u_pl, hv_s, hSℓ, hns_u, hmv hm⟩
      · obtain ⟨hcl, hnshr, hnmut, _⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, ?_, ?_⟩
        · rcases hcl with ⟨id', z', hg', hc⟩ | hA
          · by_cases hid' : id' = id
            · subst hid'; rw [hget] at hg'; cases hg'
              exact .inl ⟨id', v_r', State.set_self .., (hloan_eq ℓ).symm ▸ hc⟩
            · exact .inl ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hc⟩
          · exact .inr hA
        · rw [hcs_eq ℓ]; exact Bool.eq_false_iff.mpr fun hc => hnshr (.inl ⟨id, v_r, hget, hc⟩)
        · rw [hlm_eq ℓ]; exact Bool.eq_false_iff.mpr fun hc => hnmut (.inl ⟨id, v_r, hget, hc⟩)
    · iintro Hp; imodintro; iexact Hp
  imod Hout with Hout; imodintro
  isplitl []; · ipureintro; exact hwf'
  · iexists L, S, uMap, _, _, fracsReq, fracsOut, f_pool, ls_pool; iexact Hout

private theorem findSharedLoan?_eq_none_of_contains_false {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.false) : v.findSharedLoan? ℓ = none :=
  Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false h)

private theorem containsLoanShr_false_of_findSharedLoan?_eq_none {v : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = none) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | loanShr ℓ₀ v₀ ih =>
    simp only [Val.findSharedLoan?] at h; split at h
    · cases h
    · rename_i hne
      simp only [Val.containsLoanShr, ih h, Bool.or_false, beq_eq_false_iff_ne]
      exact fun heq => hne (by simp [heq])
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at h; cases h
    | none => rw [h₀] at h; simp [Val.containsLoanShr, ih₀ h₀, ih₁ h]

private theorem val_findSharedLoan?_of_update_no_loanShr {v_r v_r' u w w_s : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : u.containsLoanShr ℓ' = Bool.false) (hcw : w.containsLoanShr ℓ' = Bool.false)
    (hf : v_r.findSharedLoan? ℓ' = some w_s) :
    v_r'.findSharedLoan? ℓ' = some w_s ∨
      ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
        v_r'.findSharedLoan? ℓ' = some w_s' := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hvl hup hf
  | loanShr ℓ₀ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      simp only [Val.findSharedLoan?] at hf ⊢
      split at hf
      · rename_i hbeq; cases hf
        exact .inr ⟨vh', z', hvl, hup, by simp [hbeq]⟩
      · rename_i hbeq
        rcases ih hvl hup hf with heq | ⟨vh'', w_s', hl', hu', hf'⟩
        · exact .inl (by simp [hbeq, heq])
        · exact .inr ⟨vh'', w_s', hl', hu', by simp [hbeq, hf']⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hf ⊢
        cases hz₀ : z₀.findSharedLoan? ℓ' with
        | some w₀ =>
          rw [hz₀] at hf; cases hf
          rcases ih₀ hvl hup hz₀ with heq | ⟨vh'', w_s', hl', hu', hf'⟩
          · exact .inl (by simp [heq])
          · exact .inr ⟨vh'', w_s', hl', hu', by simp [hf']⟩
        | none =>
          rw [hz₀] at hf
          have hz₀' : z₀'.findSharedLoan? ℓ' = none := by
            refine findSharedLoan?_eq_none_of_contains_false ?_
            cases hc : z₀'.containsLoanShr ℓ' with
            | false => rfl
            | true =>
              rcases containsLoanShr_of_val_update hup hc with hc₀ | hcw'
              · rw [containsLoanShr_false_of_findSharedLoan?_eq_none hz₀] at hc₀; cases hc₀
              · rw [hcw] at hcw'; cases hcw'
          exact .inl (by simp [hz₀', hf])
      · rcases hvu with ⟨z₁', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hf ⊢
        cases hz₀ : z₀.findSharedLoan? ℓ' with
        | some w₀ => rw [hz₀] at hf; cases hf; exact .inl rfl
        | none =>
          rw [hz₀] at hf
          rcases ih₁ hvl hup hf with heq | ⟨vh'', w_s', hl', hu', hf'⟩
          · exact .inl (by simp [heq])
          · exact .inr ⟨vh'', w_s', hl', hu', by simp [hf']⟩

private theorem state_findSharedLoanVal?_of_update_no_loanShr
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (_hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s, Ω.findSharedLoanVal? ℓ' = some w_s →
      Ω'.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω'.findSharedLoanVal? ℓ' = some w_s' := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  intro ℓ' w_s hfw
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ')] at hfw
  rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · by_cases hid : id₀ = id
    · subst hid; rw [hg₀] at hget; cases hget
      rcases val_findSharedLoan?_of_update_no_loanShr hvl hvu (hcu ℓ') (hcw ℓ') hfz with
        heq | ⟨vh', w_s', hl'', hu'', hf''⟩
      · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', State.set_self Ω id₀ v_r', heq⟩))
      · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', State.set_self Ω id₀ v_r', hf''⟩)⟩
    · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
        (.inl ⟨id₀, z₀, by rw [State.set_ne Ω v_r' hid]; exact hg₀, hfz⟩))
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem evalVal_not_lookup_bot {Ω : State} {ρ : HLLCEnv} {w_s : Val} {vh : ValHole} {τ : Ty}
    {hv : HLLC.Val} (hlk : w_s.lookup vh = some (.bot τ)) (hev : EvalVal Ω ρ w_s (some hv)) :
    False := by
  suffices h : ∀ hv?, EvalVal Ω ρ w_s hv? → ∀ {hv}, hv? = some hv → w_s.lookup vh = some (.bot τ) → False from
    h (some hv) hev rfl hlk
  clear hev hlk hv
  intro hv? hev
  induction hev generalizing vh with
  | lit _ | sym _ _ | borrowShr _ _ _ | borrowRes _ _ _ =>
    intro _ _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | bot _ | loanMut _ _ | ignored _ => intro _ heq; cases heq
  | @left z _ hv₀? _ ih | @right z _ hv₀? _ ih =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      cases hv₀? <;> cases heq; exact ih rfl hlk
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih heq hlk
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · cases hv₀? <;> cases hv₁? <;> simp [pairHLLCOpt] at heq; exact ih₀ rfl hlk
      · cases hv₀? <;> cases hv₁? <;> simp [pairHLLCOpt] at heq; exact ih₁ rfl hlk

private theorem lookup_isPlainOrIgnored {z u : Val} {vh : ValHole}
    (hpi : z.isPlainOrIgnored = Bool.true) (hl : z.lookup vh = some u) :
    u.isPlainOrIgnored = Bool.true := by
  have hp : ∀ {a : Val} (vh' : ValHole), a.isPlainVal = Bool.true → a.lookup vh' = some u →
      u.isPlainVal = Bool.true := by
    intro a; induction a with
    | lit _ | sym _ _ =>
      intro vh' _ hl'
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
      · cases hl'; rfl
      · rw [Val.lookup_prepend] at hl'; cases δ₀ <;> cases hl'
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      intro _ h; cases h
    | left a _ ih | right a _ ih =>
      intro vh' ha hl'
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
      · cases hl'; exact ha
      · rw [Val.lookup_prepend] at hl'; cases δ₀ <;> simp only [Val.lookup] at hl' <;> try contradiction
        exact ih vh'' ha hl'
    | pair a₀ a₁ ih₀ ih₁ =>
      intro vh' ha hl'
      simp only [Val.isPlainVal, Bool.and_eq_true] at ha
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
      · cases hl'; simp [Val.isPlainVal, ha.1, ha.2]
      · rw [Val.lookup_prepend] at hl'; cases δ₀ <;> simp only [Val.lookup] at hl' <;> try contradiction
        · exact ih₀ vh'' ha.1 hl'
        · exact ih₁ vh'' ha.2 hl'
  cases z with
  | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; rfl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | _ =>
    have hu := hp vh hpi hl
    cases u <;> simp_all [Val.isPlainOrIgnored, Val.isPlainVal]

private theorem val_update_abs_props_eq {v_r v_r' u w : Val} {vh : ValHole}
    (hnn : absValNoNestedRef v_r = Bool.true) (hnotpi : absBorrowMutPayloadOK u = Bool.false)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hlm : activeLoanMutTys w = activeLoanMutTys u)
    (hbm : activeBorrowMutTys w = activeBorrowMutTys u)
    (hbr : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hls : ∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r ∧
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r ∧
    (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hnn hvl hup
  | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hnn hvl hup
  | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      simp only [absValNoNestedRef] at hnn
      rw [absBorrowMutPayloadOK_of_lookup hnn hvl] at hnotpi; cases hnotpi
  | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      obtain ⟨a, b, c, d⟩ := ih hnn hvl hup
      exact ⟨a, b, c, fun ℓ => by simp [Val.containsLoanShr, d ℓ]⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      simp only [absValNoNestedRef, Bool.and_eq_true] at hnn
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        obtain ⟨a, b, c, d⟩ := ih₀ hnn.1 hvl hup
        exact ⟨by simp [activeLoanMutTys, a], by simp [activeBorrowMutTys, b],
          fun ℓ => by simp [Val.containsBorrowShrRes, c ℓ], fun ℓ => by simp [Val.containsLoanShr, d ℓ]⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩
        obtain ⟨a, b, c, d⟩ := ih₁ hnn.2 hvl hup
        exact ⟨by simp [activeLoanMutTys, a], by simp [activeBorrowMutTys, b],
          fun ℓ => by simp [Val.containsBorrowShrRes, c ℓ], fun ℓ => by simp [Val.containsLoanShr, d ℓ]⟩

private theorem state_abs_findSharedLoanVal?_of_update_no_loanShr
    {Ω : State} {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s, Ω.findSharedLoanVal? ℓ' = some w_s →
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' := by
  intro ℓ' w_s hfw
  have hmemA := List.mem_of_find?_eq_some hA
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ')] at hfw
  rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · by_cases hBid : A₀.absId = A.absId
    · have hBA : A₀ = A := by
        suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
            A₀ ∈ abs → A₀ = A from h hall hmemA hA₀
        intro abs hnd hm hB; induction abs with
        | nil => cases hm
        | cons X xs ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hm hB
          rcases hB with rfl | hB <;> rcases hm with rfl | hm
          · rfl
          · exact False.elim (hnd.1 (hBid ▸ List.mem_map_of_mem hm))
          · exact False.elim (hnd.1 (hBid.symm ▸ List.mem_map_of_mem hB))
          · exact ih hnd.2 hm hB
      subst A₀
      let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
      have hmemA' : A' ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
        List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
      by_cases hji : j = idx
      · subst hji
        have hv_eq : A.vals[j] = v_r := by simpa [List.getElem?_eq_getElem hj_lt] using hidx
        rw [hv_eq] at hfz
        have hmem_v' : v_r' ∈ A'.vals := by
          refine List.mem_of_getElem? (i := j) ?_
          simp [A', hj_lt]
        rcases val_findSharedLoan?_of_update_no_loanShr hvl hvu (hcu ℓ') (hcw ℓ') hfz with
          heq | ⟨vh', w_s', hl'', hu'', hf''⟩
        · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A', hmemA', v_r', hmem_v', heq⟩))
        · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
            (.inr ⟨A', hmemA', v_r', hmem_v', hf''⟩)⟩
      · have hmem_z : A.vals[j] ∈ A'.vals := by
          refine List.mem_of_getElem? (i := j) ?_
          simp [A', List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj_lt]
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A', hmemA', A.vals[j], hmem_z, hfz⟩))
    · have hmemA₀ : A₀ ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
        List.mem_map.mpr ⟨A₀, hA₀, by simp [hBid]⟩
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A₀, hmemA₀, z₀, hz₀, hfz⟩))

theorem list_set_flatMap_eq {α β : Type} (f : α → List β) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).flatMap f = xs.flatMap f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih => cases i <;> simp_all

theorem list_set_any_eq {α : Type} (f : α → Bool) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).any f = xs.any f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih => cases i <;> simp_all

private theorem list_set_findSome?_eq {α β : Type} (f : α → Option β) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).findSome? f = xs.findSome? f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih =>
    cases i with
    | zero => simp at hget; subst hget; simp [List.findSome?, heq]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, List.findSome?]
      cases hfx : f x with
      | none => simp [ih hget]
      | some v => simp

private theorem evalVal_imp_of_step_not_bot {Ω_l Ω_r : State} {ρ : HLLCEnv} {τ₁ τ₂ : Ty}
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    {z : Val} {hv_z : HLLC.Val} (hev : EvalVal Ω_l ρ z (some hv_z)) :
    EvalVal Ω_r ρ z (some hv_z) := by
  suffices h : ∀ hv?, EvalVal Ω_l ρ z hv? → ∀ {hv_z}, hv? = some hv_z → EvalVal Ω_r ρ z hv? from
    h (some hv_z) hev rfl
  clear hev hv_z
  intro hv? hev
  induction hev with
  | lit l => intro _ _; exact .lit l
  | sym σ τ => intro _ _; exact .sym σ τ
  | bot | loanMut | ignored => intro _ h; cases h
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    intro _ hp; cases hv₀? <;> cases hv₁? <;> simp [pairHLLCOpt] at hp
    exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left _ _ hv₀? _ ih => intro _ hl; cases hv₀? <;> simp at hl; exact .left _ (ih rfl)
  | @right _ _ hv₀? _ ih => intro _ hr; cases hv₀? <;> simp at hr; exact .right _ (ih rfl)
  | borrowMut _ _ ih => intro _ h; exact .borrowMut _ (ih h)
  | loanShr _ _ ih => intro _ h; exact .loanShr _ (ih h)
  | @borrowShr ℓ' τ' w' hv'? hfw hew ih =>
    intro _ hs
    rcases hstep ℓ' w' hfw with hfw' | ⟨vh', _, hl', _, _⟩
    · exact .borrowShr τ' hfw' (ih hs)
    · exact False.elim (evalVal_not_lookup_bot hl' (hs ▸ hew))
  | @borrowRes ℓ' τ' w' hv'? hfw hew ih =>
    intro _ hs
    rcases hstep ℓ' w' hfw with hfw' | ⟨vh', _, hl', _, _⟩
    · exact .borrowRes τ' hfw' (ih hs)
    · exact False.elim (evalVal_not_lookup_bot hl' (hs ▸ hew))

private theorem agree_of_step_not_bot {qTargets : FracMap} {Ω_l Ω_r : State} {ρ : HLLCEnv} {S : ShrCtx} {τ₁ τ₂ : Ty}
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) : ShrCtxLocalEvalAgree qTargets Ω_r ρ S := by
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  rcases hstep ℓ w_s hfw with hfw' | ⟨vh', _, hl', _, _⟩
  · exact ⟨w_s, hfw', evalVal_imp_of_step_not_bot hstep hew⟩
  · exact False.elim (evalVal_not_lookup_bot hl' hew)

private theorem valMatchesLLBC_of_update_same {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v v' u w : Val} {vh : ValHole} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (huw : ∀ {u_llbc hu}, ValMatchesLLBC L S ρ u u_llbc hu → ValMatchesLLBC L S ρ w u_llbc hu)
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hm : ValMatchesLLBC L S ρ v v_llbc hv) :
    ValMatchesLLBC L S ρ v' v_llbc hv := by
  induction v generalizing vh v' v_llbc hv with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, ih hvl hup hm₀⟩
  | right z τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, ih hvl hup hm₀⟩
  | borrowMut ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, rfl, hm₀⟩
      exact ⟨u₀, rfl, ih hvl hup hm₀⟩
  | loanShr ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨hS, hm₀⟩
      exact ⟨hS, ih hvl hup hm₀⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, ih₀ hvl hup hm₀, hm₁⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, ih₁ hvl hup hm₁⟩

private theorem FindSharedLoanCompat.of_bi_steps {ρ : HLLCEnv} {Ω_l Ω_r : State} {u w : Val}
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false)
    (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
    (huw : ∀ {L S u_llbc hu}, ValMatchesLLBC L S ρ u u_llbc hu → ValMatchesLLBC L S ρ w u_llbc hu)
    (hfwd : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hbwd : ∀ ℓ' w_s', Ω_r.findSharedLoanVal? ℓ' = some w_s' →
      Ω_l.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω_l.findSharedLoanVal? ℓ' = some w_s) :
    FindSharedLoanCompat ρ Ω_l Ω_r := by
  refine ⟨fun ℓ_out v_out ℓ_in hf hcs => ?_, fun ℓ_out v_out' ℓ_in hf' hcs' => ?_, fun ℓ v_shr' hf' => ?_⟩
  · rcases hfwd ℓ_out v_out hf with heq | ⟨vh', w_s', hl', hu', heq⟩
    · exact ⟨v_out, heq, hcs⟩
    · have hceq := val_prop_eq_of_update_self (fun hup hc => containsLoanShr_of_val_update hup hc)
        hl' hu' ((hcw ℓ_in).trans (hcu ℓ_in).symm) (hcu ℓ_in)
      exact ⟨w_s', heq, hceq.trans hcs⟩
  · rcases hbwd ℓ_out v_out' hf' with heq | ⟨vh', w_s, hl', hu', heq⟩
    · exact ⟨v_out', heq, hcs'⟩
    · have hceq := val_prop_eq_of_update_self (fun hup hc => containsLoanShr_of_val_update hup hc)
        hl' hu' ((hcu ℓ_in).trans (hcw ℓ_in).symm) (hcw ℓ_in)
      exact ⟨w_s, heq, hceq.trans hcs'⟩
  · rcases hbwd ℓ v_shr' hf' with heq | ⟨vh', w_s, hl', hu', heq⟩
    · exact ⟨v_shr', heq, id⟩
    · have hl_rev : w_s.lookup vh' = some u := Val.lookup_of_update hu'
      have hu_rev : w_s.update vh' w = some v_shr' := by
        rw [Val.update_idem hu', Val.update_self_of_lookup hl']
      exact ⟨w_s, heq, valMatchesLLBC_of_update_same huw hl_rev hu_rev⟩

private theorem state_nonAbs_rev_step {Ω Ω' : State} {h : Hole} {u w : Val}
    (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s', Ω'.findSharedLoanVal? ℓ' = some w_s' →
      Ω.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω.findSharedLoanVal? ℓ' = some w_s := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hvl' : v_r'.lookup (holeToValHole h) = some w := Val.lookup_of_update hvu
  have hvu' : v_r'.update (holeToValHole h) u = some v_r := by rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  intro ℓ' w_s' hfw'
  rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · by_cases hid : id₀ = id
    · subst hid; rw [State.set_self] at hg₀; cases hg₀
      rcases val_findSharedLoan?_of_update_no_loanShr hvl' hvu' (hcw ℓ') (hcu ℓ') hfz with
        heq | ⟨vh', w_s, hl'', hu'', hf''⟩
      · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, v_r, hget, heq⟩))
      · exact .inr ⟨vh', w_s, hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, v_r, hget, hf''⟩)⟩
    · rw [State.set_ne Ω v_r' hid] at hg₀
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem state_abs_rev_step {Ω : State} {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s', (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' →
      Ω.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω.findSharedLoanVal? ℓ' = some w_s := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hvl' : v_r'.lookup vh = some w := Val.lookup_of_update hvu
  have hvu' : v_r'.update vh u = some v_r := by rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  intro ℓ' w_s' hfw'
  rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B', hB', z₀, hz₀, hfz⟩
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · rcases List.mem_map.mp hB' with ⟨A₀, hA₀, rfl⟩
    by_cases hBid : A₀.absId = A.absId
    · have hBA : A₀ = A := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hA₀ (beq_iff_eq.mpr hBid)
      subst A₀; simp only [beq_self_eq_true, ↓reduceIte] at hz₀
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
      have hj_lt₀ : j < A.vals.length := by simpa using hj_lt
      by_cases hji : j = idx
      · subst hji; simp only [List.getElem_set_self] at hfz
        rcases val_findSharedLoan?_of_update_no_loanShr hvl' hvu' (hcw ℓ') (hcu ℓ') hfz with
          heq | ⟨vh', w_s, hl'', hu'', hf''⟩
        · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hmemA, v_r, List.mem_of_getElem? hidx, heq⟩))
        · exact .inr ⟨vh', w_s, hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
            (.inr ⟨A, hmemA, v_r, List.mem_of_getElem? hidx, hf''⟩)⟩
      · simp only [List.getElem_set_ne (Ne.symm hji)] at hfz
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hmemA, A.vals[j], List.getElem_mem hj_lt₀, hfz⟩))
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz₀
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

theorem stateRel_botCongr_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {h : Hole} {τ₁ τ₂ : Ty}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.bot τ₁))
    (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ := by
  have hwf' := hwf.preserves_botCongr hlook hupd heq huniq
  have hsz : τ₁.sizeof = τ₂.sizeof := sizeof_eq_of_eqUpToRegions heq
  have huw_m : ∀ {L S u_llbc hu}, ValMatchesLLBC L S ρ (.bot τ₁) u_llbc hu → ValMatchesLLBC L S ρ (.bot τ₂) u_llbc hu :=
    fun ⟨τ', heq_u, hsz'⟩ => ⟨τ', heq_u, hsz'.trans hsz⟩
  cases hia : h.insideAbs with
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' ⊢
    have hnn_r := hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hidx)
    obtain ⟨hlm, hbm, hbr, hls⟩ := val_update_abs_props_eq hnn_r rfl hvl hvu rfl rfl (fun _ => rfl) (fun _ => rfl)
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_abs_rev_step hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    iintro Hst; imodintro
    iapply (stateRel_updateAbsVals_agree_sound hfind (hwf.noNestedRef.2 _ (List.mem_of_find?_eq_some hfind)) hwf'
      (list_set_flatMap_eq _ hidx hlm) (list_set_flatMap_eq _ hidx hbm)
      (fun ℓ => list_set_any_eq _ hidx (hbr ℓ)) (fun ℓ => list_set_any_eq _ hidx (hls ℓ))
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) huw_m hstep hrstep)
      (fun hagree => agree_of_step_not_bot hstep hagree)
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr])))))
    iexact Hst
  | false =>
    have hstep := state_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_nonAbs_rev_step hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    refine stateRel_nonAbs_val_congr_sound hia hlook hupd hwf' rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) huw_m hstep hrstep)
      (agree_of_step_not_bot hstep) ?_ ?_
    · intro L S fb fl u_llbc hu
      dsimp only [OwnValLoanFrac]; iintro ⟨%τ', %⟨heq_u, hsz', hfb, hfl⟩⟩
      iexists τ'; ipureintro; exact ⟨heq_u, hsz'.trans hsz, hfb, hfl⟩
    · intro L S q a fb fl u_llbc hu
      dsimp only [OwnShrPayload]; iintro ⟨%τ', %⟨heq_u, hsz', hfb, hfl⟩, Hshr⟩
      iexists τ'; iframe Hshr; ipureintro; exact ⟨heq_u, hsz'.trans hsz, hfb, hfl⟩

private theorem evalVal_congr_update_borrow {Ω_l Ω_r : State} {ρ : HLLCEnv} {ℓ : Loan} {τ₁ τ₂ : Ty}
    {u w : Val} (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧ Ω_r.findSharedLoanVal? ℓ' = some w_s')
    {z : Val} {hv? : Option HLLC.Val} (hev : EvalVal Ω_l ρ z hv?) :
    EvalVal Ω_r ρ z hv? ∧ (∀ vh' z', z.lookup vh' = some u → z.update vh' w = some z' → EvalVal Ω_r ρ z' hv?) := by
  have hnot_eq : ∀ {x : Val}, (∃ l, x = .lit l) ∨ (∃ σ τ, x = .sym σ τ) ∨ (∃ τ, x = .bot τ) ∨
      (∃ ℓ τ, x = .loanMut ℓ τ) ∨ (∃ τ, x = .ignored τ) → x ≠ u := by
    intro x hx rfl
    rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  induction hev with
  | lit l =>
    refine ⟨.lit l, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inl ⟨l, rfl⟩) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ τ =>
    refine ⟨.sym σ τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inl ⟨σ, τ, rfl⟩)) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ =>
    refine ⟨.bot τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inl ⟨τ, rfl⟩))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | loanMut ℓ' τ' =>
    refine ⟨.loanMut ℓ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inl ⟨ℓ', τ', rfl⟩)))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | ignored τ' =>
    refine ⟨.ignored τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inr ⟨τ', rfl⟩)))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @pair z₀ z₁ _ _ _ _ ih₀ ih₁ =>
    refine ⟨.pair ih₀.1 ih₁.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (ih₀.2 vh'' z₀' hl hup) ih₁.1
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair ih₀.1 (ih₁.2 vh'' z₁' hl hup)
  | left τ' _ ih =>
    refine ⟨.left τ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (ih.2 vh'' z₀' hl hup)
  | right τ' _ ih =>
    refine ⟨.right τ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (ih.2 vh'' z₀' hl hup)
  | borrowMut ℓ' _ ih =>
    refine ⟨.borrowMut ℓ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (ih.2 vh'' z₀' hl hup)
  | loanShr ℓ' _ ih =>
    refine ⟨.loanShr ℓ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (ih.2 vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv'? hfw hew ih =>
    have hev' : EvalVal Ω_r ρ (.borrowShr ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' ih.1
      · exact .borrowShr τ' hfw' (ih.2 vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      rcases huw with ⟨⟨_, rfl⟩, rfl⟩ | ⟨h, _⟩
      · rcases hstep ℓ w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
        · exact .borrowShr τ₂ hfw' ih.1
        · exact .borrowShr τ₂ hfw' (ih.2 vh'' w_s' hl' hu')
      · cases h
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv'? hfw hew ih =>
    have hev' : EvalVal Ω_r ρ (.borrowRes ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' ih.1
      · exact .borrowRes τ' hfw' (ih.2 vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      rcases huw with ⟨h, _⟩ | ⟨⟨_, rfl⟩, rfl⟩
      · cases h
      · rcases hstep ℓ w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
        · exact .borrowRes τ₂ hfw' ih.1
        · exact .borrowRes τ₂ hfw' (ih.2 vh'' w_s' hl' hu')
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem agree_of_step_update_borrow {qTargets : FracMap} {Ω_l Ω_r : State} {ρ : HLLCEnv} {S : ShrCtx}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {u w : Val}
    (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) : ShrCtxLocalEvalAgree qTargets Ω_r ρ S := by
  intro ℓ' u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hS
  have hc := evalVal_congr_update_borrow huw hstep hew
  rcases hstep ℓ' w_s hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
  · exact ⟨w_s, hfw', hc.1⟩
  · exact ⟨w_s', hfw', hc.2 vh' w_s' hl' hu'⟩

theorem stateRel_borrowCongr_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
    (hwf : ReorgWF Ω_l ρ)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
      (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ := by
  have hwf' := hwf.preserves_borrowCongr hv hlook hupd heq huniq
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hia : h.insideAbs
  case inl.true | inr.true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' ⊢
    have hnn_r := hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hidx)
    obtain ⟨hlm, hbm, hbr, hls⟩ := val_update_abs_props_eq hnn_r rfl hvl hvu rfl rfl (fun _ => rfl) (fun _ => rfl)
    iintro Hst; imodintro
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_abs_rev_step hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    iapply (stateRel_updateAbsVals_agree_sound hfind (hwf.noNestedRef.2 _ (List.mem_of_find?_eq_some hfind)) hwf' (list_set_flatMap_eq _ hidx hlm)
      (list_set_flatMap_eq _ hidx hbm) (fun ℓ' => list_set_any_eq _ hidx (hbr ℓ'))
      (fun ℓ' => list_set_any_eq _ hidx (hls ℓ'))
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) (fun h => by simp only [ValMatchesLLBC] at h ⊢; exact h) hstep hrstep)
      (agree_of_step_update_borrow (by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) hstep)
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr])))))
    iexact Hst
  case inl.false | inr.false =>
    have hstep := state_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_nonAbs_rev_step hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    refine stateRel_nonAbs_val_congr_sound hia hlook hupd hwf' rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) id
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) (fun h => by simp only [ValMatchesLLBC] at h ⊢; exact h) hstep hrstep)
      (agree_of_step_update_borrow (by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) hstep) ?_ ?_
    · intro L S fb fl u_llbc hu; dsimp only [OwnValLoanFrac]; exact .rfl
    · intro L S q a fb fl u_llbc hu; dsimp only [OwnShrPayload]; exact .rfl

private theorem evalVal_congr_sym_find {Ω Ω' : State} {ρ ρ' : HLLCEnv}
    (hρ : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    {v : Val} {hv? : Option HLLC.Val} (hev : EvalVal Ω ρ v hv?) :
    EvalVal Ω' ρ' v hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => simpa [← hρ σ] using EvalVal.sym (Ω := Ω') (ρ := ρ') σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih
  | borrowShr τ hfw _ ih => exact .borrowShr τ (by rw [hfind]; exact hfw) ih
  | borrowRes τ hfw _ ih => exact .borrowRes τ (by rw [hfind]; exact hfw) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem defaultVal_of_isAnonClearable {Ω : State} {ρ : HLLCEnv} {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    ∃ v_llbc : LLBC.Val, ∃ hv : HLLC.Val,
      EvalValDefault Ω ρ v (some hv) ∧
      valHasNoBorrowMutAndLoans v = Bool.true ∧
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
      ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] L S,
        ⊢@{IProp GF} OwnValLoanFrac L S ρ FracMap.empty FracMap.empty v v_llbc hv := by
  induction v with
  | lit l =>
    refine ⟨.lit (toLLBCLit l), .lit (evalLit l), .lit l, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun L S => ?_⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | bot τ =>
    refine ⟨.bot (toLLBCTy τ), defaultHLLCVal τ, .bot τ, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun L S => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists (toLLBCTy τ); ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    obtain ⟨vl₀, hv₀, hev₀, hb₀, hls₀, hlm₀, hbr₀, hfs₀, Hov₀⟩ := ih₀ hclear.1
    obtain ⟨vl₁, hv₁, hev₁, hb₁, hls₁, hlm₁, hbr₁, hfs₁, Hov₁⟩ := ih₁ hclear.2
    refine ⟨.pair vl₀ vl₁, .pair hv₀ hv₁, by simpa [pairHLLCOpt] using EvalValDefault.pair hev₀ hev₁,
      by simp [valHasNoBorrowMutAndLoans, hb₀, hb₁],
      fun ℓ => by simp [Val.containsLoanShr, hls₀, hls₁],
      fun ℓ => by simp [Val.containsLoanMut, hlm₀, hlm₁],
      fun ℓ => by simp [Val.containsBorrowShrRes, hbr₀, hbr₁],
      fun ℓ => by simp [Val.findSharedLoan?, hfs₀, hfs₁],
      fun L S => ?_⟩
    dsimp only [OwnValLoanFrac]
    iexists vl₀, vl₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, (FracMap.empty_add FracMap.empty).symm, (FracMap.empty_add FracMap.empty).symm⟩
    · isplitl []; · iapply (Hov₀ L S)
      · iapply (Hov₁ L S)
  | left v' τ₁ ih =>
    obtain ⟨vl, hv, hev, hb, hls, hlm, hbr, hfs, Hov⟩ := ih hclear
    refine ⟨.left vl (toLLBCTy τ₁), .inl hv, by simpa using EvalValDefault.left τ₁ hev,
      hb, hls, hlm, hbr, hfs, fun L S => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists vl, (toLLBCTy τ₁), hv
    isplitl []; · ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ₁, rfl⟩
    · iapply (Hov L S)
  | right v' τ₀ ih =>
    obtain ⟨vl, hv, hev, hb, hls, hlm, hbr, hfs, Hov⟩ := ih hclear
    refine ⟨.right vl (toLLBCTy τ₀), .inr hv, by simpa using EvalValDefault.right τ₀ hev,
      hb, hls, hlm, hbr, hfs, fun L S => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists vl, (toLLBCTy τ₀), hv
    isplitl []; · ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ₀, rfl⟩
    · iapply (Hov L S)
  | sym _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

theorem stateRel_anonValue_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {u : Unnamed} {v : Val} {e_v k_r : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) (htr : TranslateValHLLC Ω_l v e_v) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((HLLC.Expr.letIn (anonVar u) e_v k_r).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.set (.unnamed u) v) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.set (.unnamed u) v) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  obtain ⟨v_llbc, hv, hev, hnobm, hls_v, hlm_v, _, hfs_v, Hov⟩ :=
    defaultVal_of_isAnonClearable hclear (Ω := Ω_l) (ρ := ρ)
  let ρ' := ρ.set (anonVar u) hv
  have hρ_sym : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ => by
    simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm]
  have hwf' := hwf.preserves_anonValue hfresh hclear htr hρ_sym
  have hfind_st : ∀ ℓ, (Ω_l.set (.unnamed u) v).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w; simp only [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (⟨id, z, hg, hfz⟩ | h)
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; rw [hfs_v ℓ] at hfz; cases hfz
        · exact .inl ⟨id, z, hg, hfz⟩
      · exact .inr h
    · rintro (⟨id, z, hg, hfz⟩ | h)
      · exact .inl ⟨id, z, by rw [State.set_ne _ _ (by rintro rfl; rw [hfresh] at hg; cases hg)]; exact hg, hfz⟩
      · exact .inr h
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  rw [wp_substMany_letIn_bind, wp_substMany_translateValDefault htr hev, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨%hnoTmp, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hst⟩
  have hnotmp' : ρ'.NoTmpVars := fun j => by
    simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_tmpVar u j).symm, hnoTmp j]
  ihave Hst1 : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ' $$ [Hst]
  · iapply (OwnStateWith.congr_env hnotmp' (fun σ _ => hρ_sym σ) (fun id w hget _ => by
      have hne : id ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget; cases hget
      have hnv : identToHLLC id ≠ anonVar u := by
        cases id with
        | var x => exact progVar_ne_anonVar x u
        | unnamed u' => intro h; exact hne (congrArg Ident.unnamed (anonVar_inj.mp h))
      simp [ρ', HLLCEnv.lookup?_set, hnv])
      (fun A _ => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_backVar u A.absId).symm]))
    iexact Hst
  icases OwnStateWith.extract_pure $$ Hst1 with
    ⟨⟨_, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, _, _⟩, Hst1⟩
  let uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then none else uMap u'
  let fracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.empty else fracsEnv id'
  let loanFracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id'
  have hfold_eq : foldEnvFrac (Ω_l.set (.unnamed u) v).env fracs' = foldEnvFrac Ω_l.env fracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω_l.env (.unnamed u) v) fracs' = _
    rw [foldEnvFrac_insert fracs' hfresh]; simp only [fracs', beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
    refine foldEnvFrac_congr fun id' _ hget => ?_
    have hget' : Ω_l id' = some _ := hget
    have hne : id' ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget'; cases hget'
    simp [hne]
  have hfold_loan_eq : foldEnvFrac (Ω_l.set (.unnamed u) v).env loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω_l.env (.unnamed u) v) loanFracs' = _
    rw [foldEnvFrac_insert loanFracs' hfresh]; simp only [loanFracs', beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
    refine foldEnvFrac_congr fun id' _ hget => ?_
    have hget' : Ω_l id' = some _ := hget
    have hne : id' ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget'; cases hget'
    simp [hne]
  have hclshr_eq : ∀ ℓ, (Ω_l.set (.unnamed u) v).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hc =>
    hc.imp (fun ⟨id', w', hg', hc'⟩ => ⟨id', w', by
      simp only [State.set_apply] at hg'; split at hg'
      · cases hg'; rw [hls_v ℓ] at hc'; cases hc'
      · exact hg', hc'⟩) id
  have hcbor_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.set (.unnamed u) v).containsBorrowShrRes ℓ := fun ℓ hc =>
    hc.imp (fun ⟨id', w', hg', hc'⟩ => ⟨id', w', by
      rw [State.set_ne _ _ (by rintro rfl; rw [hfresh] at hg'; cases hg')]; exact hg', hc'⟩) id
  ihave Hw : OwnIdEntry (GF := GF) L S ρ' uMap' bMap fracs' loanFracs' (.unnamed u) v $$ []
  · dsimp only [OwnIdEntry, OwnAnonEntry, uMap', fracs', loanFracs']; simp only [beq_self_eq_true, ↓reduceIte]
    iexists v_llbc, hv; isplitl []; · ipureintro; exact ⟨hnobm, fun _ => by simp [ρ', HLLCEnv.lookup?_set]⟩
    · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm); iapply (Hov L S)
  ihave Hst2 : (|={E}=> OwnStateWith (GF := GF) E prog_hllc L S uMap' bMap fracs' loanFracs' fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext (Ω_l.set (.unnamed u) v) ρ') $$ [Hst1 Hw]
  · iapply (OwnStateWith.insert_id (uMap := uMap) (uMap' := uMap') (bMap' := bMap)
      (f_pool' := f_pool) (ls_pool' := ls_pool)
      (f_w := FracMap.empty) (fl_w := FracMap.empty) hfresh (fun u' hne _ => by
        have hne' : u' ≠ u := fun h => hne (congrArg Ident.unnamed h.symm)
        simp [uMap', hne'])
      (fun _ _ _ => rfl) hls hcov
      (fun ℓ hc => hpool_res ℓ (hclshr_eq ℓ hc))
      (fun ℓ ⟨id', w', hg', hc'⟩ => by
        rw [hfold_eq, hfold_loan_eq]; exact hshr_e ℓ ⟨id', w', by
          simp only [State.set_apply] at hg'; split at hg'
          · cases hg'; rw [hls_v ℓ] at hc'; cases hc'
          · exact hg', hc'⟩)
      (fun ℓ A hA hc => by rw [hfold_eq]; exact hshr_a ℓ A hA hc)
      (fun ℓ q hq => by
        obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq; rw [hfold_eq]
        exact ⟨hcbor_imp ℓ hbor, fun hc => hnoc (hclshr_eq ℓ hc), hft⟩)
      (fun ℓ hs => by rw [hfold_eq] at hs; exact hS ℓ hs)
      (fun ℓ v_shr hf => hval ℓ v_shr ((hfind_st ℓ).symm.trans hf))
      (hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ))
      (fun ℓ _ _ => ⟨hls_v ℓ, hlm_v ℓ⟩)) $$ Hst1
    · iintro Hp; imodintro; iexact Hp
    · iexact Hw
  imod Hst2; imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  · isplitr [Hwp]; · iexists L, S, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool, ls_pool; iexact Hst2
    · iexact Hwp

private def swapLoan (ℓ_new ℓ_old ℓ : Loan) : Loan :=
  if ℓ == ℓ_old then ℓ_new else if ℓ == ℓ_new then ℓ_old else ℓ

private theorem swapLoan_involutive (ℓ_new ℓ_old ℓ : Loan) :
    swapLoan ℓ_new ℓ_old (swapLoan ℓ_new ℓ_old ℓ) = ℓ := by
  dsimp only [swapLoan]
  by_cases h1 : ℓ = ℓ_old
  · rw [h1]; by_cases h2 : ℓ_new = ℓ_old <;> simp [h2]
  · by_cases h2 : ℓ = ℓ_new
    · rw [h2]; simp
    · simp [h1, h2]

private theorem swapLoan_inj (ℓ_new ℓ_old : Loan) : Function.Injective (swapLoan ℓ_new ℓ_old) :=
  fun _ _ h => by simpa [swapLoan_involutive] using congrArg (swapLoan ℓ_new ℓ_old) h

private theorem swapLoan_eq_iff (ℓ_new ℓ_old a b : Loan) :
    swapLoan ℓ_new ℓ_old a = b ↔ a = swapLoan ℓ_new ℓ_old b :=
  ⟨fun h => by subst h; exact (swapLoan_involutive ℓ_new ℓ_old _).symm,
   fun h => by rw [h, swapLoan_involutive]⟩

private theorem swapLoan_subst {ℓ_new ℓ_old ℓ : Loan} (hne : ℓ ≠ ℓ_new) :
    swapLoan ℓ_new ℓ_old (if ℓ == ℓ_old then ℓ_new else ℓ) = ℓ := by
  by_cases h1 : ℓ = ℓ_old
  · rw [h1]; dsimp only [swapLoan]; by_cases h2 : ℓ_new = ℓ_old <;> simp [h2]
  · simp [swapLoan, h1, hne]

private theorem swapLoan_subst_self {ℓ_new ℓ_old ℓ : Loan} (hne : ℓ ≠ ℓ_new) :
    (if ℓ == ℓ_old then ℓ_new else ℓ) = swapLoan ℓ_new ℓ_old ℓ := by
  simp [swapLoan, hne]

private theorem val_containsLoan_false_of_fresh {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) {id : Ident} {v : Val} (hg : Ω id = some v) : v.containsLoan ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => hf (.inl ⟨id, v, hg, hc⟩)

private theorem absVal_containsLoan_false_of_fresh {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) {A : RegionAbs} (hA : A ∈ Ω.abs) {v : Val} (hv : v ∈ A.vals) :
    v.containsLoan ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => hf (.inr ⟨A, hA, by simp [RegionAbs.containsLoan]; exact ⟨v, hv, hc⟩⟩)

private theorem val_substLoan_props (ℓ_new ℓ_old : Loan) {v : Val} (hno : v.containsLoan ℓ_new = Bool.false) :
    activeLoanMutTys (v.substLoan ℓ_new ℓ_old) =
      (activeLoanMutTys v).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    activeBorrowMutTys (v.substLoan ℓ_new ℓ_old) =
      (activeBorrowMutTys v).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes (swapLoan ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = v.containsLoanShr (swapLoan ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).findSharedLoan? ℓ =
      (v.findSharedLoan? (swapLoan ℓ_new ℓ_old ℓ)).map (Val.substLoan ℓ_new ℓ_old)) ∧
    valHasNoBorrowMutAndLoans (v.substLoan ℓ_new ℓ_old) = valHasNoBorrowMutAndLoans v ∧
    (v.substLoan ℓ_new ℓ_old).isBot = v.isBot := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes,
      Val.containsLoanShr, Val.findSharedLoan?, valHasNoBorrowMutAndLoans, Val.isBot]
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    simp only [Val.substLoan, swapLoan_subst_self hne]
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    obtain ⟨iha, _, ihbr, ihls, ihfl, _, _⟩ := ih hno.2
    refine ⟨by simp [Val.substLoan, activeLoanMutTys, iha],
      by dsimp only [Val.substLoan, activeBorrowMutTys]; rw [Val.ty_substLoan, swapLoan_subst_self hno.1.symm]; rfl,
      ihbr, ihls, ihfl, rfl, rfl⟩
  | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    obtain ⟨iha, ihb, ihbr, ihls, ihfl, _, _⟩ := ih hno.2
    refine ⟨iha, ihb, ihbr, fun ℓ' => ?_, fun ℓ' => ?_, rfl, rfl⟩
    · simp only [Val.substLoan, Val.containsLoanShr, ihls ℓ', swapLoan_subst_self hno.1.symm]
      congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (swapLoan_eq_iff ℓ_new ℓ_old _ _).symm)
    · simp only [Val.substLoan, Val.findSharedLoan?, swapLoan_subst_self hno.1.symm]
      have heq : ((swapLoan ℓ_new ℓ_old ℓ == ℓ') = (ℓ == swapLoan ℓ_new ℓ_old ℓ')) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact swapLoan_eq_iff ℓ_new ℓ_old _ _)
      rw [heq]; cases ℓ == swapLoan ℓ_new ℓ_old ℓ' <;> simp [ihfl ℓ']
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    refine ⟨rfl, rfl, fun ℓ' => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    all_goals
      simp only [Val.substLoan, Val.containsBorrowShrRes, swapLoan_subst_self hne]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (swapLoan_eq_iff ℓ_new ℓ_old _ _).symm)
  | left v _ ih | right v _ ih =>
    obtain ⟨iha, ihb, ihbr, ihls, ihfl, ihn, _⟩ := ih hno
    exact ⟨iha, ihb, ihbr, ihls, ihfl, ihn, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    obtain ⟨a₀, b₀, br₀, ls₀, fl₀, n₀, _⟩ := ih₀ hno.1
    obtain ⟨a₁, b₁, br₁, ls₁, fl₁, n₁, _⟩ := ih₁ hno.2
    exact ⟨by simp [Val.substLoan, activeLoanMutTys, a₀, a₁],
      by simp [Val.substLoan, activeBorrowMutTys, b₀, b₁],
      fun ℓ => by simp [Val.substLoan, Val.containsBorrowShrRes, br₀, br₁],
      fun ℓ => by simp [Val.substLoan, Val.containsLoanShr, ls₀, ls₁],
      fun ℓ => by simp only [Val.substLoan, Val.findSharedLoan?, fl₀ ℓ, fl₁ ℓ]; cases v₀.findSharedLoan? _ <;> simp,
      by simp [Val.substLoan, valHasNoBorrowMutAndLoans, n₀, n₁], rfl⟩

private theorem shrTokBag_map {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (σ : Loan → Loan) (L : Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) (ls : List Loan) :
    shrTokBag (GF := GF) (fun ℓ => L (σ ℓ)) (fun ℓ => S (σ ℓ)) (fun ℓ => f (σ ℓ)) ls =
      shrTokBag L S f (ls.map σ) := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih => dsimp only [shrTokBag, List.map_cons]; rw [ih]; rfl

private theorem swapLoan_single (ℓ_new ℓ_old ℓ : Loan) (q : ShrFrac) :
    (fun ℓ' => FracMap.single ℓ q (swapLoan ℓ_new ℓ_old ℓ')) =
      FracMap.single (swapLoan ℓ_new ℓ_old ℓ) q := by
  funext ℓ'; dsimp only [FracMap.single]
  by_cases h : swapLoan ℓ_new ℓ_old ℓ' = ℓ
  · have h' : ℓ' = swapLoan ℓ_new ℓ_old ℓ := (swapLoan_eq_iff ℓ_new ℓ_old _ _).mp h
    simp [h', swapLoan_involutive]
  · have h' : ℓ' ≠ swapLoan ℓ_new ℓ_old ℓ := fun he => h ((swapLoan_eq_iff ℓ_new ℓ_old _ _).mpr he)
    simp [h, h']

private theorem ownShrPayload_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {q : PosFrac} {a : PL.Addr} {fb fl : FracMap}
    {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    OwnShrPayload (GF := GF) L S ρ q a fb fl v v_llbc hv ⊢
      OwnShrPayload (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ q a
        (fun ℓ => fb (swapLoan ℓ_new ℓ_old ℓ)) (fun ℓ => fl (swapLoan ℓ_new ℓ_old ℓ))
        (v.substLoan ℓ_new ℓ_old) v_llbc hv := by
  induction v generalizing q a fb fl v_llbc hv with
  | lit _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | ignored _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4, h5, h6⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | sym _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4, h5⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  | bot _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%τ', %⟨h1, h2, h3, h4⟩, Hc⟩
    iexists τ'; iframe Hc; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hne]
    iintro ⟨%τ', %⟨h1, h2, h3, h4⟩, Haddr⟩; iexists τ'; rw [swapLoan_involutive]
    iframe Haddr; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, OwnShrPayload]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨h1, h2, h3, h4⟩, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁,
      (fun ℓ => fb₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fb₁ (swapLoan ℓ_new ℓ_old ℓ)),
      (fun ℓ => fl₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fl₁ (swapLoan ℓ_new ℓ_old ℓ))
    isplitl []; · ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
    · isplitl [H₀]; · iapply (ih₀ hno.1); iexact H₀
      · iapply (ih₁ hno.2); iexact H₁
  | left v _ ih | right v _ ih =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%vl, %τ', %hv', %h1, Htag, Hv, Hpad⟩
    iexists vl, τ', hv'; isplitl []; · ipureintro; exact h1
    iframe Htag Hpad; iapply (ih hno); iexact Hv
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%a', %vi, %h1, Haddr, Hc, Hv⟩; iexists a', vi; rw [swapLoan_involutive]
    isplitl []; · ipureintro; exact h1
    iframe Haddr Hc; iapply (ih hno.2); iexact Hv
  | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%qk, %qo, %vi, %fli, %⟨h1, h2, h3, h4⟩, Haddr, Hv⟩
    iexists qk, qo, vi, (fun ℓ' => fli (swapLoan ℓ_new ℓ_old ℓ')); rw [swapLoan_involutive]
    isplitl []
    · ipureintro; refine ⟨h1, h2, h3, ?_⟩
      rw [h4, ← swapLoan_single ℓ_new ℓ_old ℓ qo.toShrFrac]; rfl
    · iframe Haddr; iapply (ih hno.2); iexact Hv
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hne]
    iintro ⟨%q', %a_pl, %u_pl, %hv_s, %⟨h1, h2, h3, h4, h5⟩, Hshr, Haddr, Hc⟩
    iexists q', a_pl, u_pl, hv_s; rw [swapLoan_involutive]
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3, by rw [h4, swapLoan_single], by rw [h5]; rfl⟩
    · iframe Hshr Haddr Hc

private theorem ownValLoanFrac_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {fb fl : FracMap}
    {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hv ⊢
      OwnValLoanFrac (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ
        (fun ℓ => fb (swapLoan ℓ_new ℓ_old ℓ)) (fun ℓ => fl (swapLoan ℓ_new ℓ_old ℓ))
        (v.substLoan ℓ_new ℓ_old) v_llbc hv := by
  induction v generalizing fb fl v_llbc hv with
  | lit _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4⟩
    ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | ignored _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4, h5, h6⟩
    ipureintro; exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | sym _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4, h5⟩
    ipureintro; exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  | bot _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro ⟨%τ', %⟨h1, h2, h3, h4⟩⟩
    iexists τ'; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hne]
    iintro ⟨%τ', %⟨h1, h2, h3, h4⟩⟩; iexists τ'; rw [swapLoan_involutive]
    ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨h1, h2, h3, h4⟩, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁,
      (fun ℓ => fb₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fb₁ (swapLoan ℓ_new ℓ_old ℓ)),
      (fun ℓ => fl₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fl₁ (swapLoan ℓ_new ℓ_old ℓ))
    isplitl []; · ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
    · isplitl [H₀]; · iapply (ih₀ hno.1); iexact H₀
      · iapply (ih₁ hno.2); iexact H₁
  | left v _ ih | right v _ ih =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro ⟨%vl, %τ', %hv', %h1, Hv⟩
    iexists vl, τ', hv'; isplitl []; · ipureintro; exact h1
    · iapply (ih hno); iexact Hv
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%vi, %h1, Hv⟩; iexists vi; rw [swapLoan_involutive]
    isplitl []; · ipureintro; exact h1
    · iapply (ih hno.2); iexact Hv
  | loanShr ℓ v _ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%qk, %qo, %a, %vi, %fli, %⟨h1, h2, h3, h4⟩, Haddr, Hv⟩
    iexists qk, qo, a, vi, (fun ℓ' => fli (swapLoan ℓ_new ℓ_old ℓ')); rw [swapLoan_involutive]
    isplitl []
    · ipureintro; refine ⟨h1, h2, h3, ?_⟩
      rw [h4, ← swapLoan_single ℓ_new ℓ_old ℓ qo.toShrFrac]; rfl
    · iframe Haddr; iapply (ownShrPayload_substLoan hno.2); iexact Hv
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hne]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %⟨h1, h2, h3, h4, h5⟩, Hshr, Haddr⟩
    iexists q, a_pl, u_pl, hv_s; rw [swapLoan_involutive]
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3, by rw [h4, swapLoan_single], by rw [h5]; rfl⟩
    · iframe Hshr Haddr

private theorem absMutLoanInputs_swap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} (σ : Loan → Loan)
    (hinv : ∀ ℓ, σ (σ ℓ) = ℓ) (slots : List (Loan × Ty)) (hvs : List HLLC.Val) :
    absMutLoanInputs (GF := GF) (fun ℓ => L (σ ℓ)) (slots.map (fun p => (σ p.1, p.2))) hvs =
      absMutLoanInputs L slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih => cases hvs with
    | nil => rfl
    | cons hv hs =>
      simp only [List.map_cons, absMutLoanInputs, hinv p.1]
      rw [ih hs]

private theorem absMutBorrowOutputs_swap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} (σ : Loan → Loan)
    (hinv : ∀ ℓ, σ (σ ℓ) = ℓ) (slots : List (Loan × Ty)) (hvs : List HLLC.Val) :
    absMutBorrowOutputs (GF := GF) (fun ℓ => L (σ ℓ)) (slots.map (fun p => (σ p.1, p.2))) hvs =
      absMutBorrowOutputs L slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih => cases hvs with
    | nil => rfl
    | cons hv hs =>
      simp only [List.map_cons, absMutBorrowOutputs, hinv p.1]
      rw [ih hs]

private theorem regionAbs_substLoan_props (ℓ_new ℓ_old : Loan) {A : RegionAbs}
    (hno : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false) :
    regionAbsLoanMutTys (A.substLoan ℓ_new ℓ_old) =
      (regionAbsLoanMutTys A).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    regionAbsBorrowMutTys (A.substLoan ℓ_new ℓ_old) =
      (regionAbsBorrowMutTys A).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    (∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ =
      A.containsBorrowShrRes (swapLoan ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsLoanShr ℓ =
      A.containsLoanShr (swapLoan ℓ_new ℓ_old ℓ)) := by
  rcases A with ⟨absId, regions, vals⟩
  dsimp only [regionAbsLoanMutTys, regionAbsBorrowMutTys, RegionAbs.substLoan,
    RegionAbs.containsBorrowShrRes, RegionAbs.containsLoanShr] at hno ⊢
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hno
    obtain ⟨h1, h2, h3, h4⟩ := val_substLoan_props ℓ_new ℓ_old hno.1
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hno.2
    exact ⟨by simp [h1, ih1], by simp [h2, ih2], fun ℓ => by simp [h3 ℓ, ih3 ℓ],
      fun ℓ => by simp [h4.1 ℓ, ih4 ℓ]⟩

private theorem ownAbsEntry_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {ℓ_new ℓ_old : Loan} {A : RegionAbs}
    (hno : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ (fun ℓ => q_req (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => f_out (swapLoan ℓ_new ℓ_old ℓ))
        (A.substLoan ℓ_new ℓ_old) := by
  let σ := swapLoan ℓ_new ℓ_old
  obtain ⟨hmut, hbor, hbr, hls⟩ := regionAbs_substLoan_props ℓ_new ℓ_old hno
  have hmut_len : (A.substLoan ℓ_new ℓ_old).numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length, hmut, List.length_map, regionAbsLoanMutTys_length]
  have hbor_len : (A.substLoan ℓ_new ℓ_old).numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length, hbor, List.length_map, regionAbsBorrowMutTys_length]
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#HagA, %v_back, %rawHeld, ⟨%hvb, %hq⟩, Hraw, %hf, Hfun⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓs p ℓ hT => by
      obtain ⟨z', hz', hT'⟩ := hT
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      obtain ⟨ℓs₀, ℓ₀, h₀, rfl, rfl⟩ := valShrTriples_substLoan z hT'
      have hns : ∀ ℓ', z.containsLoanShr ℓ' = Bool.true → ℓ' ≠ ℓ_new := fun ℓ' hc he => by
        subst he; have := hno z hz; rw [Val.containsLoan_of_containsLoanShr hc] at this; cases this
      have hsw : ∀ ℓ', ℓ' ≠ ℓ_new → σ (if ℓ' == ℓ_old then ℓ_new else ℓ') = ℓ' := fun ℓ' hne => by
        by_cases ho : ℓ' = ℓ_old
        · subst ho; simp [σ, swapLoan]
        · simp [σ, swapLoan, ho, hne]
      refine ⟨ℓs₀, ℓ₀, ⟨z, hz, h₀⟩, ?_, ?_, ?_⟩
      · show L (σ _) = L ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]
      · show L (σ _) = L ℓ₀; rw [hsw ℓ₀ (hns ℓ₀ (valShrTriples_containsLoanShr h₀).2)]
      · show S (σ _) = S ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]) $$ HagA
  iexists v_back, rawHeld
  isplitl []; · ipureintro; exact ⟨hvb, fun ℓ hs => by rw [hls]; exact hq _ hs⟩
  · isplitl [Hraw]; · iexact Hraw
    · isplitl []; · ipureintro; intro ℓ; rw [hbr]; exact hf _
      · iintro %loanHVs %hlen
        rw [hmut_len] at hlen
        icases Hfun $$ %loanHVs %hlen with ⟨%retHVs, %hret, Hvs⟩
        iexists retHVs; isplitl []; · ipureintro; rw [hbor_len]; exact hret
        · iintro %ls_in' ⟨%hnd', %hcov'⟩
          rw [hmut, absMutLoanInputs_swap σ (swapLoan_involutive ℓ_new ℓ_old), shrTokBag_map σ L S q_req ls_in']
          iintro Hmut Hshr' Hraw'
          have hnd : (ls_in'.map σ).Nodup :=
            List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj ℓ_new ℓ_old he)) hnd'
          have hcov : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in'.map σ := fun ℓ hs =>
            List.mem_map.mpr ⟨σ ℓ, hcov' (σ ℓ) (by dsimp only [σ]; rw [swapLoan_involutive]; exact hs),
              swapLoan_involutive _ _ _⟩
          imod Hvs $$ %(ls_in'.map σ) %⟨hnd, hcov⟩ Hmut Hshr' Hraw' with
            ⟨%ls_out, ⟨%hnd_o, %hcov_o⟩, Hout, Hshr_out⟩
          imodintro; iexists (ls_out.map σ)
          isplitl []
          · ipureintro
            exact ⟨List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj ℓ_new ℓ_old he)) hnd_o,
              fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov_o (σ ℓ) hs, swapLoan_involutive _ _ _⟩⟩
          · rw [hbor, absMutBorrowOutputs_swap σ (swapLoan_involutive ℓ_new ℓ_old),
              shrTokBag_map σ L S f_out (ls_out.map σ)]
            have hmap2 : (ls_out.map σ).map σ = ls_out := by
              rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive]
            rw [hmap2]; iframe Hout Hshr_out

private theorem foldEnvFrac_map_subst {env : Env} (g : Val → Val) (fracs : Ident → FracMap) (σ : Loan → Loan) :
    foldEnvFrac (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) g env) (fun id ℓ => fracs id (σ ℓ)) =
      fun ℓ => foldEnvFrac env fracs (σ ℓ) := by
  dsimp only [foldEnvFrac]
  have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF) (f := g) (m := env)
  refine (foldr_fracMap_perm (fun p => fun ℓ => fracs p.1 (σ ℓ)) hperm).trans ?_
  change List.foldr (fun p acc => FracMap.add (fun ℓ => fracs p.1 (σ ℓ)) acc) FracMap.empty
      (List.map (fun kv => (kv.1, g kv.2)) (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env)) =
    fun ℓ => List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty
      (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env) (σ ℓ)
  induction (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env) with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]; rfl

private theorem foldAbsFrac_substLoan (abs : List RegionAbs) (ℓ_new ℓ_old : Loan)
    (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (RegionAbs.substLoan ℓ_new ℓ_old)) (fun a ℓ => fracs a (swapLoan ℓ_new ℓ_old ℓ)) =
      fun ℓ => foldAbsFrac abs fracs (swapLoan ℓ_new ℓ_old ℓ) := by
  induction abs with
  | nil => rfl
  | cons A abs ih => simp only [List.map_cons, foldAbsFrac_cons, RegionAbs.substLoan]; rw [ih]; rfl

private theorem valMatchesLLBC_substLoan {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : v.containsLoan ℓ_new = Bool.false) (hm : ValMatchesLLBC L S ρ v v_llbc hv) :
    ValMatchesLLBC (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ)) (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ
      (v.substLoan ℓ_new ℓ_old) v_llbc hv := by
  induction v generalizing v_llbc hv with
  | lit _ | bot _ | sym _ _ | ignored _ => exact hm
  | loanMut ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨τ', rfl, hsz⟩
    dsimp only [Val.substLoan, ValMatchesLLBC]; rw [swapLoan_subst_self hne, swapLoan_involutive]
    exact ⟨τ', rfl, hsz⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hno.1 hm₀, ih₁ hno.2 hm₁⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hno hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hno hm₀⟩
  | borrowMut ℓ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases hm with ⟨u₀, rfl, hm₀⟩
    dsimp only [Val.substLoan, ValMatchesLLBC]; rw [swapLoan_subst_self hno.1.symm, swapLoan_involutive]
    exact ⟨u₀, rfl, ih hno.2 hm₀⟩
  | loanShr ℓ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases hm with ⟨hS, hm₀⟩
    dsimp only [Val.substLoan, ValMatchesLLBC]; rw [swapLoan_subst_self hno.1.symm, swapLoan_involutive]
    exact ⟨hS, ih hno.2 hm₀⟩
  | borrowShr ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨u_pl, rfl, hS⟩
    dsimp only [Val.substLoan, ValMatchesLLBC]; rw [swapLoan_subst_self hne, swapLoan_involutive]
    exact ⟨u_pl, rfl, hS⟩
  | borrowRes ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨u_pl, rfl, hS⟩
    dsimp only [Val.substLoan, ValMatchesLLBC]; rw [swapLoan_subst_self hne, swapLoan_involutive]
    exact ⟨u_pl, rfl, hS⟩

private theorem state_findSharedLoanVal?_substLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr) :
    ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? ℓ =
      (Ω.findSharedLoanVal? (swapLoan ℓ_new ℓ_old ℓ)).map (Val.substLoan ℓ_new ℓ_old) := by
  intro ℓ; apply Option.ext; intro w; rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
  simp only [Option.map_eq_some_iff, State.findSharedLoanVal?_eq_some_iff (hu (swapLoan ℓ_new ℓ_old ℓ))]
  constructor
  · rintro (⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩)
    · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z₀, hg₀, rfl⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.2.1,
        Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inl ⟨id, z₀, hg₀, hfw₀⟩, rfl⟩
    · simp only [State.substLoan, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩; simp only [RegionAbs.substLoan, List.mem_map] at hz
      rcases hz with ⟨z₀, hz₀, rfl⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (absVal_containsLoan_false_of_fresh hfresh hA₀ hz₀)).2.2.2.2.1,
        Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inr ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩, rfl⟩
  · rintro ⟨w₀, (⟨id, z₀, hg₀, hfw₀⟩ | ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩), rfl⟩
    · refine .inl ⟨id, z₀.substLoan ℓ_new ℓ_old, by rw [State.substLoan_apply, hg₀]; rfl, ?_⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.2.1, hfw₀]; rfl
    · refine .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A₀, hA₀, rfl⟩, z₀.substLoan ℓ_new ℓ_old,
        List.mem_map.mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (absVal_containsLoan_false_of_fresh hfresh hA₀ hz₀)).2.2.2.2.1, hfw₀]; rfl

private theorem containsLoan_of_findSharedLoan? {u w : Val} {ℓ ℓ' : Loan}
    (hf : u.findSharedLoan? ℓ = some w) (hc : w.containsLoan ℓ' = Bool.true) :
    u.containsLoan ℓ' = Bool.true := by
  induction u with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => cases hf
  | left _ _ ih | right _ _ ih => exact ih hf
  | borrowMut ℓ₀ _ ih => simp [Val.containsLoan, ih hf]
  | loanShr ℓ₀ z ih =>
    simp only [Val.findSharedLoan?] at hf; split at hf
    · cases hf; simp [Val.containsLoan, hc]
    · simp [Val.containsLoan, ih hf]
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf
    cases h₀ : z₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [Val.containsLoan, ih₀ h₀]
    | none => rw [h₀] at hf; simp [Val.containsLoan, ih₁ hf]

private theorem evalVal_substLoan {Ω : State} {ρ : HLLCEnv} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr)
    {z : Val} (hno : z.containsLoan ℓ_new = Bool.false) {hv? : Option HLLC.Val}
    (hev : EvalVal Ω ρ z hv?) :
    EvalVal (Ω.substLoan ℓ_new ℓ_old) ρ (z.substLoan ℓ_new ℓ_old) hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut _ τ
  | ignored τ => exact .ignored τ
  | left _ _ ih => exact .left _ (ih hno)
  | right _ _ ih => exact .right _ (ih hno)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .pair (ih₀ hno.1) (ih₁ hno.2)
  | borrowMut _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .borrowMut _ (ih hno.2)
  | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .loanShr _ (ih hno.2)
  | @borrowShr ℓ τ w _ hfw hew ih =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    have hfw' : (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? (if ℓ == ℓ_old then ℓ_new else ℓ) =
        some (w.substLoan ℓ_new ℓ_old) := by
      rw [swapLoan_subst_self hne, state_findSharedLoanVal?_substLoan hfresh hu hu',
        swapLoan_involutive, hfw]; rfl
    exact .borrowShr τ hfw' (ih (Bool.eq_false_iff.mpr fun hc => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hfw with ⟨id, u, hg, hfu⟩ | ⟨A, hA, u, hu_m, hfu⟩
      · exact hfresh (.inl ⟨id, u, hg, containsLoan_of_findSharedLoan? hfu hc⟩)
      · exact hfresh (.inr ⟨A, hA, by simp [RegionAbs.containsLoan]; exact ⟨u, hu_m, containsLoan_of_findSharedLoan? hfu hc⟩⟩)))
  | @borrowRes ℓ τ w _ hfw hew ih =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    have hfw' : (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? (if ℓ == ℓ_old then ℓ_new else ℓ) =
        some (w.substLoan ℓ_new ℓ_old) := by
      rw [swapLoan_subst_self hne, state_findSharedLoanVal?_substLoan hfresh hu hu',
        swapLoan_involutive, hfw]; rfl
    exact .borrowRes τ hfw' (ih (Bool.eq_false_iff.mpr fun hc => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hfw with ⟨id, u, hg, hfu⟩ | ⟨A, hA, u, hu_m, hfu⟩
      · exact hfresh (.inl ⟨id, u, hg, containsLoan_of_findSharedLoan? hfu hc⟩)
      · exact hfresh (.inr ⟨A, hA, by simp [RegionAbs.containsLoan]; exact ⟨u, hu_m, containsLoan_of_findSharedLoan? hfu hc⟩⟩)))

private theorem val_substLoan_loan_ne {ℓ_new ℓ_old ℓ : Loan} (hne₁ : ℓ ≠ ℓ_new) (hne₂ : ℓ ≠ ℓ_old)
    (v : Val) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ ∧
    (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  have hb₁ : (ℓ == ℓ_new) = Bool.false := beq_false_of_ne hne₁
  have hb₂ : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne₂
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut]
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    by_cases h : ℓ' = ℓ_old
    · subst h; simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, hb₁, hb₂]
    · simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, h]
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    by_cases h : ℓ' = ℓ_old
    · subst h; simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, hb₁, hb₂, ih.1, ih.2]
    · simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, h, ih.1, ih.2]
  | left z _ ih | right z _ ih =>
    exact ih
  | pair z₀ z₁ ih₀ ih₁ =>
    simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, ih₀.1, ih₀.2, ih₁.1, ih₁.2]

theorem stateRel_substLoan_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {ℓ_new ℓ_old : Loan}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF (Ω_l.substLoan ℓ_new ℓ_old) ρ⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.substLoan ℓ_new ℓ_old) ρ := by
  have hwf' := hwf.preserves_substLoan hfresh hvalid
  let σ := swapLoan ℓ_new ℓ_old
  let Ω_r := Ω_l.substLoan ℓ_new ℓ_old
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  have hne_no : ℓ_new ≠ ℓ_old := fun he => hfresh (he ▸ State.containsLoan_of_validSubstLoan hvalid)
  have hqt_new_eq : qTargets ℓ_new = none := by
    cases h : qTargets ℓ_new with | none => rfl | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan hfresh (hqt ℓ_new q h).1)
  have hqt_old_eq : qTargets ℓ_old = none := by
    cases h : qTargets ℓ_old with
    | none => rfl
    | some q =>
      rcases hvalid with ⟨_, _, _, hnobr⟩ | ⟨hcs, _, _⟩
      · exact False.elim (hnobr (hqt ℓ_old q h).1)
      · exact False.elim ((hqt ℓ_old q h).2.1 hcs)
  have hqt_eq : ∀ ℓ, qTargets (σ ℓ) = qTargets ℓ := by
    intro ℓ; dsimp only [σ, swapLoan]
    by_cases h1 : ℓ = ℓ_old
    · subst h1; simp [hqt_new_eq, hqt_old_eq]
    · by_cases h2 : ℓ = ℓ_new
      · subst h2; simp [hne_no, hqt_new_eq, hqt_old_eq]
      · simp [h1, h2]
  have hfold_eq : ∀ ℓ,
      FracMap.add (fun ℓ' => f_pool (σ ℓ'))
        (FracMap.add (foldEnvFrac Ω_r.env (fun id ℓ' => fracsEnv id (σ ℓ')))
          (foldAbsFrac Ω_r.abs (fun a ℓ' => fracsOut a (σ ℓ')))) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsOut)) (σ ℓ) := fun ℓ => by
    dsimp only [Ω_r, State.substLoan]
    rw [foldEnvFrac_map_subst (Val.substLoan ℓ_new ℓ_old) fracsEnv σ, foldAbsFrac_substLoan]
    rfl
  have hfold_loan_eq : ∀ ℓ,
      foldEnvFrac Ω_r.env (fun id ℓ' => loanFracsEnv id (σ ℓ')) ℓ =
      foldEnvFrac Ω_l.env loanFracsEnv (σ ℓ) := fun ℓ => by
    dsimp only [Ω_r, State.substLoan]
    rw [foldEnvFrac_map_subst (Val.substLoan ℓ_new ℓ_old) loanFracsEnv σ]
  have hclshr_r : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr (σ ℓ) := fun ℓ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨A, hA, hca⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.1 ℓ ▸ hcw⟩
      · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
        exact .inr ⟨A₀, hA₀, (regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.2 ℓ ▸ hca⟩
    · rcases h with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
      · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [Ω_r, State.substLoan_apply, hg₀],
          (val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.1 ℓ |>.trans hcz⟩
      · exact .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀,
          (regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.2 ℓ |>.trans hca⟩
  have hcbor_r : ∀ ℓ, Ω_l.containsBorrowShrRes (σ ℓ) → Ω_r.containsBorrowShrRes ℓ := fun ℓ h => by
    rcases h with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
    · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [Ω_r, State.substLoan_apply, hg₀],
        (val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.1 ℓ |>.trans hcz⟩
    · exact .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀,
        (regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.1 ℓ |>.trans hca⟩
  have hfind_no_new : ∀ ℓ₀ w₀, Ω_l.findSharedLoanVal? ℓ₀ = some w₀ → w₀.containsLoan ℓ_new = Bool.false :=
    fun _ _ hf => Bool.eq_false_iff.mpr fun hc => hfresh (containsLoan_of_findSharedLoanVal? hf (.inr hc))
  isplitl []; · ipureintro; exact hwf'
  iexists (fun ℓ => L (σ ℓ)), (fun ℓ => S (σ ℓ)), uMap,
    (fun id ℓ => fracsEnv id (σ ℓ)), (fun id ℓ => loanFracsEnv id (σ ℓ)),
    (fun a ℓ => fracsReq a (σ ℓ)), (fun a ℓ => fracsOut a (σ ℓ)),
    (fun ℓ => f_pool (σ ℓ)), (ls_pool.map σ)
  isplitl []
  · ipureintro
    refine ⟨hnoTmp,
      by simpa [Ω_r, State.substLoan, List.map_map, Function.comp_def, RegionAbs.substLoan] using hnd,
      List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj _ _ he)) hls,
      fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov (σ ℓ) hs, swapLoan_involutive _ _ _⟩,
      fun ℓ hc => hpool_res (σ ℓ) ((hclshr_r ℓ).mp hc),
      ?_, ?_, ?_,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS (σ ℓ) hs,
      ?_, ?_, ?_, ?_⟩
    · intro ℓ ⟨id, w, hg, hcw⟩; rw [hfold_eq, hfold_loan_eq]
      rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.1] at hcw
      exact hshr_e (σ ℓ) ⟨id, z, hg₀, hcw⟩
    · intro ℓ A hA hca; rw [hfold_eq]
      rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      rw [(regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.2] at hca
      exact hshr_a (σ ℓ) A₀ hA₀ hca
    · intro ℓ q hq; rw [hfold_eq]
      obtain ⟨hbor, hnoc, hft⟩ := hqt (σ ℓ) q (by rw [hqt_eq]; exact hq)
      exact ⟨hcbor_r ℓ hbor, fun hc => hnoc ((hclshr_r ℓ).mp hc), hft⟩
    · intro ℓ v_shr' hf'
      rw [state_findSharedLoanVal?_substLoan hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr,
        Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval (σ ℓ) v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns_u, valMatchesLLBC_substLoan (hfind_no_new (σ ℓ) v_shr hf) hm⟩
    · intro ℓ u_pl hv_s hq hs
      obtain ⟨w_s, hfw, hew⟩ := hagree (σ ℓ) u_pl hv_s (by rw [hqt_eq]; exact hq) hs
      refine ⟨w_s.substLoan ℓ_new ℓ_old, ?_,
        evalVal_substLoan hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr (hfind_no_new (σ ℓ) w_s hfw) hew⟩
      rw [state_findSharedLoanVal?_substLoan hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr, hfw]; rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      have hne₁ : ℓ ≠ ℓ_new := fun he => hfresh (he ▸ hcl)
      have hne₂ : ℓ ≠ ℓ_old := fun he => by
        subst he
        rcases hvalid with ⟨hlm, _, _, _⟩ | ⟨hls', _, _⟩
        · exact hnmut hlm
        · exact hnshr hls'
      have hσ_id : σ ℓ = ℓ := by simp [σ, swapLoan, hne₁, hne₂]
      refine ⟨?_, fun hc => hnshr (hσ_id ▸ (hclshr_r ℓ).mp hc), ?_, by dsimp only; rw [hσ_id, heqL]⟩
      · rcases hcl with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
        · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg₀],
            (val_substLoan_loan_ne hne₁ hne₂ z).1.trans hcz⟩
        · refine .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀, ?_⟩
          simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hca ⊢
          rcases hca with ⟨z, hz, hcz⟩
          exact ⟨z.substLoan ℓ_new ℓ_old, ⟨z, hz, rfl⟩, (val_substLoan_loan_ne hne₁ hne₂ z).1.trans hcz⟩
      · rintro (⟨id, w, hg, hcw⟩ | ⟨A, hA, hca⟩)
        · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
          exact hnmut (.inl ⟨id, z, hg₀, (val_substLoan_loan_ne hne₁ hne₂ z).2 ▸ hcw⟩)
        · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
          simp only [RegionAbs.containsLoanMut, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hca
          rcases hca with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
          exact hnmut (.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨z, hz, (val_substLoan_loan_ne hne₁ hne₂ z).2 ▸ hcz⟩⟩)
    · intro ℓ us hs
      obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ us hs
      have hne₁ : ℓ ≠ ℓ_new := fun he => by subst he; simp [hqt_new_eq] at hq_some
      have hne₂ : ℓ ≠ ℓ_old := fun he => by subst he; simp [hqt_old_eq] at hq_some
      exact ⟨hq_some, by simp [σ, swapLoan, hne₁, hne₂, hSℓ]⟩
  · isplitl []; · iexact Hinv
    · isplitl [Henv]
      · rw [show Ω_r.env = Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env from rfl,
          BI.BigSepM.bigSepM_map]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} hget => ?_) $$ Henv
        have hno_v : v.containsLoan ℓ_new = Bool.false :=
          val_containsLoan_false_of_fresh hfresh (show Ω_l id = some v from hget)
        obtain ⟨_, _, _, _, _, hnobm_eq, hisbot_eq⟩ := val_substLoan_props ℓ_new ℓ_old hno_v
        iintro Hid
        icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, %⟨hvar, hno_r, hbot⟩, Hpt, Hov⟩
        iapply (OwnIdEntry_equiv id (v.substLoan ℓ_new ℓ_old)).mpr
        iexists v_llbc, hv; isplitl []
        · ipureintro
          exact ⟨hvar, fun hn => hnobm_eq.trans (hno_r hn), fun hnb => hbot (by simpa [hisbot_eq] using hnb)⟩
        · iframe Hpt; iapply (ownValLoanFrac_substLoan hno_v); iexact Hov
      · isplitl [Habs]
        · dsimp only [OwnAbsList, Ω_r, State.substLoan]; rw [BI.BigSepL.bigSepL_map]
          iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ A => OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A)
            (fun {_ A} hmem => ?_)) $$ Habs
          have hmemA : A ∈ Ω_l.abs := List.mem_of_getElem? hmem
          dsimp only [Function.comp_def, RegionAbs.substLoan]
          exact ownAbsEntry_substLoan (fun v hv => absVal_containsLoan_false_of_fresh hfresh hmemA hv)
        · rw [shrTokBag_map σ L S f_pool (ls_pool.map σ)]
          have hmap2 : (ls_pool.map σ).map σ = ls_pool := by
            rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive]
          rw [hmap2]; iexact Hpool

private theorem nodup_of_count_le_one {α : Type} [DecidableEq α] {xs : List α}
    (hc : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun x => ?_⟩
    · have h1 : xs.count a ≥ 1 := List.count_pos_iff.mpr hm
      have h2 := hc a; simp at h2; omega
    · have h2 := hc x; simp only [List.count_cons] at h2; split at h2 <;> omega

private theorem list_le_sum {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · simp
    · have := ih hy; simp; omega

private theorem nodup_loansMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A : RegionAbs}
    (hA : A ∈ Ω.abs) : (regionAbsLoanMutTys A).map Prod.fst |>.Nodup := by
  have hcv : ∀ v : Val, ∀ ℓ, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := by
    intro v ℓ; induction v with
    | loanMut ℓ' _ =>
      by_cases hll : ℓ' = ℓ <;> simp [activeLoanMutTys, Val.countLoanMut, hll]
      · intro h; exact hll h.symm
    | pair _ _ ih₀ ih₁ => simp only [activeLoanMutTys, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeLoanMutTys, Val.countLoanMut]
  refine nodup_of_count_le_one fun ℓ => ?_
  have hcnt : ((regionAbsLoanMutTys A).map Prod.fst).count ℓ ≤ A.countLoanMut ℓ := by
    have hmem_c : ∀ vs : List Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
        (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
      induction vs with
      | nil => simp
      | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
    exact Nat.le_of_eq (hmem_c A.vals)
  have hsum : A.countLoanMut ℓ ≤ Ω.absCountLoanMut ℓ :=
    list_le_sum (List.mem_map_of_mem hA)
  exact Nat.le_trans hcnt (Nat.le_trans hsum (hwf.uniqueLoanMut ℓ).2.2.1)

private theorem nodup_borrowsMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A : RegionAbs}
    (hA : A ∈ Ω.abs) : (regionAbsBorrowMutTys A).map Prod.fst |>.Nodup := by
  have hcv : ∀ v : Val, ∀ ℓ, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v ℓ; induction v with
    | borrowMut ℓ' z _ =>
      simp only [activeBorrowMutTys, Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ =>
      simp only [activeBorrowMutTys, List.map_append, List.count_append, Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, Val.countBorrowMut]
  refine nodup_of_count_le_one fun ℓ => ?_
  have hcnt : ((regionAbsBorrowMutTys A).map Prod.fst).count ℓ ≤ A.countBorrowMut ℓ := by
    have hmem_c : ∀ vs : List Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
        (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
      induction vs with
      | nil => simp
      | cons v vs ih => simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]; have := hcv v ℓ; omega
    exact hmem_c A.vals
  have hsum : A.countBorrowMut ℓ ≤ Ω.absCountBorrowMut ℓ :=
    list_le_sum (List.mem_map_of_mem hA)
  exact Nat.le_trans hcnt (Nat.le_trans hsum (hwf.uniqueBorrowMut ℓ).2.2.1)

private def slotListSep {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → HLLC.Val → IProp GF) :
    List (Loan × Ty) → List HLLC.Val → IProp GF
  | [], [] => iprop(emp)
  | p :: rest, hv :: hvs => iprop(slotSep p hv ∗ slotListSep slotSep rest hvs)
  | _, _ => iprop(False)

private theorem slotListSep_append_cons {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → HLLC.Val → IProp GF)
    (pre suf : List (Loan × Ty)) (p : Loan × Ty) (hvs₁ hvs₂ : List HLLC.Val) (hv : HLLC.Val)
    (hlen : hvs₁.length = pre.length) :
    slotListSep slotSep (pre ++ p :: suf) (hvs₁ ++ hv :: hvs₂) ⊢
      slotSep p hv ∗ slotListSep slotSep (pre ++ suf) (hvs₁ ++ hvs₂) := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => exact .rfl | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with
    | nil => cases hlen
    | cons w hvs₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [List.cons_append, slotListSep]
      iintro ⟨Hq, Hrest⟩
      icases (ih hvs₁ hlen) $$ Hrest with ⟨Hp, Hs⟩
      isplitl [Hp]; · iexact Hp
      · isplitl [Hq]; · iexact Hq
        · iexact Hs

private def toTypedSlot (p : Loan × Ty) : Loan × HLLC.Ty := (p.1, eraseTySharp p.2)

private theorem lookupLoanVal_append_self {pre suf : List (Loan × Ty)} {p : Loan × Ty}
    {hvs₁ hvs₂ : List HLLC.Val} {hv : HLLC.Val}
    (hlen : hvs₁.length = pre.length) (hnot : p.1 ∉ pre.map Prod.fst) :
    lookupLoanVal (((pre ++ p :: suf).map toTypedSlot).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot p) = hv := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => simp [lookupLoanVal, toTypedSlot] | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : toTypedSlot q ≠ toTypedSlot p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private theorem lookupLoanVal_append_ne {pre suf : List (Loan × Ty)} {p q : Loan × Ty}
    {hvs₁ hvs₂ : List HLLC.Val} {hv : HLLC.Val}
    (hlen : hvs₁.length = pre.length) (hne : q.1 ≠ p.1) :
    lookupLoanVal (((pre ++ p :: suf).map toTypedSlot).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot q) =
      lookupLoanVal (((pre ++ suf).map toTypedSlot).zip (hvs₁ ++ hvs₂)) (toTypedSlot q) := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => _ | cons _ _ => cases hlen
    have hne' : toTypedSlot p ≠ toTypedSlot q := fun h => hne (congrArg Prod.fst h).symm
    simp [lookupLoanVal, hne']
  | cons r pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hqr : toTypedSlot r = toTypedSlot q
    · simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanVal, List.findSome?_cons,
        beq_iff_eq, hqr, ↓reduceIte]
    · have ih' := ih hlen
      simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanVal, List.findSome?_cons,
        beq_false_of_ne hqr, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      exact ih'

private theorem slotListSep_perm {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → HLLC.Val → IProp GF)
    {slots₁ slots₂ : List (Loan × Ty)} {hvs : List HLLC.Val}
    (hperm : slots₁.Perm slots₂) (hnd : (slots₂.map Prod.fst).Nodup)
    (hlen : hvs.length = slots₂.length) :
    slotListSep slotSep slots₂ hvs ⊢
      slotListSep slotSep slots₁
        (slots₁.map (fun p => lookupLoanVal ((slots₂.map toTypedSlot).zip hvs) (toTypedSlot p))) := by
  have hsplit_mem : ∀ {α : Type} {x : α} {xs : List α}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
    intro α x xs hx; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, suf, rfl⟩ := ih hy; exact ⟨y :: pre, suf, rfl⟩
  have hsplit_idx : ∀ {α : Type} (k : Nat) (xs : List α), k < xs.length →
      ∃ (pre : List α) (x : α) (suf : List α), xs = pre ++ x :: suf ∧ pre.length = k := by
    intro α k; induction k with
    | zero => intro xs hk; cases xs with | nil => cases hk | cons x xs => exact ⟨[], x, xs, rfl, rfl⟩
    | succ k ih =>
      intro xs hk; cases xs with | nil => cases hk | cons y ys =>
      obtain ⟨pre, x, suf, rfl, hlen⟩ := ih ys (Nat.lt_of_succ_lt_succ hk)
      exact ⟨y :: pre, x, suf, rfl, congrArg Nat.succ hlen⟩
  induction slots₁ generalizing slots₂ hvs with
  | nil =>
    have hnil := hperm.nil_eq; subst hnil
    cases hvs with | nil => exact .rfl | cons _ _ => cases hlen
  | cons p rest ih =>
    obtain ⟨pre, suf, rfl⟩ := hsplit_mem (hperm.subset List.mem_cons_self)
    obtain ⟨hvs₁, hv, hvs₂, rfl, hlen₁⟩ := hsplit_idx pre.length hvs (by rw [hlen]; simp)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
    have hnot_pre : p.1 ∉ pre.map Prod.fst := fun hm => hnd.2.2 p.1 hm p.1 List.mem_cons_self rfl
    have hperm_rest : rest.Perm (pre ++ suf) :=
      (hperm.trans List.perm_middle).cons_inv
    have hnd_rest : ((pre ++ suf).map Prod.fst).Nodup := by
      simp only [List.map_append, List.nodup_append]
      exact ⟨hnd.1, hnd.2.1.2, fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hlen_rest : (hvs₁ ++ hvs₂).length = (pre ++ suf).length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hnd_1 : ((p :: rest).map Prod.fst).Nodup :=
      (hperm.map Prod.fst).nodup_iff.mpr (by
        simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
        exact hnd)
    simp only [List.map_cons, List.nodup_cons] at hnd_1
    have hmap_rest : rest.map (fun q => lookupLoanVal (((pre ++ p :: suf).map toTypedSlot).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot q)) =
        rest.map (fun q => lookupLoanVal (((pre ++ suf).map toTypedSlot).zip (hvs₁ ++ hvs₂)) (toTypedSlot q)) := by
      refine List.map_congr_left fun q hq => ?_
      have hne : q.1 ≠ p.1 := fun he => hnd_1.1 (he ▸ List.mem_map_of_mem hq)
      exact lookupLoanVal_append_ne hlen₁ hne
    rw [List.map_cons, lookupLoanVal_append_self hlen₁ hnot_pre, hmap_rest]
    dsimp only [slotListSep]
    refine (slotListSep_append_cons slotSep pre suf p hvs₁ hvs₂ hv hlen₁).trans ?_
    exact BI.sep_mono .rfl (ih hperm_rest hnd_rest hlen_rest)

private theorem loansMutTyped_eq_map (A : RegionAbs) :
    A.loansMutTyped = (regionAbsLoanMutTys A).map toTypedSlot := by
  have hv : ∀ v : Val, v.activeLoansMutTyped = (activeLoanMutTys v).map toTypedSlot := fun v => by
    induction v <;> simp [Val.activeLoansMutTyped, activeLoanMutTys, toTypedSlot, *]
  rcases A with ⟨a, r, vs⟩; dsimp only [RegionAbs.loansMutTyped, regionAbsLoanMutTys]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [hv, ih]

private theorem borrowsMutTyped_eq_map (A : RegionAbs) :
    A.borrowsMutTyped = (regionAbsBorrowMutTys A).map toTypedSlot := by
  have hv : ∀ v : Val, v.activeBorrowsMutTyped = (activeBorrowMutTys v).map toTypedSlot := fun v => by
    induction v <;> simp [Val.activeBorrowsMutTyped, activeBorrowMutTys, toTypedSlot, *]
  rcases A with ⟨a, r, vs⟩; dsimp only [RegionAbs.borrowsMutTyped, regionAbsBorrowMutTys]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [hv, ih]

private theorem absMutLoanInputs_eq_slotListSep {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (L : Loan → LLBC.Loan) (slots : List (Loan × Ty)) (hvs : List HLLC.Val) :
    absMutLoanInputs (GF := GF) L slots hvs =
      slotListSep (fun p hv => iprop(∃ (u_pl : LLBC.Unnamed) (v_in_llbc : LLBC.Val),
        (u_pl ↦anon (.borrowMut (L p.1) v_in_llbc)) ∗ ⌜OwnPlainValTy p.2 v_in_llbc hv⌝)) slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases p with ⟨ℓ, τ⟩; cases hvs with
    | nil => rfl
    | cons _ _ => dsimp only [absMutLoanInputs, slotListSep]; rw [ih]

private theorem absMutBorrowOutputs_eq_slotListSep {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (L : Loan → LLBC.Loan) (slots : List (Loan × Ty)) (hvs : List HLLC.Val) :
    absMutBorrowOutputs (GF := GF) L slots hvs =
      slotListSep (fun p hv => iprop(∃ (u_pl : LLBC.Unnamed) (v_out_llbc : LLBC.Val),
        (u_pl ↦anon (.borrowMut (L p.1) v_out_llbc)) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)) slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases p with ⟨ℓ, τ⟩; cases hvs with
    | nil => rfl
    | cons _ _ => dsimp only [absMutBorrowOutputs, slotListSep]; rw [ih]

private theorem list_perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih => exact .append_left _ ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mem_abs_eq_of_nodup {abs : List RegionAbs} (hnd : (abs.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs) (hEq : B.absId = A.absId) : B = A := by
  induction abs with
  | nil => cases hA
  | cons X xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hA hB
    rcases hB with rfl | hB <;> rcases hA with rfl | hA
    · rfl
    · exact False.elim (hnd.1 (hEq ▸ List.mem_map_of_mem hA))
    · exact False.elim (hnd.1 (hEq.symm ▸ List.mem_map_of_mem hB))
    · exact ih hnd.2 hA hB

private theorem ownAbsEntry_absPerm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {A : RegionAbs} {vals' : List Val}
    (hperm : A.vals.Perm vals')
    (hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup)
    (hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup) :
    let A' : RegionAbs := { A with vals := vals' }
    let m' := A'.loansMutTyped.length
    let n := A.borrowsMutTyped.length
    let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
    let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
    let argsForA := A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))
    let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))
    let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
    let tmpScratch := 1 + m' + n + 1
    let body := letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
    let ρ' := ρ.set (backVar A.absId) (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0))))
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A ⊢
      OwnAbsEntry E prog_hllc L S ρ' q_req f_out A' := by
  intro A' m' n inVars' outVars argsForA outExprs' callA tmpScratch body ρ'
  have hperm_lm : (regionAbsLoanMutTys A).Perm (regionAbsLoanMutTys A') := list_perm_flatMap _ hperm
  have hperm_bm : (regionAbsBorrowMutTys A').Perm (regionAbsBorrowMutTys A) := list_perm_flatMap _ hperm.symm
  have hnd_lm_A' : ((regionAbsLoanMutTys A').map Prod.fst).Nodup :=
    (hperm_lm.map Prod.fst).nodup_iff.mp hnd_lm_A
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#HagA, %v_back, %rawHeld, ⟨%hvb, %hq_req⟩, Hraw, %hf_out, Hfun⟩
  isplitl []; · iapply (TriplesAddrAgree.mono (NestedShrTriple.perm hperm)) $$ HagA
  iexists (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))), rawHeld; isplitl []
  · ipureintro; refine ⟨by simp [A', ρ', HLLCEnv.lookup?_set], fun ℓ hs => ?_⟩
    simpa [A', RegionAbs.containsLoanShr, hperm.mem_iff] using hq_req ℓ hs
  · isplitl [Hraw]; · iexact Hraw
    · isplitl []
      · ipureintro; intro ℓ
        have hany : vals'.any (Val.containsBorrowShrRes ℓ) = A.vals.any (Val.containsBorrowShrRes ℓ) :=
          Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, hperm.mem_iff])
        simpa [A', RegionAbs.containsBorrowShrRes, hany] using hf_out ℓ
      · iintro %inHVs %hlen
        have hlen_l : inHVs.length = (regionAbsLoanMutTys A').length := by
          simpa [regionAbsLoanMutTys_length] using hlen
        have hlen_in : inHVs.length = A'.loansMutTyped.length := by
          rw [hlen_l, loansMutTyped_eq_map A', List.length_map]
        let inHVs_old := A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip inHVs))
        have hlen_old : inHVs_old.length = A.numLoansMut := by
          dsimp only [inHVs_old]
          rw [← regionAbsLoanMutTys_length, loansMutTyped_eq_map A, List.length_map, List.length_map]
        icases Hfun $$ %inHVs_old %hlen_old with ⟨%outHVs, ⟨%hlen_out, %happ⟩, Hvs⟩
        have hlen_b : outHVs.length = (regionAbsBorrowMutTys A).length := by
          simpa [regionAbsBorrowMutTys_length] using hlen_out
        have hlen_out' : outHVs.length = A.borrowsMutTyped.length := by
          rw [hlen_b, borrowsMutTyped_eq_map A, List.length_map]
        let retHVs' := A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip outHVs))
        iexists retHVs'; isplitl []
        · ipureintro; refine ⟨?_, fun Ψ => wp_app_absPermClosure A vals' hvb hlen_in hlen_out' happ Ψ⟩
          dsimp only [retHVs']
          rw [← regionAbsBorrowMutTys_length, borrowsMutTyped_eq_map A', List.length_map, List.length_map]
        · iintro %ls_in %hcov_in Hmut Hshr Hraw'
          have hin_eq : inHVs_old = (regionAbsLoanMutTys A).map
              (fun p => lookupLoanVal (((regionAbsLoanMutTys A').map toTypedSlot).zip inHVs) (toTypedSlot p)) := by
            simp [inHVs_old, loansMutTyped_eq_map, List.map_map, Function.comp_def]
          have hmut_perm : absMutLoanInputs (GF := GF) L (regionAbsLoanMutTys A') inHVs ⊢
              absMutLoanInputs L (regionAbsLoanMutTys A) inHVs_old := by
            rw [hin_eq, absMutLoanInputs_eq_slotListSep, absMutLoanInputs_eq_slotListSep]
            exact slotListSep_perm _ hperm_lm hnd_lm_A' hlen_l
          ihave Hmut' := hmut_perm $$ Hmut
          imod Hvs $$ %ls_in %hcov_in Hmut' Hshr Hraw' with ⟨%ls_out, %hcov_out, Hout, Hshr_out⟩
          imodintro; iexists ls_out; isplitl []; · ipureintro; exact hcov_out
          · isplitl [Hout]
            · have hout_eq : retHVs' = (regionAbsBorrowMutTys A').map
                  (fun p => lookupLoanVal (((regionAbsBorrowMutTys A).map toTypedSlot).zip outHVs) (toTypedSlot p)) := by
                simp [retHVs', borrowsMutTyped_eq_map, List.map_map, Function.comp_def]
              rw [hout_eq, absMutBorrowOutputs_eq_slotListSep, absMutBorrowOutputs_eq_slotListSep]
              iapply (slotListSep_perm _ hperm_bm hnd_bm_A hlen_b)
              iexact Hout
            · iexact Hshr_out

theorem stateRel_absPerm_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A : RegionAbs} {vals' : List Val} {k_r : HLLC.Expr}
    {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals') (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((synthesizeAbsPermCont A vals' k_r).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId vals') ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length
  let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let argsForA := A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))
  let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars))
  let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
  let tmpScratch := 1 + m' + n + 1
  let body := letTuple inVars' (.var (tmpVar 0))
    (letTuple outVars callA (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
  let v_back' : HLLC.Val := .lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))
  let ρ' := ρ.set (backVar A.absId) v_back'
  have hρ_sym : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ => by
    simp [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ A.absId]
  have hwf' := hwf.preserves_absPerm hA hperm huniq hρ_sym
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := nodup_loansMut_of_mem hwf.wf hmemA
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := nodup_borrowsMut_of_mem hwf.wf hmemA
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w
    simp only [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    have hall_A : ∀ B ∈ Ω_l.abs, B.absId = A.absId → B = A := fun B hB hBid =>
      mem_abs_eq_of_nodup hwf.wf.allUniqueAbs hmemA hB hBid
    constructor
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · simp only [State.updateAbsVals, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
          simp only [beq_self_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hperm.mem_iff.mpr hz, hfz⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hz, hfz⟩
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · by_cases hBid : B.absId = A.absId
        · have rfl_B := hall_A B hB hBid; subst rfl_B
          refine .inr ⟨A', List.mem_map.mpr ⟨B, hB, by simp [A']⟩, z, hperm.mem_iff.mp hz, hfz⟩
        · refine .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, z, hz, hfz⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  rw [wp_substMany_synthesizeAbsPermCont A vals' k_r Φ]
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · unfold OwnStateWith
    icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      #Hinv, Henv, Habs, Hpool⟩
    icases (OwnAbsList.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
    have hnotmp' : ρ'.NoTmpVars := fun j => by
      simp [ρ', HLLCEnv.lookup?_set, (backVar_ne_tmpVar A.absId j).symm, hnoTmp j]
    have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId vals').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
      foldAbsFrac_updateAbsVals fracsOut A.absId vals'
    have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hc =>
      hc.imp id fun ⟨B, hB, hs⟩ => by
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
          exact ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanShr, hperm.mem_iff] using hs⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hs; exact ⟨B₀, hB₀, hs⟩
    have hcbor_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ := fun ℓ hc =>
      hc.imp id fun ⟨B₀, hB₀, hs⟩ => by
        by_cases hBid : B₀.absId = A.absId
        · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
          exact ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, by simpa [A', RegionAbs.containsBorrowShrRes, hperm.mem_iff] using hs⟩
        · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hs⟩
    iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      have henv_eq : (Ω_l.updateAbsVals A.absId vals').env = Ω_l.env := rfl
      simp only [hfold_out, henv_eq]
      refine ⟨hnotmp', ?_, hls, hcov,
        fun ℓ hc => hpool_res ℓ (hclshr_eq ℓ hc),
        hshr_e, ?_, ?_, hS, ?_,
        (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ),
        ?_, hS_ext⟩
      · have hmeq : ((Ω_l.updateAbsVals A.absId vals').abs.map RegionAbs.absId) = Ω_l.abs.map RegionAbs.absId := by
          dsimp only [State.updateAbsVals]; rw [List.map_map]; refine List.map_congr_left fun B _ => ?_
          dsimp only [Function.comp_def]; cases h : B.absId == A.absId <;> simp
        rw [hmeq]; exact hnd
      · intro ℓ B hB hc
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have hmeq := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst hmeq
          simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
          exact hshr_a ℓ B₀ hB₀ (by simpa [RegionAbs.containsLoanShr, hperm.mem_iff] using hc)
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        exact ⟨hcbor_imp ℓ hbor, fun hc => hnoc (hclshr_eq ℓ hc), hft⟩
      · intro ℓ v_shr hf'
        obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
        exact ⟨u_pl, hv_s, hSℓ, hns_u, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, fun hc => hnshr (hclshr_eq ℓ hc), ?_, heqL⟩
        · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
          · exact .inl hE
          · by_cases hBid : B₀.absId = A.absId
            · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
              exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, by simpa [A', RegionAbs.containsLoan, hperm.mem_iff] using hc⟩
            · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact hnmut (.inl hE)
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
            · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
              exact hnmut (.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanMut, hperm.mem_iff] using hc⟩)
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
              exact hnmut (.inr ⟨B₀, hB₀, hc⟩)
    · isplitl []; · iexact Hinv
      · isplitl [Henv]
        · dsimp only [State.updateAbsVals]
          iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
          exact OwnIdEntry.congr_env (by simp [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar]) fun σ _ => (hρ_sym σ).symm
        · isplitl [HA Hrest]
          · dsimp only [State.updateAbsVals]
            iapply (OwnAbsList.updateAbsVals (vals' := vals') hnd hmemA).mpr
            isplitl [HA]
            · iapply (ownAbsEntry_absPerm hperm hnd_lm_A hnd_bm_A); iexact HA
            · iapply (OwnAbsList.congr_env fun B hB => ?_) $$ Hrest
              simp only [List.mem_filter, bne_iff_ne] at hB
              simp [ρ', HLLCEnv.lookup?_set, mt backVar_inj.mp hB.2]
          · iexact Hpool
  · iexact Hwp

theorem hasPlainTy_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasPlainTy v.ty = Bool.true := by
  induction v with
  | lit l => cases l <;> rfl
  | sym σ τ => simp [Val.hasPlainTy, Val.ty]
  | left v _ ih => simp [Val.hasPlainTy, Val.ty, ih h]
  | right v _ ih => simp [Val.hasPlainTy, Val.ty, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasPlainTy, Val.ty, ih₀ h.1, ih₁ h.2]
  | _ => simp [Val.isPlainVal] at h

private theorem valMatchesLLBC_of_isPlainVal {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {v : Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} (hp : v.isPlainVal = Bool.true)
    (hm : ValMatchesLLBC L S ρ v u_llbc hu) :
    EvalVal Ω ρ v (some hu) ∧ OwnPlainValTy v.ty u_llbc hu := by
  induction v generalizing u_llbc hu with
  | lit l =>
    rcases hm with ⟨rfl, rfl⟩; refine ⟨.lit l, ?_⟩
    cases l <;> constructor
  | sym σ τ =>
    rcases hm with ⟨hρ, hp_ty, _⟩
    exact ⟨by rw [← hρ]; exact .sym σ τ, hp_ty⟩
  | left z τ₁ ih =>
    rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀
    exact ⟨.left τ₁ hev₀, .left hp₀ hsz⟩
  | right z τ₀ ih =>
    rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀
    exact ⟨.right τ₀ hev₀, .right hp₀ hsz⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨hev₀, hp₀⟩ := ih₀ hp.1 hm₀
    obtain ⟨hev₁, hp₁⟩ := ih₁ hp.2 hm₁
    exact ⟨.pair hev₀ hev₁, .pair hp₀ hp₁⟩
  | _ => simp [Val.isPlainVal] at hp

private theorem evalVal_eq_of_ownValLoanFrac_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hu : HLLC.Val}
    (hp : v.isPlainVal = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hu ⊢ ⌜EvalVal Ω ρ v (some hu)⌝ := by
  iintro Hv
  icases OwnValLoanFrac.valMatchesLLBC $$ Hv with %hm
  ipureintro
  exact (valMatchesLLBC_of_isPlainVal (Ω := Ω) hp hm).1

private theorem evalVal_eq_of_ownValFrac_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {f : FracMap} {v : Val} {v_llbc : LLBC.Val} {hu : HLLC.Val}
    (hp : v.isPlainVal = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hu ⊢ ⌜EvalVal Ω ρ v (some hu)⌝ := by
  unfold OwnValFrac; iintro ⟨%_, Hv⟩
  iapply (evalVal_eq_of_ownValLoanFrac_plain hp) $$ Hv

theorem ownShrPayload_plain_cells {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {v : Val} {τ : Ty}
    {v_llbc : LLBC.Val} {hu : HLLC.Val} (hp : v.hasPlainTy τ = Bool.true) :
    OwnShrPayload (GF := GF) L S ρ q a fb fl v v_llbc hu ⊢
      ⌜OwnPlainValTy τ v_llbc hu ∧ fb = FracMap.empty ∧ fl = FracMap.empty⌝ ∗
        shrValCellsN q.val a v_llbc := by
  induction v generalizing q τ a fb fl v_llbc hu with
  | lit l =>
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨rfl, rfl, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; refine ⟨?_, hfb, hfl⟩
    cases l <;> cases τ <;> simp [Val.hasPlainTy] at hp
    · exact .bool _
    · exact .int _
    · exact .unit
  | sym _ τ₀ =>
    simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨_, hpt, _, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨hpt, hfb, hfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨rfl, rfl, rfl, rfl⟩, H₀, H₁⟩
    icases ih₀ hp.1 $$ H₀ with ⟨%⟨p₀, rfl, rfl⟩, Hc₀⟩
    icases ih₁ hp.2 $$ H₁ with ⟨%⟨p₁, rfl, rfl⟩, Hc₁⟩
    dsimp only [shrValCellsN]
    rw [show NFrac.step .fst q.val = (q.step .fst).val from rfl,
        show NFrac.step .snd q.val = (q.step .snd).val from rfl]
    iframe Hc₀ Hc₁
    ipureintro; exact ⟨.pair p₀ p₁, by simp, by simp⟩
  | left _ τ₁' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₀⟩
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁_llbc, %h₀, %⟨rfl, hsz, rfl⟩, Htag, H, Hpad⟩
    icases ih hp₀ $$ H with ⟨%⟨p₀, hfb, hfl⟩, Hc⟩
    dsimp only [shrValCellsN]
    rw [show q.val.here = Qnn.ofQp q.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
        show NFrac.step .left q.val = (q.step .left).val from rfl]
    iframe Htag Hc Hpad
    ipureintro; exact ⟨.left p₀ hsz, hfb, hfl⟩
  | right _ τ₀' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₁⟩
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀_llbc, %h₀, %⟨rfl, hsz, rfl⟩, Htag, H, Hpad⟩
    icases ih hp₁ $$ H with ⟨%⟨p₀, hfb, hfl⟩, Hc⟩
    dsimp only [shrValCellsN]
    rw [show q.val.here = Qnn.ofQp q.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
        show NFrac.step .right q.val = (q.step .right).val from rfl]
    iframe Htag Hc Hpad
    ipureintro; exact ⟨.right p₀ hsz, hfb, hfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [Val.hasPlainTy] at hp

private theorem holeToExprHLLC_insideAbs_false {h : Hole} {e : HLLC.Expr}
    (he : holeToExprHLLC h = some e) : h.insideAbs = Bool.false := by
  induction h generalizing e with
  | id _ => rfl
  | abs _ _ => cases he
  | step h δ ih =>
    cases δ <;> simp only [holeToExprHLLC] at he <;> try contradiction
    all_goals first
      | exact ih he
      | (cases h1 : holeToExprHLLC h <;> simp [h1] at he; exact ih h1)

private theorem not_sym_of_freshSym {Ω : State} {σ : SymId} (hfresh : Ω.FreshSym σ) :
    (∀ id v, Ω id = some v → v.containsSym σ = Bool.false) ∧
    (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.containsSym σ = Bool.false) :=
  ⟨fun id v hg => Bool.eq_false_iff.mpr fun hc => hfresh (.inl ⟨id, v, hg, hc⟩),
   fun A hA v hv => Bool.eq_false_iff.mpr fun hc =>
     hfresh (.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, hc⟩⟩)⟩

private theorem evalVal_congr_toSymbolic {Ω_l Ω_r : State} {ρ ρ' : HLLCEnv}
    {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hp : v.isPlainVal = Bool.true)
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some v ∧ w_s.update vh' (.sym σ τ) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ'))
    (hρ_new : ρ'.lookup? (symVar σ) = some hv)
    (hev_v : EvalVal Ω_l ρ v (some hv))
    (hno_sym_find : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsSym σ = Bool.false) :
    ∀ {z : Val} {hv? : Option HLLC.Val}, z.containsSym σ = Bool.false → EvalVal Ω_l ρ z hv? →
      EvalVal Ω_r ρ' z hv? ∧
        (∀ vh' z', z.lookup vh' = some v → z.update vh' (.sym σ τ) = some z' → EvalVal Ω_r ρ' z' hv?) := by
  have hev_sym : EvalVal Ω_r ρ' (.sym σ τ) (some hv) := by rw [← hρ_new]; exact .sym σ τ
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨.lit l, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      have hdet := EvalVal.det (EvalVal.lit l (Ω := Ω_l) (ρ := ρ)) hev_v
      cases hdet; exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ' τ' =>
    have hne : σ' ≠ σ := fun he => by subst he; simp [Val.containsSym] at hns
    refine ⟨by rw [← hρ_old σ' hne]; exact .sym σ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      have hdet := EvalVal.det (EvalVal.sym σ' τ' (Ω := Ω_l) (ρ := ρ)) hev_v
      rw [hdet]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ' | loanMut _ τ' | ignored τ' =>
    refine ⟨by constructor, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @pair z₀ z₁ _ _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    obtain ⟨ih0a, ih0b⟩ := ih₀ hns.1; obtain ⟨ih1a, ih1b⟩ := ih₁ hns.2
    refine ⟨.pair ih0a ih1a, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu
      have hdet := EvalVal.det (.pair ‹_› ‹_›) hev_v
      rw [hdet]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (ih0b vh'' z₀' hl hup) ih1a
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair ih0a (ih1b vh'' z₁' hl hup)
  | left τ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.left τ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalVal.det (.left τ' h) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (ihb vh'' z₀' hl hup)
  | right τ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.right τ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalVal.det (.right τ' h) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (ihb vh'' z₀' hl hup)
  | borrowMut ℓ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.borrowMut ℓ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (ihb vh'' z₀' hl hup)
  | loanShr ℓ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.loanShr ℓ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (ihb vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv_w hfw hew ih =>
    obtain ⟨iha, ihb⟩ := ih (hno_sym_find ℓ' w_s hfw)
    have hev' : EvalVal Ω_r ρ' (.borrowShr ℓ' τ') hv_w := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' iha
      · exact .borrowShr τ' hfw' (ihb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' _ hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv_w hfw hew ih =>
    obtain ⟨iha, ihb⟩ := ih (hno_sym_find ℓ' w_s hfw)
    have hev' : EvalVal Ω_r ρ' (.borrowRes ℓ' τ') hv_w := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' iha
      · exact .borrowRes τ' hfw' (ihb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' _ hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem stripLoans_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.stripLoans = v := by
  cases v <;> simp [Val.isPlainVal] at h <;> rfl

private theorem agree_of_step_toSymbolic {qTargets : FracMap} {Ω_l Ω_r : State}
    {ρ : HLLCEnv} {S : ShrCtx} {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hfresh : Ω_l.FreshSym σ) (hp : v.isPlainVal = Bool.true) (hev_v : EvalVal Ω_l ρ v (some hv))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some v ∧ w_s.update vh' (.sym σ τ) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ShrCtxLocalEvalAgree qTargets Ω_r (ρ.set (symVar σ) hv) S := by
  let ρ' := ρ.set (symVar σ) hv
  have hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') := fun σ' hne => by
    simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
  have hρ_new : ρ'.lookup? (symVar σ) = some hv := by simp [ρ', HLLCEnv.lookup?_set]
  have hno_sym_find : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsSym σ = Bool.false :=
    fun ℓ' w_s hfw => Bool.eq_false_iff.mpr fun hc =>
      hfresh (EnvState.containsSym_of_findSharedLoanVal? hfw hc)
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  obtain ⟨heva, hevb⟩ := evalVal_congr_toSymbolic hp hstep hρ_old hρ_new hev_v hno_sym_find
    (hno_sym_find ℓ w_s hfw) hew
  rcases hstep ℓ w_s hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
  · exact ⟨w_s, hfw', heva⟩
  · exact ⟨w_s', hfw', hevb vh' w_s' hl' hu'⟩

private theorem wp_holeOrVal_of_isPlain {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {h : Hole} {v : Val}
    {e_v : HLLC.Expr} {hv : HLLC.Val}
    (hlook : Ω.lookup h = some v) (hp : v.isPlainVal = Bool.true)
    (he : HoleOrValToExprHLLC Ω h v e_v) (hev : EvalVal Ω ρ v (some hv))
    (hprev : (∀ σ₀ τ₀, v ≠ .sym σ₀ τ₀) → holeToExprHLLC h = some e_v → evalHolePrev? ρ h = some hv)
    (Φ : HLLC.Iris.Post GF) :
    HLLC.Iris.wp E prog (e_v.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) := by
  cases he with
  | noneHole _ htr_v =>
    exact wp_substMany_translateValDefault htr_v (EvalValDefault.of_evalVal_some hev) Φ
  | someHole hsome =>
    refine wp_substMany_holeToExprStateHLLC hsome ?_ ?_ ?_ Φ
    · intro σ₀ τ₀ hm
      simp only [hlook, stripLoans_of_isPlainVal hp, Option.map_some, Option.some.injEq] at hm
      cases hm; exact (EvalVal.det hev (.sym σ₀ τ₀)).symm
    · intro ℓ σ₀ τ₀ hm
      simp only [hlook, stripLoans_of_isPlainVal hp, Option.map_some, Option.some.injEq] at hm
      cases hm; simp [Val.isPlainVal] at hp
    · intro hns _
      have hns' : ∀ σ₀ τ₀, v ≠ .sym σ₀ τ₀ := fun σ₀ τ₀ heq =>
        hns σ₀ τ₀ (by simp [hlook, heq, Val.stripLoans])
      have hhe : holeToExprHLLC h = some e_v := by
        dsimp only [holeToExprStateHLLC] at hsome
        rw [hlook, Option.map_some, stripLoans_of_isPlainVal hp] at hsome
        cases v <;> simp [Val.isPlainVal] at hp <;> simp at hsome ⊢ <;>
          first | exact hsome | exact False.elim (hns' _ _ rfl)
      exact hprev hns' hhe

private theorem containsLoanShr_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanShr]

private theorem containsBorrowShrRes_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes]

private theorem valMatchesLLBC_to_sym {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ' : HLLCEnv}
    {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val}
    (hp : v.isPlainVal = Bool.true) (hty : v.ty = τ)
    (hρ_new : ρ'.lookup? (symVar σ) = some hv) (hev : EvalVal Ω ρ' v (some hv))
    (hm : ValMatchesLLBC L S ρ' v u_llbc hu) :
    ValMatchesLLBC L S ρ' (.sym σ τ) u_llbc hu := by
  obtain ⟨hev_u, hp_ty⟩ := valMatchesLLBC_of_isPlainVal (Ω := Ω) hp hm
  have hdet : hu = hv := Option.some.inj (EvalVal.det hev_u hev)
  subst hdet; subst hty
  exact ⟨hρ_new, hp_ty, hp_ty.sizeof_eq⟩

private theorem containsLoan_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoan]

private theorem containsLoanMut_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

private theorem valHasNoLoanShr_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, valHasNoLoanShr]

private theorem ownStateFrame_toSymbolic_nonAbs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hwf : ReorgWF Ω_l ρ) (hwf' : ReorgWF Ω_r (ρ.set (symVar σ) hv))
    (hna : h.insideAbs = Bool.false) (hlook : Ω_l.lookup h = some v) (hp : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hty : v.ty = τ) (hev_hu : EvalVal Ω_l ρ v (some hv)) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r (ρ.set (symVar σ) hv) ∗
      ⌜∃ id hv_root, h.root = .id id ∧ ρ.lookup? (identToHLLC id) = some hv_root ∧
        hllcValLookup? hv_root (holeToValHole h) = some hv⌝ := by
  let ρ' := ρ.set (symVar σ) hv
  obtain ⟨id, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_nbot : v.isBot = Bool.false := by cases v <;> simp [Val.isPlainVal] at hp <;> rfl
  have hnbot_r : v_r.isBot = Bool.false := by
    cases v_r with
    | bot _ =>
      rcases Hole.ValHole.cases_head (holeToValHole h) with h0 | ⟨δ₀, _, h0⟩
      · rw [h0] at hvl; cases hvl; exact hv_nbot
      · rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  have hstep := state_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf'.uniqueLoanShr hna hlook hupd
    (containsLoanShr_false_of_isPlainVal hp) (fun _ => rfl)
  have hrstep := state_nonAbs_rev_step hwf.uniqueLoanShr hwf'.uniqueLoanShr hna hlook hupd
    (containsLoanShr_false_of_isPlainVal hp) (fun _ => rfl)
  have hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') := fun σ' hne => by
    simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
  have hev_ρ' : EvalVal Ω_l ρ' v (some hv) := hev_hu.congr_sym
    (fun σ' hcs hf => hf (EnvState.containsSym_of_lookup hlook hcs))
    (fun σ' hnf => (hρ_old σ' (fun he => hnf (he ▸ hfresh))).symm)
  have hcompat := FindSharedLoanCompat.of_bi_steps (ρ := ρ')
    (containsLoanShr_false_of_isPlainVal hp) (fun _ => rfl)
    (valMatchesLLBC_to_sym hp hty (by simp [ρ', HLLCEnv.lookup?_set]) hev_ρ') hstep hrstep
  iintro Hfr
  ihave Hfr' : OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ' $$ [Hfr]
  · unfold OwnStateFrameAt
    icases Hfr with ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
    icases OwnStateWith.extract_pure $$ Hst with ⟨⟨%hnoTmp, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hst⟩
    iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    iapply (OwnStateWith.congr_env (HLLCEnv.noTmpVars_set hnoTmp (symVar_ne_tmpVar σ) hv)
      (fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh)))
      (fun id' _ _ _ => by simp [HLLCEnv.lookup?_set, identToHLLC_ne_symVar])
      (fun A _ => by simp [HLLCEnv.lookup?_set, (symVar_ne_backVar σ A.absId).symm]))
    iexact Hst
  have hex_pure : OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ' ⊢
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ' ∗
      ⌜∃ id hv_root, h.root = .id id ∧ ρ.lookup? (identToHLLC id) = some hv_root ∧
        hllcValLookup? hv_root (holeToValHole h) = some hv⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    unfold OwnStateFrameAt
    iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
    icases (OwnStateWith.focus_id hget) $$ Hst with ⟨Hid, _⟩
    icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv_r, %⟨_, _, hρ_r⟩, _, Hvf⟩
    icases OwnValLoanFrac.valMatchesLLBC $$ Hvf with %hm_r
    ipureintro
    obtain ⟨u_sub, hu, _, hhl, hm_u⟩ := hm_r.lookup hvl
    obtain ⟨hev_u, _⟩ := valMatchesLLBC_of_isPlainVal (Ω := Ω_l) hp hm_u
    have hhu_eq : hu = hv := Option.some.inj (EvalVal.det hev_u hev_ρ')
    subst hhu_eq
    have hρid := hρ_r hnbot_r
    simp only [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_symVar, ↓reduceIte] at hρid
    exact ⟨id, hv_r, hroot, hρid, hhl⟩
  icases hex_pure $$ Hfr' with ⟨Hfr', %hex⟩
  imod (stateRel_nonAbs_val_congr_sound (ρ := ρ') hna hlook hupd hwf'
    (valHasNoLoanShr_of_isPlainVal hp) rfl hv_nbot.symm
    (fun ℓ => (containsBorrowShrRes_false_of_isPlainVal hp ℓ).symm)
    (fun ℓ => (containsLoan_false_of_isPlainVal hp ℓ).symm)
    (fun ℓ => (containsLoanMut_false_of_isPlainVal hp ℓ).symm)
    (fun _ => rfl) hcompat
    (fun hagree' => agree_of_step_toSymbolic hfresh hp hev_hu hstep
      (hagree'.congr_env fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh))))
    (fun {L S fb fl u_llbc hu} => by
      iintro Hv
      icases (evalVal_eq_of_ownValLoanFrac_plain (Ω := Ω_l) hp) $$ Hv with %hev_u
      have hhu : hu = hv := Option.some.inj (EvalVal.det hev_u hev_ρ')
      subst hhu
      icases (OwnValLoanFrac.ownPlainValTy_of_hasPlainTy (hty ▸ hasPlainTy_of_isPlainVal hp)) $$ Hv with
        %⟨hp_ty, rfl, rfl⟩
      iapply (OwnValLoanFrac.of_sym (by simp [ρ', HLLCEnv.lookup?_set]) hp_ty))
    (fun {L S q a fb fl u_llbc hu} => by
      iintro Hs
      icases OwnShrPayload.valMatchesLLBC $$ Hs with %hm_u
      have hev_u := (valMatchesLLBC_of_isPlainVal (Ω := Ω_l) hp hm_u).1
      have hhu : hu = hv := Option.some.inj (EvalVal.det hev_u hev_ρ')
      subst hhu
      icases (ownShrPayload_plain_cells (hty ▸ hasPlainTy_of_isPlainVal hp)) $$ Hs with
        ⟨%⟨hp_ty, rfl, rfl⟩, Hc⟩
      dsimp only [OwnShrPayload]; iframe Hc
      ipureintro; exact ⟨by simp [ρ', HLLCEnv.lookup?_set], hp_ty, hp_ty.sizeof_eq, rfl, rfl⟩)) $$ Hfr'
    with ⟨_, Hfr_out⟩
  imodintro; iframe Hfr_out; ipureintro; exact hex

theorem val_ty_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hty : w.ty = u.ty) :
    v_r'.ty = v_r.ty := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.ty, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.ty, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.ty, ih₁ hvl hup]

private theorem val_update_props_same_ty {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hty : w.ty = u.ty)
    (hlm : activeLoanMutTys w = activeLoanMutTys u)
    (hbm : activeBorrowMutTys w = activeBorrowMutTys u)
    (hbr : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hls : ∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r ∧
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r ∧
    (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hvl hup
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih hvl hup
      have htz := val_ty_update hvl hup hty
      refine ⟨h1, by simp [activeBorrowMutTys, htz], h3, h4⟩
  | loanShr ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih hvl hup
      refine ⟨h1, h2, h3, fun ℓ' => by simp [Val.containsLoanShr, h4 ℓ']⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih₀ hvl hup
        exact ⟨by simp [activeLoanMutTys, h1], by simp [activeBorrowMutTys, h2],
          fun ℓ => by simp [Val.containsBorrowShrRes, h3 ℓ], fun ℓ => by simp [Val.containsLoanShr, h4 ℓ]⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih₁ hvl hup
        exact ⟨by simp [activeLoanMutTys, h1], by simp [activeBorrowMutTys, h2],
          fun ℓ => by simp [Val.containsBorrowShrRes, h3 ℓ], fun ℓ => by simp [Val.containsLoanShr, h4 ℓ]⟩

private theorem plainVal_no_refs {v : Val} (h : v.isPlainVal = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes]

theorem stateRel_toSymbolic_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {e_v k_r : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((HLLC.Expr.letIn (symVar σ) e_v k_r).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  obtain ⟨hv, hev_hu, hty_hv⟩ := evalVal_of_isPlainVal hplain fun σ₀ τ₀ hc =>
    hwf.symWT σ₀ τ₀ (stateContainsSymWithTy_of_lookup hlook hc)
  rw [hty] at hty_hv
  let ρ' := ρ.set (symVar σ) hv
  have hwf' := hwf.preserves_toSymbolic hlook hplain hfresh hupd he hsize hty huniq hty_hv
  iintro Hst Hwp
  cases hia : h.insideAbs with
  | false =>
    ihave Hout := (ownStateFrame_toSymbolic_nonAbs hwf hwf' hia hlook hplain hfresh hupd hty hev_hu) $$ Hst
    imod Hout with ⟨Hst', %hex⟩
    rcases hex with ⟨id, hv_root, hroot, hρ_id, hhl⟩
    rw [wp_substMany_letIn_bind, wp_holeOrVal_of_isPlain hlook hplain he hev_hu
        (fun _ _ => evalHolePrev?_of_hllcValLookup? hia hroot hρ_id hhl),
      HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' ⊢
    obtain ⟨hpl_lm, hpl_bm, hpl_br⟩ := plainVal_no_refs hplain
    obtain ⟨hlm, hbm, hbr, hls⟩ := val_update_props_same_ty hvl hvu hty.symm
      (by simp [activeLoanMutTys, hpl_lm]) (by simp [activeBorrowMutTys, hpl_bm])
      (fun ℓ => by simp [Val.containsBorrowShrRes, hpl_br ℓ])
      (fun ℓ => by simp [Val.containsLoanShr, containsLoanShr_false_of_isPlainVal hplain ℓ])
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu
      (containsLoanShr_false_of_isPlainVal hplain) (fun _ => rfl)
    have hrstep := state_abs_rev_step hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (containsLoanShr_false_of_isPlainVal hplain) (fun _ => rfl)
    rw [wp_substMany_letIn_bind, wp_holeOrVal_of_isPlain hlook hplain he hev_hu
        (fun _ hhe => False.elim (by rw [holeToExprHLLC_insideAbs_false hhe] at hia; cases hia)),
      HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
    have hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ') := fun σ' hne => by
      simp [ρ', HLLCEnv.lookup?_set, mt symVar_inj.mp hne]
    have hev_ρ' : EvalVal Ω_l ρ' v (some hv) := hev_hu.congr_sym
      (fun σ' hcs hf => hf (EnvState.containsSym_of_lookup hlook hcs))
      (fun σ' hnf => (hρ_old σ' (fun he => hnf (he ▸ hfresh))).symm)
    ihave Hst_ρ' : OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ' $$ [Hst]
    · unfold OwnStateFrameAt
      icases Hst with ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
      icases OwnStateWith.extract_pure $$ Hst with ⟨⟨%hnoTmp, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hst⟩
      iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      iapply (OwnStateWith.congr_env (HLLCEnv.noTmpVars_set hnoTmp (symVar_ne_tmpVar σ) hv)
        (fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh)))
        (fun id' _ _ _ => by simp [HLLCEnv.lookup?_set, identToHLLC_ne_symVar])
        (fun B _ => by simp [HLLCEnv.lookup?_set, (symVar_ne_backVar σ B.absId).symm]))
      iexact Hst
    icases (stateRel_updateAbsVals_agree_sound hfind (hwf.noNestedRef.2 _ (List.mem_of_find?_eq_some hfind)) hwf'
      (list_set_flatMap_eq _ hidx hlm) (list_set_flatMap_eq _ hidx hbm)
      (fun ℓ => list_set_any_eq _ hidx (hbr ℓ)) (fun ℓ => list_set_any_eq _ hidx (hls ℓ))
      (FindSharedLoanCompat.of_bi_steps (containsLoanShr_false_of_isPlainVal hplain) (fun _ => rfl)
        (valMatchesLLBC_to_sym hplain hty (by simp [HLLCEnv.lookup?_set]) hev_ρ') hstep hrstep)
      (fun hagree' => agree_of_step_toSymbolic hfresh hplain hev_hu hstep
        (hagree'.congr_env fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh))))
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))) $$ Hst_ρ' with ⟨_, Hst'⟩
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp

private theorem holeToExprHLLC_isSome_of_insideAbs_false {h : Hole} (hna : h.insideAbs = Bool.false) :
    ∃ e, holeToExprHLLC h = some e := by
  induction h with
  | id x => exact ⟨_, rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    obtain ⟨e, he⟩ := ih hna
    cases δ <;> simp [holeToExprHLLC, he]

private theorem holeToExprStateHLLC_isSome_move {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hno : v.hasOuterLoan = Bool.false) (hnb : v.isBot = Bool.false) :
    ∃ e, holeToExprStateHLLC Ω h = some e := by
  have hst : v.stripLoans = v := by
    cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  obtain ⟨e0, he0⟩ := holeToExprHLLC_isSome_of_insideAbs_false hna
  dsimp only [holeToExprStateHLLC]; rw [hlook, Option.map_some, hst]
  cases v <;> simp [Val.hasOuterLoan, Val.isBot] at hno hnb <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, he0⟩ | (cases ‹Val› <;> first | exact ⟨_, rfl⟩ | exact ⟨_, he0⟩)

private theorem toLLBCValHole_insideSharedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  suffices hh : ∀ h' : Hole, h'.insideBorrowedValue = Bool.false →
      (toLLBCValHole (holeToValHole h')).insideSharedValue = Bool.false from hh h hnb
  intro h' hnb'
  induction h' with
  | id _ | abs _ _ => rfl
  | step h'' δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb'
    have ih' := ih hnb'.2
    cases δ <;> simp [ValStep.isBorrowed] at hnb' <;>
      simpa [holeToValHole, toLLBCValHole, LLBC.ValHole.insideSharedValue, toLLBCValStep, LLBC.ValStep.isShared] using ih'

private theorem llbcInv_move_to_anon {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (loc ↦llbc v_loc) ={E}=∗
      ∃ u_anon, (loc ↦llbc v_loc') ∗ (u_anon ↦anon u) := by
  iintro #Hinv Hloc_pt
  iapply (LLBC.Iris.llbcInv_open hsub (P := iprop(loc ↦llbc v_loc))
    (Q := iprop(∃ u_anon, (loc ↦llbc v_loc') ∗ (u_anon ↦anon u))) ?_) $$ Hinv Hloc_pt
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hloc_pt
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    LLBC.Val.update_sizeof_eq hlook hupd (by simp [LLBC.Val.sizeof, hsz])
  have hcells_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
  unfold LLBC.Iris.locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose_s⟩
  icases LLBC.Iris.valCellsOpt_lookup_acc vh hlook hnotShr $$ Hv with ⟨Hu, Hclose_v⟩
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne : (LLBC.Iris.RtLoc.anon u_anon) ≠ loc := fun heq => by rw [← heq, hfresh] at hget; cases hget
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [LLBC.Iris.RtStateLLBC.set_ne _ _ hne, hfresh]
  imod (LLBC.Iris.pointsToLoc_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (LLBC.Iris.pointsToAnon_alloc u hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imodintro
  cases h_a : LLBC.Iris.valHoleAddr? addrof v_loc loc.toAddr? vh with
  | none =>
    dsimp only [LLBC.Iris.valCellsOpt]
    isplitr [Hloc_pt' Hanon_pt]
    · iexists ((Ω.set loc v_loc').set (.anon u_anon) u), m_addr, addrof
      iframe Hloc₂ Haddr
      isplit; · ipureintro; exact hwf.move_to_anon hget hlook hupd
      iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
      isplitl [Hu]
      · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsOpt
        iframe Hu
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']; iframe Hsz
        iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
        · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
        · dsimp only [LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]; ipureintro; trivial
    · iexists u_anon; iframe Hloc_pt' Hanon_pt
  | some a =>
    dsimp only [LLBC.Iris.valCellsOpt]
    icases LLBC.Iris.valCells_split_concretizes hloan $$ Hu with ⟨⟨%vs, %hc, Hsl⟩, Hno⟩
    have hlen_sz : vs.length = τ_llbc.sizeof := hc.length_eq.trans hsz
    isplitr [Hloc_pt' Hanon_pt]
    · iexists ((Ω.set loc v_loc').set (.anon u_anon) u), m_addr, addrof
      iframe Hloc₂ Haddr
      isplit; · ipureintro; exact hwf.move_to_anon hget hlook hupd
      iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
      isplitl [Hno]
      · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsOpt
        iframe Hno
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']; iframe Hsz
        iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
        · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
        · dsimp only [LLBC.Iris.valCellsOpt, LLBC.Iris.valCells]; iexists vs; iframe Hsl; ipureintro; exact hlen_sz
    · iexists u_anon; iframe Hloc_pt' Hanon_pt

private theorem insideBorrowedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideBorrowedValue = (δ.isBorrowed || vh.insideBorrowedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideBorrowedValue]
  | step vh δ' ih =>
    simp only [Hole.ValHole.prepend, ValHole.insideBorrowedValue, ih]
    cases δ.isBorrowed <;> cases δ'.isBorrowed <;> simp

private theorem holeToValHole_insideBorrowedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideBorrowedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    simp [holeToValHole, ValHole.insideBorrowedValue, hnb.1, ih hnb.2]

private theorem containsLoanShr_of_val_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | loanShr ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      simp [Val.containsLoanShr, ih hlook]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hlook]
      · simp [Val.containsLoanShr, ih₁ hlook]

private theorem val_move_findSharedLoan? {v_r v_r' u : Val} {vh : ValHole} {τ : Ty} {ℓ' : Loan} {w : Val}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh (.bot τ) = some v_r')
    (hnb : vh.insideBorrowedValue = Bool.false) (hc : v_r.countLoanShr ℓ' ≤ 1) :
    v_r.findSharedLoan? ℓ' = some w ↔ v_r'.findSharedLoan? ℓ' = some w ∨ u.findSharedLoan? ℓ' = some w := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | borrowMut _ z _ | loanShr _ z _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [insideBorrowedValue_prepend] at hnb
      cases δ₀ <;> simp [ValStep.isBorrowed, Val.lookup] at hnb hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideBorrowedValue_prepend] at hnb
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      exact ih (v_r' := z') hvl hup (by simpa [ValStep.isBorrowed] using hnb) hc
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideBorrowedValue_prepend] at hnb
      simp only [Val.countLoanShr] at hc
      have hnb' : vh'.insideBorrowedValue = Bool.false := by
        cases δ₀ <;> simp_all [ValStep.isBorrowed]
      have hz₀_none : z₀.countLoanShr ℓ' = 0 → z₀.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      have hz₁_none : z₁.countLoanShr ℓ' = 0 → z₁.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · have hf0 := hz₀_none h0
          have hc0 := containsLoanShr_false_of_findSharedLoan?_eq_none hf0
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc0; cases hc0
          have hc0' : z₀'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc0; cases hc0
            · simp [Val.containsLoanShr] at h'
          simp [Val.findSharedLoan?, hf0, findSharedLoan?_eq_none_of_contains_false hc0',
            findSharedLoan?_eq_none_of_contains_false hcu]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          simp [Val.findSharedLoan?, hz₁_none h1, ih₀ hvl hup hnb' (by omega)]
      · rcases hvu with ⟨z₁', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · simp [Val.findSharedLoan?, hz₀_none h0, ih₁ hvl hup hnb' (by omega)]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          have hf1 := hz₁_none h1
          have hc1 := containsLoanShr_false_of_findSharedLoan?_eq_none hf1
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc1; cases hc1
          have hc1' : z₁'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc1; cases hc1
            · simp [Val.containsLoanShr] at h'
          have hf0 : ∃ w₀, z₀.findSharedLoan? ℓ' = some w₀ := by
            cases hf0' : z₀.findSharedLoan? ℓ' with
            | none => rw [Val.findSharedLoan?_eq_none_iff] at hf0'; exact False.elim (h0 hf0')
            | some w₀ => exact ⟨w₀, rfl⟩
          rcases hf0 with ⟨w₀, hw₀⟩
          simp [Val.findSharedLoan?, hw₀, findSharedLoan?_eq_none_of_contains_false hc1',
            findSharedLoan?_eq_none_of_contains_false hcu]

private theorem state_move_findSharedLoanVal? {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val}
    {vh : ValHole} {τ : Ty} {u : Unnamed}
    (hu : Ω_l.UniqueLoanShr) (hu' : ((Ω_l.set id_r v_r').set (.unnamed u) v).UniqueLoanShr)
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh (.bot τ) = some v_r')
    (hnb : vh.insideBorrowedValue = Bool.false) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hne_u : id_r ≠ .unnamed u) :
    ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) v).findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  intro ℓ'; apply Option.ext; intro w
  simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ'), State.findSharedLoanVal?_eq_some_iff (hu ℓ')]
  have hcnt : v_r.countLoanShr ℓ' ≤ 1 := (hu ℓ').1 id_r v_r hget
  have hv_iff := val_move_findSharedLoan? hvl hvu hnb hcnt (w := w)
  constructor
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · simp only [State.set_apply] at hg₀; split at hg₀
      · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inr hfz)⟩
      · split at hg₀
        · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inl hfz)⟩
        · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · by_cases hid₀ : id₀ = id_r
      · subst hid₀; rw [hget] at hg₀; cases hg₀
        rcases hv_iff.mp hfz with h1 | h2
        · refine .inl ⟨id₀, v_r', ?_, h1⟩
          rw [State.set_ne _ _ hne_u, State.set_self]
        · exact .inl ⟨.unnamed u, v, State.set_self _ _ _, h2⟩
      · refine .inl ⟨id₀, z₀, ?_, hfz⟩
        have hnu : id₀ ≠ .unnamed u := by
          rintro rfl
          have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
            rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfresh] at hg1; cases hg1
        rw [State.set_ne _ _ hnu, State.set_ne _ _ hid₀]; exact hg₀
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩

private theorem holeToValHole_insideSharedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    have hs : δ.isShared = Bool.false := by cases δ <;> simp [ValStep.isBorrowed, ValStep.isShared] at hnb ⊢
    simp [holeToValHole, ValHole.insideSharedValue, hs, ih hnb.2]

private theorem foldEnvFrac_move {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {u : Unnamed}
    (fracsEnv : Ident → FracMap) (f_u f_ctx : FracMap)
    (hget : Ω_l id_r = some v_r) (hf_id : fracsEnv id_r = FracMap.add f_u f_ctx)
    (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none) :
    foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) v).env
        (fun id' => if id' == .unnamed u then f_u else if id' == id_r then f_ctx else fracsEnv id') =
      foldEnvFrac Ω_l.env fracsEnv := by
  let fracs₁ : Ident → FracMap := fun id' => if id' == id_r then f_ctx else fracsEnv id'
  let fracs' : Ident → FracMap := fun id' => if id' == .unnamed u then f_u else fracs₁ id'
  change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) v)
    fracs' = _
  rw [foldEnvFrac_insert fracs' hfresh]
  simp only [fracs', beq_self_eq_true, ↓reduceIte]
  have hcon1 : foldEnvFrac (Ω_l.set id_r v_r').env fracs' = foldEnvFrac (Ω_l.set id_r v_r').env fracs₁ := by
    refine foldEnvFrac_congr fun id' _ hg' => ?_
    have hne : id' ≠ .unnamed u := by rintro rfl; have h' : (Ω_l.set id_r v_r') (.unnamed u) = some _ := hg'; rw [hfresh] at h'; cases h'
    simp [fracs', hne]
  rw [hcon1]; dsimp only [State.set]
  rw [foldEnvFrac_set_of_some fracsEnv f_ctx hget, ← FracMap.add_assoc, ← hf_id,
    ← foldEnvFrac_delete fracsEnv hget]

private theorem optPointsToLoc_move_to_anon {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (loc? : Option LLBC.Iris.RtLoc) {v_loc v_loc' u : LLBC.Val}
    {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ optPointsToLoc loc? v_loc ={E}=∗
      ∃ u_anon? : Option LLBC.Unnamed,
        ⌜(loc? = none → u_anon? = none) ∧ (loc?.isSome = Bool.true → u_anon?.isSome = Bool.true)⌝ ∗
        optPointsToLoc loc? v_loc' ∗
        optPointsToLoc (u_anon?.map LLBC.Iris.RtLoc.anon) u := by
  cases loc? with
  | none =>
    iintro _ _; imodintro; iexists none
    isplitl []; · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
    isplitl []; · simp only [optPointsToLoc]; iempintro
    · simp only [Option.map_none, optPointsToLoc]; iempintro
  | some loc =>
    iintro #Hinv Hpt
    dsimp only [optPointsToLoc]
    imod (llbcInv_move_to_anon hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hpt with ⟨%u_anon, Hpt', Hanon⟩
    imodintro; iexists (some u_anon)
    isplitl []; · ipureintro; exact ⟨(fun h => by cases h), fun _ => rfl⟩
    dsimp only [Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]
    iframe Hpt' Hanon

private theorem val_containsBorrowShrRes_of_lookup_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hc : v_r.containsBorrowShrRes ℓ = Bool.true) :
    v_r'.containsBorrowShrRes ℓ = Bool.true ∨ u.containsBorrowShrRes ℓ = Bool.true := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      have hc' : z.containsBorrowShrRes ℓ = Bool.true := by simpa [Val.containsBorrowShrRes] using hc
      exact (ih hvl hup hc').imp (fun h => by simpa [Val.containsBorrowShrRes] using h) (fun h => h)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        rcases hc with hc0 | hc1
        · exact (ih₀ hvl hup hc0).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id
        · exact .inl (by simp [Val.containsBorrowShrRes, hc1])
      · rcases hvu with ⟨z₁', hup, rfl⟩
        rcases hc with hc0 | hc1
        · exact .inl (by simp [Val.containsBorrowShrRes, hc0])
        · exact (ih₁ hvl hup hc1).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id

private theorem containsBorrowShrRes_of_val_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hlook]
      · simp [Val.containsBorrowShrRes, ih₁ hlook]

theorem val_containsBorrowShrRes_of_update_imp {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (huw : u.containsBorrowShrRes ℓ = Bool.true → w.containsBorrowShrRes ℓ = Bool.true)
    (hc : v_r.containsBorrowShrRes ℓ = Bool.true) :
    v_r'.containsBorrowShrRes ℓ = Bool.true :=
  (val_containsBorrowShrRes_of_lookup_update hvl hvu hc).elim id fun hu =>
    containsBorrowShrRes_of_val_lookup (Val.lookup_of_update hvu) (huw hu)

private theorem state_move_containsBorrowShrRes {Ω_l : State} {id_r : Ident} {v_r v_r' v w_u : Val}
    {vh : ValHole} {w_id : Val} {u : Unnamed} {ℓ : Loan}
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh w_id = some v_r')
    (hne_u : id_r ≠ .unnamed u) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hw_u : v.containsBorrowShrRes ℓ = Bool.true → w_u.containsBorrowShrRes ℓ = Bool.true)
    (hc : Ω_l.containsBorrowShrRes ℓ) :
    ((Ω_l.set id_r v_r').set (.unnamed u) w_u).containsBorrowShrRes ℓ := by
  rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
  · by_cases hid : id₀ = id_r
    · subst hid; rw [hget] at hg₀; cases hg₀
      rcases val_containsBorrowShrRes_of_lookup_update hvl hvu hcz with h1 | h2
      · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], h1⟩
      · exact .inl ⟨.unnamed u, w_u, State.set_self _ _ _, hw_u h2⟩
    · have hnu : id₀ ≠ .unnamed u := by
        rintro rfl
        have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
        rw [hfresh] at hg1; cases hg1
      exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
  · exact .inr ⟨B, hB, hcB⟩

abbrev holeHasLLBCAddr : Hole → Bool := Hole.hasLLBCAddr

private theorem holeHasLLBCAddr_insideAbs_false {h : Hole} (ha : holeHasLLBCAddr h = Bool.true) :
    h.insideAbs = Bool.false :=
  Hole.insideAbs_false_of_hasLLBCAddr ha

private theorem holeHasLLBCAddr_spec {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {h : Hole} {id : Ident} {v_r u : Val}
    (ha : holeHasLLBCAddr h = Bool.true) (hroot : h.root = .id id)
    (hvl : v_r.lookup (holeToValHole h) = some u)
    (hvar : match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True)
    (hno : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r = Bool.true) :
    ∃ loc, idRtLoc? uMap bMap id = some loc ∧
      llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h)) = Bool.true := by
  have hna := holeHasLLBCAddr_insideAbs_false ha
  suffices hh : ∀ h' : Hole, holeHasLLBCAddr h' = Bool.true → h'.insideAbs = Bool.false →
      h'.root = .id id → ∀ w, v_r.lookup (holeToValHole h') = some w →
      ∃ loc, idRtLoc? uMap bMap id = some loc ∧
        llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h')) = Bool.true from
    hh h ha hna hroot u hvl
  intro h' ha' hna' hr' w hlw
  induction h' generalizing w with
  | id id' =>
    dsimp only [Hole.root] at hr'; cases hr'
    cases id with
    | var x =>
      cases hl : idRtLoc? uMap bMap (.var x) with
      | none => simp [hl] at hvar
      | some loc =>
        refine ⟨loc, rfl, ?_⟩
        dsimp only [idRtLoc?] at hl
        cases hb : bMap x with
        | none => simp [hb] at hl
        | some bi => simp [hb] at hl; subst hl; rfl
    | unnamed _ => simp [Hole.hasLLBCAddr] at ha'
  | abs _ _ => cases ha'
  | step h'' δ ih =>
    cases hm : v_r.lookup (holeToValHole h'') with
    | none => cases δ <;> simp [holeToValHole, Val.lookup, hm] at hlw
    | some p =>
      cases δ with
      | borrowMut =>
        cases hl : idRtLoc? uMap bMap id with
        | some loc => exact ⟨loc, rfl, rfl⟩
        | none =>
          have hno_p := valHasNoBorrowMutAndLoans_of_lookup (hno hl) hm
          simp only [holeToValHole, Val.lookup, hm] at hlw
          cases p <;> simp [valHasNoBorrowMutAndLoans] at hlw hno_p
      | _ =>
        obtain ⟨loc, hloc, hha⟩ := ih ha' hna' hr' p hm
        exact ⟨loc, hloc, hha⟩

private theorem OwnIdEntry.mk_some_loc {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {loc : LLBC.Iris.RtLoc}
    (hloc : idRtLoc? uMap bMap id = some loc)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv) :
    (loc ↦llbc v_llbc) -∗ OwnValLoanFrac L S ρ (fracs id) (loanFracs id) v v_llbc hv -∗
      OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v := by
  iintro Hpt Hvf
  iapply (OwnIdEntry_equiv id v).mpr
  iexists v_llbc, hv
  isplitl []
  · ipureintro
    refine ⟨?_, fun h => (by rw [hloc] at h; cases h), hρ⟩
    cases id with
    | var _ => rw [hloc]; rfl
    | unnamed _ => trivial
  isplitl [Hpt]
  · rw [hloc]
    iapply (show (loc ↦llbc v_llbc) ⊢ optPointsToLoc (GF := GF) (some loc) v_llbc by
      dsimp only [optPointsToLoc]; exact .rfl)
    iexact Hpt
  · iexact Hvf

private theorem holeToValHole_insideSharedValue_of_insideShared {h : Hole}
    (hns : h.insideSharedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hns
    simp [holeToValHole, ValHole.insideSharedValue, hns.1, ih hns.2]

private theorem toLLBCValHole_insideSharedValue_of_insideShared {h : Hole}
    (hns : h.insideSharedValue = Bool.false) :
    (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  suffices hh : ∀ vh : ValHole, vh.insideSharedValue = Bool.false →
      (toLLBCValHole vh).insideSharedValue = Bool.false from
    hh (holeToValHole h) (holeToValHole_insideSharedValue_of_insideShared hns)
  intro vh h1
  induction vh with
  | here => rfl
  | step vh δ ih =>
    simp only [ValHole.insideSharedValue, Bool.or_eq_false_iff] at h1
    have hs : (toLLBCValStep δ).isShared = Bool.false := by
      cases δ <;> simp [ValStep.isShared, toLLBCValStep, LLBC.ValStep.isShared] at h1 ⊢
    simp [toLLBCValHole, LLBC.ValHole.insideSharedValue, hs, ih h1.2]

private theorem state_containsLoan_of_findSharedLoanVal?_sub {Ω : State} {ℓ_o : Loan} {v_o : Val} {ℓ : Loan}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ_o = some v_o)
    (hc : v_o.containsLoan ℓ = Bool.true) : Ω.containsLoan ℓ := by
  have hcl : ∀ {z : Val}, z.findSharedLoan? ℓ_o = some v_o → z.containsLoan ℓ = Bool.true := by
    intro z hz; induction z with
    | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
      simp [Val.findSharedLoan?] at hz
    | left _ _ ih | right _ _ ih => simp only [Val.findSharedLoan?] at hz; exact ih hz
    | borrowMut _ _ ih => simp only [Val.findSharedLoan?] at hz; simp [Val.containsLoan, ih hz]
    | pair z₀ z₁ ih₀ ih₁ =>
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hz
      cases h0 : z₀.findSharedLoan? ℓ_o with
      | some _ => rw [h0] at hz; cases hz; simp [Val.containsLoan, ih₀ h0]
      | none => rw [h0] at hz; simp [Val.containsLoan, ih₁ hz]
    | loanShr ℓ' z ih =>
      simp only [Val.findSharedLoan?] at hz
      by_cases h' : ℓ' = ℓ_o
      · subst h'; simp at hz; subst hz; simp [Val.containsLoan, hc]
      · simp [beq_false_of_ne h'] at hz; simp [Val.containsLoan, ih hz]
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ_o)).mp hf with ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hzm, hz'⟩
  · exact .inl ⟨id', z', hg', hcl hz'⟩
  · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hzm, hcl hz'⟩⟩

private theorem state_containsLoan_of_findSharedLoanVal?_self {Ω : State} {ℓ_o : Loan} {v_o : Val}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ_o = some v_o) : Ω.containsLoan ℓ_o := by
  have hcl : ∀ {z : Val}, z.findSharedLoan? ℓ_o = some v_o → z.containsLoan ℓ_o = Bool.true := by
    intro z hz; induction z with
    | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
      simp [Val.findSharedLoan?] at hz
    | left _ _ ih | right _ _ ih => simp only [Val.findSharedLoan?] at hz; exact ih hz
    | borrowMut _ _ ih => simp only [Val.findSharedLoan?] at hz; simp [Val.containsLoan, ih hz]
    | pair z₀ z₁ ih₀ ih₁ =>
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hz
      cases h0 : z₀.findSharedLoan? ℓ_o with
      | some _ => rw [h0] at hz; cases hz; simp [Val.containsLoan, ih₀ h0]
      | none => rw [h0] at hz; simp [Val.containsLoan, ih₁ hz]
    | loanShr ℓ' z ih =>
      simp only [Val.findSharedLoan?] at hz
      by_cases h' : ℓ' = ℓ_o
      · subst h'; simp [Val.containsLoan]
      · simp [beq_false_of_ne h'] at hz; simp [Val.containsLoan, ih hz]
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ_o)).mp hf with ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hzm, hz'⟩
  · exact .inl ⟨id', z', hg', hcl hz'⟩
  · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hzm, hcl hz'⟩⟩

private theorem valHasNoBorrowMutAndLoans_lookup_false :
    ∀ {vh : ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → valHasNoBorrowMutAndLoans u = Bool.false →
      valHasNoBorrowMutAndLoans v = Bool.false
  | .here, _, _, hl, hno => by cases hl; exact hno
  | .step vh δ, v, u, hl, hno => by
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        refine valHasNoBorrowMutAndLoans_lookup_false hm ?_
        all_goals try exact hno
        all_goals try rfl
        all_goals simp [valHasNoBorrowMutAndLoans, hno]

private theorem val_countLoanShr_eq_of_update_eq {ℓ' : Loan} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      w.countLoanShr ℓ' = u.countLoanShr ℓ' →
      v'.countLoanShr ℓ' = v.countLoanShr ℓ'
  | .here, _, _, _, _, hl, hu, h => by cases hl; cases hu; exact h
  | .step vh δ, v, u, w, v', hl, hu, h => by
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hu; cases p <;> try cases hl
        all_goals exact val_countLoanShr_eq_of_update_eq hm hu (by simp [Val.countLoanShr, h])

theorem shrTokBag_clear_single_congr_loanMap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L L' : Loan → LLBC.Loan} {S : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} (ℓ : Loan)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ') :
    shrTokBag (GF := GF) L S f_pool ls_pool ⊢
      shrTokBag L' S (fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ') ls_pool := by
  let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
  have hL_congr : ∀ ℓ' ∈ ls_pool, (f_pool' ℓ').isSome = Bool.true → L ℓ' = L' ℓ' := fun ℓ' _ his => by
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [f_pool'] at his
    exact (hL ℓ' hne).symm
  cases hfp : f_pool ℓ with
  | none =>
    have hf_eq : f_pool' = f_pool := funext fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool', hfp]
      · simp [f_pool', he]
    change shrTokBag L S f_pool ls_pool ⊢ shrTokBag L' S f_pool' ls_pool
    rw [hf_eq]
    exact shrTokBag_congr_loanMap fun ℓ' hmem his => hL_congr ℓ' hmem (by rw [hf_eq]; exact his)
  | some q =>
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    iintro Hpool
    icases (shrTokBag_extract_single L S hfp hmem hls).mp $$ Hpool with ⟨_, Hpool'⟩
    iapply (shrTokBag_congr_loanMap hL_congr) $$ Hpool'

private theorem OwnIdEntry.elim_borrowMut_or_loan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val}
    (hno : valHasNoBorrowMutAndLoans v = Bool.false) :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      ∃ loc v_llbc hv,
        ⌜idRtLoc? uMap bMap id = some loc ∧
         (v.isBot = Bool.false → ρ.lookup? (identToHLLC id) = some hv)⌝ ∗
        (loc ↦llbc v_llbc) ∗ OwnValLoanFrac L S ρ (fracs id) (loanFracs id) v v_llbc hv := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨_, %hnone, %hρ⟩, Hpt, Hvf⟩
  cases hloc : idRtLoc? uMap bMap id with
  | none => exfalso; rw [hnone hloc] at hno; cases hno
  | some loc =>
    iexists loc, v_llbc, hv
    isplitl []; · ipureintro; exact ⟨rfl, hρ⟩
    isplitl [Hpt]
    · iapply (show optPointsToLoc (GF := GF) (some loc) v_llbc ⊢ (loc ↦llbc v_llbc) by
        dsimp only [optPointsToLoc]; exact .rfl)
      iexact Hpt
    · iexact Hvf

private theorem slotListSep_append {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → HLLC.Val → IProp GF)
    {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List HLLC.Val} (hlen : h₁.length = s₁.length) :
    slotListSep slotSep (s₁ ++ s₂) (h₁ ++ h₂) ⊣⊢
      slotListSep slotSep s₁ h₁ ∗ slotListSep slotSep s₂ h₂ := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with | nil => exact BI.emp_sep.symm | cons _ _ => cases hlen
  | cons p s₁ ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [List.cons_append, slotListSep]
    exact (BI.sep_congr_right (ih hlen)).trans BI.sep_assoc.symm

private theorem lookupLoanVal_append_of_not_mem {t₁ t₂ : List ((Loan × HLLC.Ty) × HLLC.Val)}
    {p : Loan × HLLC.Ty} (hnot : p.1 ∉ t₁.map (fun e => e.1.1)) :
    lookupLoanVal (t₁ ++ t₂) p = lookupLoanVal t₂ p := by
  induction t₁ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : hd.1 ≠ p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, lookupLoanVal, List.findSome?_cons, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hnot.2

private theorem lookupLoanVal_append_of_mem {t₁ t₂ : List ((Loan × HLLC.Ty) × HLLC.Val)}
    {p : Loan × HLLC.Ty} (hmem : p ∈ t₁.map Prod.fst) :
    lookupLoanVal (t₁ ++ t₂) p = lookupLoanVal t₁ p := by
  induction t₁ with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp [lookupLoanVal]
    · by_cases heq : hd.1 = p
      · simp [lookupLoanVal, heq]
      · simp only [List.cons_append, lookupLoanVal, List.findSome?_cons, beq_false_of_ne heq,
          Bool.false_eq_true, ↓reduceIte]; exact ih hmem

-- @@REGION sr-mut BEGIN
private theorem mv_containsLoanMut_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsLoanMut, ih₀ hlook]
      · simp [Val.containsLoanMut, ih₁ hlook]

private theorem OwnValLoanFrac.wp_holeToExprStateHLLC {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {h : Hole} {id : Ident} {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_root hu : HLLC.Val}
    {e : HLLC.Expr} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToExprStateHLLC Ω h = some e)
    (hρ : ρ.lookup? (identToHLLC id) = some hv_root)
    (hlk : hllcValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hu ⊢
      ⌜∀ Φ : HLLC.Iris.Post GF, HLLC.Iris.wp E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hu))⌝ := by
  iintro H
  iapply (OwnValFrac.wp_holeToExprStateHLLC (E := E) (prog := prog) hna hr hlook htr hρ hlk)
  unfold OwnValFrac; iexists fl; iexact H

theorem stateRel_moveValue_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ : State} {ρ : HLLCEnv} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    {e_v k_r : HLLC.Expr} {Φ : HLLC.Iris.Post GF} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false) (hty : EqUpToRegions (stateValTy Ω_l v) τ) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((HLLC.Expr.letIn (anonVar u) e_v k_r).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω₁.set (.unnamed u) v) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω₁.set (.unnamed u) v) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  obtain ⟨id_r, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hne_u : id_r ≠ .unnamed u := by rintro rfl; rw [State.set_self] at hfresh; cases hfresh
  have hv_nbot : v.isBot = Bool.false := hnotBot
  have hnbot_r : v_r.isBot = Bool.false := by
    cases v_r with
    | bot _ =>
      rcases Hole.ValHole.cases_head (holeToValHole h) with h0 | ⟨δ₀, _, h0⟩
      · rw [h0] at hvl; cases hvl; exact hv_nbot
      · rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  obtain ⟨e_s, he_s⟩ := holeToExprStateHLLC_isSome_move hnotInAbs hlook hnoOuterLoan hnotBot
  cases he with
  | noneHole hnone _ => rw [he_s] at hnone; cases hnone
  | someHole hsome =>
    have hvh_ns := holeToValHole_insideSharedValue_false hnotInBor
    unfold OwnStateFrameAt
    iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
    unfold OwnStateWith
    icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
      %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    icases OwnIdEntry.lookup_acc hvl hvh_ns $$ Hid with
      ⟨%v_llbc, %hv_r, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
        ⟨%hloc_eq, _, %hρ_r, %hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, %hno_r⟩, Hpt, Hvf_u, Hclose_id⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.wp_holeToExprStateHLLC (E := E) (prog := prog_hllc)
      hnotInAbs hroot hlook hsome (hρ_r hnbot_r) hvl_hv)).trans BI.persistent_and_sep_mp) $$ Hvf_u with
      ⟨Hvf_u, %Hwp_ev⟩
    rw [wp_substMany_letIn_bind, Hwp_ev, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
    icases ((BI.and_intro .rfl (OwnValLoanFrac.hasOuterLoan_false hnoOuterLoan)).trans
      BI.persistent_and_sep_mp) $$ Hvf_u with ⟨Hvf_u, %hno_llbc⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.sizeof_eq).trans BI.persistent_and_sep_mp) $$ Hvf_u with
      ⟨Hvf_u, %hsz_llbc⟩
    have hsz_bot : u_llbc.sizeof = (toLLBCTy τ).sizeof := hsz_llbc.trans (hsize.trans (sizeof_toLLBCTy τ).symm)
    let ρ' := ρ.set (anonVar u) hu
    have hρ_sym : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ => by
      simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm]
    have hwf' := hwf.preserves_moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh
      (.someHole hsome) hsize hnotBot hty hρ_sym
    have hfind_st := state_move_findSharedLoanVal? hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hget hvl hvu (holeToValHole_insideBorrowedValue_false hnotInBor) hfresh hne_u
    ihave Hvf_bot : OwnValLoanFrac (GF := GF) L S ρ FracMap.empty FracMap.empty (.bot τ) (.bot (toLLBCTy τ)) hu
      $$ []
    · iapply (OwnValLoanFrac.of_bot τ hu)
    ihave Hupd_llbc := Hclose_id $$ %(.bot τ) %(.bot (toLLBCTy τ)) %hu %FracMap.empty %FracMap.empty %v_r' []
      Hvf_bot
    · ipureintro; exact ⟨hvu, fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn) rfl hvu⟩
    icases Hupd_llbc with ⟨%v_llbc', %hv_r', ⟨%hvu_llbc, %hvu_hv⟩, Hclose_id'⟩
    have hhv_r_eq : hv_r' = hv_r := by
      rw [hllcValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hvu_hv; cases hvu_hv; rfl
    subst hv_r'
    imod (optPointsToLoc_move_to_anon hsub loc? hvl_llbc hno_llbc hvu_llbc hsz_bot
      (toLLBCValHole_insideSharedValue_false hnotInBor)) $$ Hinv Hpt with
      ⟨%u_anon?, ⟨%hnone_eq, %hsome_eq⟩, Hpt', Hanon⟩
    ihave Hid' : OwnIdEntry (GF := GF) L S ρ uMap bMap
        (fun id' => if id' == id_r then FracMap.add FracMap.empty fb_ctx else fracsEnv id')
        (fun id' => if id' == id_r then FracMap.add FracMap.empty fl_ctx else loanFracsEnv id') id_r v_r' $$
        [Hclose_id' Hpt']
    · iapply Hclose_id' $$ Hpt'
      ipureintro; exact fun _ => hρ_r hnbot_r
    let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then u_anon? else uMap u'
    let fracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then fb_u else if id' == id_r then fb_ctx else fracsEnv id'
    let loanFracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then fl_u else if id' == id_r then fl_ctx else loanFracsEnv id'
    have hid_ρ : ∀ id' w, Ω_l id' = some w → id' ≠ .unnamed u →
        w.isBot = Bool.false → ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') := by
      intro id' w _ hnu _
      have hnv : identToHLLC id' ≠ anonVar u := by
        cases id' with
        | var x => exact progVar_ne_anonVar x u
        | unnamed u' => intro hc; exact hnu (congrArg Ident.unnamed (anonVar_inj.mp hc))
      simp [ρ', HLLCEnv.lookup?_set, hnv]
    ihave Hw : OwnIdEntry (GF := GF) L S ρ' uMap' bMap fracs' loanFracs' (.unnamed u) v $$ [Hvf_u Hanon]
    · dsimp only [OwnIdEntry, OwnAnonEntry, uMap', fracs', loanFracs']; simp only [beq_self_eq_true, ↓reduceIte]
      cases hu_a : u_anon? with
      | none =>
        have hloc_none : loc? = none := by
          cases hl : loc? with
          | none => rfl
          | some _ => have hs := hsome_eq (by rw [hl]; rfl); rw [hu_a] at hs; cases hs
        iexists u_llbc, hu
        isplitl []
        · ipureintro
          exact ⟨valHasNoBorrowMutAndLoans_of_lookup (hno_r hloc_none) hvl,
            fun _ => by simp [ρ', HLLCEnv.lookup?_set]⟩
        · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm) $$ Hvf_u
      | some u_anon =>
        iexists u_llbc, hu
        isplitl []
        · ipureintro; exact fun _ => by simp [ρ', HLLCEnv.lookup?_set]
        · isplitl [Hanon]
          · iapply (show optPointsToLoc (GF := GF) (Option.map LLBC.Iris.RtLoc.anon (some u_anon)) u_llbc ⊢
              (u_anon ↦anon u_llbc) by
                dsimp only [Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]; exact .rfl) $$ Hanon
          · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm) $$ Hvf_u
    ihave Hid'' : OwnIdEntry (GF := GF) L S ρ' uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hid']
    · iapply (OwnIdEntry.congr_env (fun _ => hid_ρ id_r v_r hget hne_u hnbot_r) fun σ _ => (hρ_sym σ).symm)
      iapply (OwnIdEntry.congr_uMap (uMap := uMap) (uMap' := uMap') fun u' heq => by
        have hnu' : u' ≠ u := fun h' => hne_u (heq ▸ congrArg Ident.unnamed h')
        simp [uMap', hnu'])
      iapply (OwnIdEntry.congr_frac (by simp [fracs', hne_u, FracMap.empty_add])
        (by simp [loanFracs', hne_u, FracMap.empty_add])) $$ Hid'
    have hfold_eq := foldEnvFrac_move (v := v) fracsEnv fb_u fb_ctx hget hfb_id hfresh
    have hfold_loan_eq := foldEnvFrac_move (v := v) loanFracsEnv fl_u fl_ctx hget hfl_id hfresh
    have hnoTmp' : ρ'.NoTmpVars := HLLCEnv.noTmpVars_set hnoTmp (anonVar_ne_tmpVar u) hu
    have hcs_env : ∀ ℓ', (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) v) id' = some w' ∧
        w'.containsLoanShr ℓ' = Bool.true) → ∃ id' w', Ω_l id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
      rintro ℓ' ⟨id', w', hg', hc'⟩
      simp only [State.set_apply] at hg'; split at hg'
      · cases hg'; exact ⟨id_r, v_r, hget, containsLoanShr_of_val_lookup hvl hc'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanShr_of_val_update hvu hc' with hc_old | hc_bot
          · exact ⟨id_r, v_r, hget, hc_old⟩
          · simp [Val.containsLoanShr] at hc_bot
        · exact ⟨id', w', hg', hc'⟩
    have hclm_imp : ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) v).containsLoanMut ℓ' →
        Ω_l.containsLoanMut ℓ' := by
      rintro ℓ' (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
      · simp only [State.set_apply] at hg'; split at hg'
        · cases hg'; exact .inl ⟨id_r, v_r, hget, mv_containsLoanMut_of_lookup hvl hc'⟩
        · split at hg'
          · cases hg'
            rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_bot
            · exact .inl ⟨id_r, v_r, hget, hc_old⟩
            · simp [Val.containsLoanMut] at hc_bot
          · exact .inl ⟨id', w', hg', hc'⟩
      · exact .inr ⟨B, hB, hcB⟩
    have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' → ((Ω_l.set id_r v_r').set (.unnamed u) v).containsLoan ℓ' := by
      rintro ℓ' (⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩)
      · by_cases hid : id₀ = id_r
        · subst hid; rw [hget] at hg₀; cases hg₀
          cases hcv : v.containsLoan ℓ'
          · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
              containsLoan_of_val_lookup_update_false hvl hvu hcv hcz⟩
          · exact .inl ⟨.unnamed u, v, State.set_self _ _ _, hcv⟩
        · have hnu : id₀ ≠ .unnamed u := by
            rintro rfl
            have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
              rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
            rw [hfresh] at hg1; cases hg1
          exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
      · exact .inr ⟨B, hB, hcB⟩
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · iexists L, S, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool, ls_pool
      isplitl []
      · ipureintro
        have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) v).abs = Ω_l.abs := rfl
        refine ⟨hnoTmp', hnd, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ' hc'; exact hpool_res ℓ' (hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr)
        · intro ℓ' hex; rw [h_abs_eq, hfold_eq, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex)
        · intro ℓ' B hB hc'; rw [h_abs_eq, hfold_eq]; exact hshr_a ℓ' B hB hc'
        · intro ℓ' q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq; rw [h_abs_eq, hfold_eq]
          exact ⟨state_move_containsBorrowShrRes hget hvl hvu hne_u hfresh id hbor,
            fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
        · intro ℓ' hs; rw [h_abs_eq, hfold_eq] at hs; exact hS ℓ' hs
        · intro ℓ' v_s hfs; rw [hfind_st ℓ'] at hfs
          obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
          exact ⟨u_pl, hv_s, hs, hns, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
        · intro ℓ' u_pl hv_s hq hs
          obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
          exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find hρ_sym hfind_st hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
            fun hc => hnmut (hclm_imp ℓ' hc), hLeq⟩
        · exact hS_ext
      isplitl []; · iexact Hinv
      isplitl [Hw Hid'' Hrest]
      · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) v).env =
            Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) v from rfl]
        iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hfresh).2
        isplitl [Hw]; · iexact Hw
        dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
        isplitl [Hid'']; · iexact Hid''
        iapply (BI.BigSepM.bigSepM_mono (m := Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)
          fun {id' w'} hdel => ?_) $$ Hrest
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne_id
          have hne_id' : id' ≠ id_r := Ne.symm hne_id
          have hnu' : id' ≠ .unnamed u := by
            rintro rfl
            have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by rw [State.set_ne _ _ hne_id']; exact hdel
            rw [hfresh] at hg1; cases hg1
          have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry L S ρ uMap' bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_uMap fun u' heq => by
              subst heq; have hu_ne : u' ≠ u := fun h => hnu' (congrArg Ident.unnamed h)
              simp [uMap', hu_ne]
          have h2 : OwnIdEntry (GF := GF) L S ρ uMap' bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry L S ρ' uMap' bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_env (hid_ρ id' w' hdel hnu') fun σ _ => (hρ_sym σ).symm
          exact (h1.trans h2).trans (OwnIdEntry.congr_frac (by simp [fracs', hnu', hne_id'])
            (by simp [loanFracs', hnu', hne_id']))
      isplitl [Habs]
      · dsimp only [State.set]
        iapply (OwnAbsList.congr_env fun B _ => by
          simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_backVar u B.absId).symm]) $$ Habs
      · iexact Hpool
    · iexact Hwp

private theorem insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideSharedValue]
  | step vh δ' ih =>
    simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih]
    cases δ.isShared <;> cases δ'.isShared <;> simp

private theorem val_move_noShr_findSharedLoan? {v_r v_r' u w_zero : Val} {vh : ValHole}
    {ℓ' : Loan} {w : Val}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w_zero = some v_r')
    (hns : vh.insideSharedValue = Bool.false) (hc : v_r.countLoanShr ℓ' ≤ 1)
    (hwz : ∀ ℓ₀, w_zero.containsLoanShr ℓ₀ = Bool.false) :
    v_r.findSharedLoan? ℓ' = some w ↔ v_r'.findSharedLoan? ℓ' = some w ∨ u.findSharedLoan? ℓ' = some w := by
  have hwz_none : w_zero.findSharedLoan? ℓ' = none := findSharedLoan?_eq_none_of_contains_false (hwz ℓ')
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | loanShr _ z _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp [ValStep.isShared, Val.lookup] at hns hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      exact ih (v_r' := z') hvl hup (by simpa [ValStep.isShared] using hns) hc
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideSharedValue_prepend] at hns
      simp only [Val.countLoanShr] at hc
      have hns' : vh'.insideSharedValue = Bool.false := by cases δ₀ <;> simp_all [ValStep.isShared]
      have hz₀_none : z₀.countLoanShr ℓ' = 0 → z₀.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      have hz₁_none : z₁.countLoanShr ℓ' = 0 → z₁.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · have hf0 := hz₀_none h0; have hc0 := containsLoanShr_false_of_findSharedLoan?_eq_none hf0
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc0; cases hc0
          have hc0' : z₀'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc0; cases hc0
            · rw [hwz ℓ'] at h'; cases h'
          simp [Val.findSharedLoan?, hf0, findSharedLoan?_eq_none_of_contains_false hc0',
            findSharedLoan?_eq_none_of_contains_false hcu]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          simp [Val.findSharedLoan?, hz₁_none h1, ih₀ hvl hup hns' (by omega)]
      · rcases hvu with ⟨z₁', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · simp [Val.findSharedLoan?, hz₀_none h0, ih₁ hvl hup hns' (by omega)]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          have hf1 := hz₁_none h1; have hc1 := containsLoanShr_false_of_findSharedLoan?_eq_none hf1
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc1; cases hc1
          have hc1' : z₁'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc1; cases hc1
            · rw [hwz ℓ'] at h'; cases h'
          have hf0 : ∃ w₀, z₀.findSharedLoan? ℓ' = some w₀ := by
            cases hf0' : z₀.findSharedLoan? ℓ' with
            | none => rw [Val.findSharedLoan?_eq_none_iff] at hf0'; exact False.elim (h0 hf0')
            | some w₀ => exact ⟨w₀, rfl⟩
          rcases hf0 with ⟨w₀, hw₀⟩
          simp [Val.findSharedLoan?, hw₀, findSharedLoan?_eq_none_of_contains_false hc1',
            findSharedLoan?_eq_none_of_contains_false hcu]

private theorem state_freshMutLoan_findSharedLoanVal? {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val}
    {vh : ValHole} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hu : Ω_l.UniqueLoanShr) (hu' : ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).UniqueLoanShr)
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh (.loanMut ℓ τ) = some v_r')
    (hns : vh.insideSharedValue = Bool.false) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hne_u : id_r ≠ .unnamed u) :
    ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  intro ℓ'; apply Option.ext; intro w
  simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ'), State.findSharedLoanVal?_eq_some_iff (hu ℓ')]
  have hv_iff := val_move_noShr_findSharedLoan? hvl hvu hns ((hu ℓ').1 id_r v_r hget) (fun _ => rfl) (w := w)
  constructor
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · simp only [State.set_apply] at hg₀; split at hg₀
      · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inr hfz)⟩
      · split at hg₀
        · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inl hfz)⟩
        · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · by_cases hid₀ : id₀ = id_r
      · subst hid₀; rw [hget] at hg₀; cases hg₀
        rcases hv_iff.mp hfz with h1 | h2
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], h1⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self _ _ _, h2⟩
      · refine .inl ⟨id₀, z₀, ?_, hfz⟩
        have hnu : id₀ ≠ .unnamed u := by
          rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfresh] at hg1; cases hg1
        rw [State.set_ne _ _ hnu, State.set_ne _ _ hid₀]; exact hg₀
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩

private theorem val_findSharedLoan?_of_lookup_notShr {v_r : Val} {vh : ValHole} {ℓ₀ : Loan} {z : Val}
    (hvl : v_r.lookup vh = some (.loanShr ℓ₀ z)) (hns : vh.insideSharedValue = Bool.false)
    (hc : v_r.countLoanShr ℓ₀ ≤ 1) :
    v_r.findSharedLoan? ℓ₀ = some z := by
  induction v_r generalizing vh with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z₀ _ ih | right z₀ _ ih | borrowMut _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      exact ih hvl (by simpa [ValStep.isShared] using hns) hc
  | loanShr ℓ₁ z₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp [ValStep.isShared, Val.lookup] at hns hvl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      simp only [Val.countLoanShr] at hc
      have hns' : vh'.insideSharedValue = Bool.false := by cases δ₀ <;> simp_all [ValStep.isShared]
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.findSharedLoan?, ih₀ hvl hns' (by omega)]
      · have hc1 : 1 ≤ z₁.countLoanShr ℓ₀ :=
          Val.containsLoanShr_iff_countLoanShr_pos.mp (containsLoanShr_of_val_lookup hvl (by simp [Val.containsLoanShr]))
        have hz₀ : z₀.countLoanShr ℓ₀ = 0 := by omega
        simp [Val.findSharedLoan?, Val.findSharedLoan?_eq_none_iff.mpr hz₀, ih₁ hvl hns' (by omega)]

private theorem evalVal_stripLoans_bot_or_loanMut_false {Ω : State} {ρ : HLLCEnv} {v : Val}
    {τ : Ty} {hv : HLLC.Val} (hst : v.stripLoans = .bot τ ∨ ∃ ℓ, v.stripLoans = .loanMut ℓ τ)
    (hev : EvalVal Ω ρ v (some hv)) : False := by
  induction v generalizing τ with
  | loanShr ℓ v ih => cases hev with | loanShr _ h => exact ih hst h
  | bot _ | loanMut _ _ => cases hev
  | _ => rcases hst with h | ⟨_, h⟩ <;> cases h

private theorem holeToExprStateHLLC_none_strip {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hnone : holeToExprStateHLLC Ω h = none) :
    ∃ τ₀, v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀ := by
  obtain ⟨e₀, he₀⟩ := holeToExprHLLC_isSome_of_insideAbs_false hna
  dsimp only [holeToExprStateHLLC] at hnone
  rw [hlook, Option.map_some] at hnone
  cases hs : v.stripLoans with
  | bot τ₀ => exact ⟨τ₀, .inl rfl⟩
  | loanMut ℓ₀ τ₀ => exact ⟨τ₀, .inr ⟨ℓ₀, rfl⟩⟩
  | sym _ _ => simp [hs] at hnone
  | borrowMut _ w =>
    cases w <;> simp [hs, he₀] at hnone
  | _ => simp [hs, he₀] at hnone

private theorem not_loanShr_of_strip_bot_or_loanMut_agree {Ω_l : State} {ρ : HLLCEnv}
    {S : ShrCtx} {qTargets f_total : FracMap} {id_r : Ident} {v_r v : Val} {vh : ValHole} {τ₀ : Ty}
    (hu : Ω_l.UniqueLoanShr) (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hns : vh.insideSharedValue = Bool.false)
    (hshr : ∀ ℓ, (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) → (f_total ℓ).isSome = Bool.true)
    (hqt : ∀ ℓ q, qTargets ℓ = some q → ¬ Ω_l.containsLoanShr ℓ)
    (hS : ∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S)
    (hst : v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀) :
    v = .bot τ₀ ∨ ∃ ℓ₀, v = .loanMut ℓ₀ τ₀ := by
  cases v with
  | bot τ' => rcases hst with h | ⟨_, h⟩ <;> cases h; exact .inl rfl
  | loanMut ℓ₀ τ' => rcases hst with h | ⟨_, h⟩ <;> cases h; exact .inr ⟨ℓ₀, rfl⟩
  | loanShr ℓ₁ z =>
    exfalso
    have hcs_r : v_r.containsLoanShr ℓ₁ = Bool.true := containsLoanShr_of_val_lookup hvl (by simp [Val.containsLoanShr])
    have hs1 := hS ℓ₁ (hshr ℓ₁ ⟨id_r, v_r, hget, hcs_r⟩)
    cases hs_val : S ℓ₁ with
    | none => rw [hs_val] at hs1; cases hs1
    | some p =>
      have hq_none : qTargets ℓ₁ = none := by
        cases hq : qTargets ℓ₁ with
        | none => rfl
        | some q => exact False.elim (hqt ℓ₁ q hq (.inl ⟨id_r, v_r, hget, hcs_r⟩))
      obtain ⟨w, hfw, hew⟩ := hagree ℓ₁ p.1 p.2 hq_none hs_val
      have hf_vr := val_findSharedLoan?_of_lookup_notShr hvl hns ((hu ℓ₁).1 id_r v_r hget)
      have hf_st : Ω_l.findSharedLoanVal? ℓ₁ = some z :=
        (State.findSharedLoanVal?_eq_some_iff (hu ℓ₁)).mpr (.inl ⟨id_r, v_r, hget, hf_vr⟩)
      rw [hf_st] at hfw; cases hfw
      exact evalVal_stripLoans_bot_or_loanMut_false hst (.loanShr ℓ₁ hew)
  | _ => rcases hst with h | ⟨_, h⟩ <;> cases h

private theorem OwnValLoanFrac.fml_of_bot_or_loanMut_hv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {v : Val} {u_llbc : LLBC.Val} {hu : HLLC.Val}
    (hbl : (∃ τ₀, v = .bot τ₀) ∨ (∃ ℓ₀ τ₀, v = .loanMut ℓ₀ τ₀)) (hw : HLLC.Val) :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v u_llbc hu ⊢ OwnValLoanFrac L S ρ fb fl v u_llbc hw := by
  rcases hbl with ⟨τ₀, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩ <;> dsimp only [OwnValLoanFrac] <;> exact .rfl

private theorem fml_ownValLoanFrac_to_ownValFrac {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hv ⊢ OwnValFrac L S ρ fb v v_llbc hv := by
  unfold OwnValFrac; iintro H; iexists fl; iexact H

private theorem fml_isSome_add_left {a b : Option ShrFrac} (h : a.isSome = Bool.true) :
    (optQpAdd a b).isSome = Bool.true := by
  cases a <;> cases b <;> simp_all [optQpAdd]

private def freshMutLoanCont (h : Hole) (v : Val) (τ : Ty) (k_r : HLLC.Expr) : HLLC.Expr :=
  match h with
  | .id id_root => if v.isBot then .letIn (identToHLLC id_root) (.val (defaultHLLCVal τ)) k_r else k_r
  | _ => k_r

private def freshMutLoanIsBotId (h : Hole) (v : Val) : Bool :=
  match h with
  | .id _ => v.isBot
  | _ => Bool.false

private theorem freshMutLoan_wp_prep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {qTargets f_total : FracMap}
    {Ω_l : State} {ρ : HLLCEnv} {h : Hole} {id_r : Ident} {v_r v : Val} {τ : Ty} {u : Unnamed}
    {e_v k_r : HLLC.Expr} {f_u : FracMap} {u_llbc : LLBC.Val} {hv_r hu : HLLC.Val}
    (hu_shr : Ω_l.UniqueLoanShr) (hnotInAbs : h.insideAbs = Bool.false)
    (hnotInShr : h.insideSharedValue = Bool.false) (hroot : h.root = .id id_r)
    (hne_u : id_r ≠ .unnamed u)
    (hlook : Ω_l.lookup h = some v) (hget : Ω_l id_r = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some v)
    (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hshr : ∀ ℓ, (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) → (f_total ℓ).isSome = Bool.true)
    (hqt : ∀ ℓ q, qTargets ℓ = some q → ¬ Ω_l.containsLoanShr ℓ)
    (hS : ∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S)
    (hρ_r : v_r.isBot = Bool.false → ρ.lookup? (identToHLLC id_r) = some hv_r)
    (hvl_hv : hllcValLookup? hv_r (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) L S ρ f_u v u_llbc hu ⊢
      ⌜∃ (hv_u hw_id hv_r' : HLLC.Val) (ρ' : HLLCEnv),
        (∀ Φ : HLLC.Iris.Post GF,
          HLLC.Iris.wp E prog ((HLLC.Expr.letIn (anonVar u) e_v (freshMutLoanCont h v τ k_r)).substMany ρ) Φ ⊢
          HLLC.Iris.wp E prog (k_r.substMany ρ') Φ) ∧
        (∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
        (∀ A : AbsId, ρ'.lookup? (backVar A) = ρ.lookup? (backVar A)) ∧
        (ρ.NoTmpVars → ρ'.NoTmpVars) ∧
        (∀ id', id' ≠ .unnamed u → id' ≠ id_r →
          ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id')) ∧
        ρ'.lookup? (anonVar u) = some hv_u ∧
        (v_r.isBot = Bool.false → ρ'.lookup? (identToHLLC id_r) = some hv_r') ∧
        (hllcValUpdate? hv_r (holeToValHole h) hw_id = some hv_r') ∧
        (freshMutLoanIsBotId h v = Bool.true →
          holeToValHole h = .here ∧ ρ'.lookup? (identToHLLC id_r) = some hv_r') ∧
        (freshMutLoanIsBotId h v = Bool.false →
          hv_r' = hv_r ∧ v_r.isBot = Bool.false) ∧
        (hv_u = hu ∨ ((∃ τ₀, v = .bot τ₀) ∨ (∃ ℓ₀ τ₀, v = .loanMut ℓ₀ τ₀)))⌝ := by
  have hnbot_of_step : ∀ {h' : Hole} {δ' : ValStep}, h = .step h' δ' → v_r.isBot = Bool.false := by
    intro h' δ' heq; subst heq
    rcases Hole.ValHole.cases_head (holeToValHole (.step h' δ')) with h0 | ⟨δ₀, _, h0⟩
    · cases v_r <;> first | rfl | (rw [h0] at hvl; cases hvl; cases h' <;> cases h0)
    · cases v_r <;> first | rfl | (rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl)
  have hne_var_u : ∀ id', id' ≠ .unnamed u → identToHLLC id' ≠ anonVar u := fun id' hnu => by
    cases id' <;> intro hc
    · exact absurd hc (progVar_ne_anonVar _ _)
    · exact hnu (congrArg Ident.unnamed (anonVar_inj.mp hc))
  cases he with
  | someHole hsome =>
    have hnb_v : freshMutLoanIsBotId h v = Bool.false := by
      cases h with
      | id id₀ =>
        cases hb : v.isBot with
        | false => simp [freshMutLoanIsBotId, hb]
        | true =>
          cases v <;> simp [Val.isBot] at hb
          dsimp only [holeToExprStateHLLC] at hsome
          rw [hlook, Option.map_some] at hsome; simp [Val.stripLoans] at hsome
      | abs _ _ | step _ _ => rfl
    have hnb_r : v_r.isBot = Bool.false := by
      cases h with
      | id id₀ =>
        dsimp only [Hole.root] at hroot; cases hroot
        change Ω_l id_r = some v at hlook; rw [hget] at hlook; cases hlook
        simpa [freshMutLoanIsBotId] using hnb_v
      | abs _ _ => simp [Hole.insideAbs] at hnotInAbs
      | step h' δ' => exact hnbot_of_step rfl
    iintro Hvf_u
    icases (OwnValFrac.wp_holeToExprStateHLLC hnotInAbs hroot hlook hsome (hρ_r hnb_r) hvl_hv) $$ Hvf_u with %Hwp_ev
    ipureintro
    let ρ' := ρ.set (anonVar u) hu
    refine ⟨hu, hu, hv_r, ρ', ?_,
      (fun σ => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm]),
      (fun A => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_backVar u A).symm]),
      (fun hn => HLLCEnv.noTmpVars_set hn (anonVar_ne_tmpVar u) hu),
      (fun id' hnu _ => by simp [ρ', HLLCEnv.lookup?_set, hne_var_u id' hnu]),
      by simp [ρ', HLLCEnv.lookup?_set],
      (fun _ => by simp [ρ', HLLCEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r hnb_r]),
      hllcValUpdate?_self hv_r (holeToValHole h) hvl_hv,
      (fun hm => by rw [hnb_v] at hm; cases hm),
      (fun _ => ⟨rfl, hnb_r⟩), .inl rfl⟩
    intro Φ
    have hk_eq : freshMutLoanCont h v τ k_r = k_r := by
      cases h <;> simp only [freshMutLoanCont, freshMutLoanIsBotId] at hnb_v ⊢ <;> simp [hnb_v]
    rw [hk_eq, wp_substMany_letIn_bind, Hwp_ev, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
  | noneHole hnone htr_v =>
    obtain ⟨τ₀, hst⟩ := holeToExprStateHLLC_none_strip hnotInAbs hlook hnone
    have hbl := not_loanShr_of_strip_bot_or_loanMut_agree hu_shr hget hvl
      (holeToValHole_insideSharedValue_of_insideShared hnotInShr) hshr hqt hS hagree hst
    have he_v_eq : e_v = .val (defaultHLLCVal τ₀) := translateValHLLC_of_strip_bot_or_loanMut hst htr_v
    iintro _
    ipureintro
    rcases h with id₀ | ⟨_, _⟩ | ⟨h', δ'⟩
    · dsimp only [Hole.root] at hroot; cases hroot
      have hvr_eq : v_r = v := by
        simp only [holeToValHole, Val.lookup, Option.some.injEq] at hvl; exact hvl
      subst hvr_eq
      rcases hbl with rfl | ⟨ℓ₀, rfl⟩
      · let hv_u := defaultHLLCVal τ₀
        let hv_r' := defaultHLLCVal τ
        let ρ' := (ρ.set (anonVar u) hv_u).set (identToHLLC id_r) hv_r'
        have hnu_id : identToHLLC id_r ≠ anonVar u := hne_var_u id_r hne_u
        refine ⟨hv_u, hv_r', hv_r', ρ', ?_,
          (fun σ => by simp [ρ', HLLCEnv.lookup?_set, (identToHLLC_ne_symVar id_r σ).symm, (anonVar_ne_symVar u σ).symm]),
          (fun A => by simp [ρ', HLLCEnv.lookup?_set, (identToHLLC_ne_backVar id_r A).symm, (anonVar_ne_backVar u A).symm]),
          (fun hn => HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hn (anonVar_ne_tmpVar u) hv_u)
            (fun j => (identToHLLC_ne_tmpVar id_r j)) hv_r'),
          (fun id' hnu hnr => by simp [ρ', HLLCEnv.lookup?_set, mt identToHLLC_inj.mp hnr, hne_var_u id' hnu]),
          by simp [ρ', HLLCEnv.lookup?_set, hnu_id.symm],
          (fun hb => by simp [Val.isBot] at hb),
          rfl, (fun _ => ⟨rfl, by simp [ρ', HLLCEnv.lookup?_set]⟩),
          (fun hm => by simp [freshMutLoanIsBotId, Val.isBot] at hm), .inr (.inl ⟨τ₀, rfl⟩)⟩
        intro Φ
        simp only [freshMutLoanCont, Val.isBot, ↓reduceIte, he_v_eq, wp_substMany_letIn_val]; exact .rfl
      · let hv_u := defaultHLLCVal τ₀
        let ρ' := ρ.set (anonVar u) hv_u
        refine ⟨hv_u, hu, hv_r, ρ', ?_,
          (fun σ => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm]),
          (fun A => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_backVar u A).symm]),
          (fun hn => HLLCEnv.noTmpVars_set hn (anonVar_ne_tmpVar u) hv_u),
          (fun id' hnu _ => by simp [ρ', HLLCEnv.lookup?_set, hne_var_u id' hnu]),
          by simp [ρ', HLLCEnv.lookup?_set],
          (fun _ => by simp [ρ', HLLCEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r rfl]),
          hllcValUpdate?_self hv_r (holeToValHole (.id id_r)) hvl_hv,
          (fun hm => by simp [freshMutLoanIsBotId, Val.isBot] at hm),
          (fun _ => ⟨rfl, rfl⟩), .inr (.inr ⟨ℓ₀, τ₀, rfl⟩)⟩
        intro Φ
        simp only [freshMutLoanCont, Val.isBot, Bool.false_eq_true, ↓reduceIte, he_v_eq, wp_substMany_letIn_val]; exact .rfl
    · simp [Hole.insideAbs] at hnotInAbs
    · have hnb_r : v_r.isBot = Bool.false := hnbot_of_step rfl
      let hv_u := defaultHLLCVal τ₀
      let ρ' := ρ.set (anonVar u) hv_u
      refine ⟨hv_u, hu, hv_r, ρ', ?_,
        (fun σ => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm]),
        (fun A => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_backVar u A).symm]),
        (fun hn => HLLCEnv.noTmpVars_set hn (anonVar_ne_tmpVar u) hv_u),
        (fun id' hnu _ => by simp [ρ', HLLCEnv.lookup?_set, hne_var_u id' hnu]),
        by simp [ρ', HLLCEnv.lookup?_set],
        (fun _ => by simp [ρ', HLLCEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r hnb_r]),
        hllcValUpdate?_self hv_r (holeToValHole (.step h' δ')) hvl_hv,
        (fun hm => by simp [freshMutLoanIsBotId] at hm),
        (fun _ => ⟨rfl, hnb_r⟩),
        .inr (hbl.elim (fun h => .inl ⟨τ₀, h⟩) (fun ⟨ℓ₀, h⟩ => .inr ⟨ℓ₀, τ₀, h⟩))⟩
      intro Φ
      simp only [freshMutLoanCont, he_v_eq, wp_substMany_letIn_val]; exact .rfl

theorem stateRel_freshMutLoan_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ : State} {ρ : HLLCEnv} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {e_v k_r : HLLC.Expr} {Φ : HLLC.Iris.Post GF} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (haddr : holeHasLLBCAddr h = Bool.true) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((HLLC.Expr.letIn (anonVar u) e_v (freshMutLoanCont h v τ k_r)).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  obtain ⟨id_r, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hne_u : id_r ≠ .unnamed u := by rintro rfl; rw [State.set_self] at hfreshAnon; cases hfreshAnon
  have hvh_ns := holeToValHole_insideSharedValue_of_insideShared hnotInShr
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes (not_containsBorrowShrRes_of_freshLoan hfreshLoan))
    $$ Hst with ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
    %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hpt, Hvf⟩
  icases (OwnValLoanFrac.lookup_update_acc hvl hvh_ns) $$ Hvf with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, _⟩, Hvf_u, Hclose_vf⟩
  obtain ⟨loc, hloc_some, hha_llbc⟩ := holeHasLLBCAddr_spec haddr hroot hvl
    (by cases id_r with | var x => exact hvar_ok | unnamed _ => trivial) hno_r
  icases ((BI.and_intro .rfl OwnValLoanFrac.sizeof_eq).trans BI.persistent_and_sep_mp) $$ Hvf_u with
    ⟨Hvf_u, %hsz_llbc⟩
  have hsz_bot : u_llbc.sizeof = (toLLBCTy τ).sizeof := hsz_llbc.trans (hsize.trans (sizeof_toLLBCTy τ).symm)
  have hshr_some : ∀ ℓ', (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true) →
      (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ').isSome
        = Bool.true := fun ℓ' hex => by
    dsimp only [FracMap.add]; exact fml_isSome_add_left (hpool_res ℓ' (.inl hex)).isSome
  icases ((BI.and_intro .rfl (fml_ownValLoanFrac_to_ownValFrac.trans
      (freshMutLoan_wp_prep (E := E) (prog := prog_hllc) (k_r := k_r) (τ := τ) hwf.uniqueLoanShr hnotInAbs
        hnotInShr hroot hne_u hlook hget hvl he hshr_some (fun ℓ' q hq => (hqt ℓ' q hq).2.1) hS hagree hρ_r
        hvl_hv))).trans BI.persistent_and_sep_mp) $$ Hvf_u with
    ⟨Hvf_u, ⟨%hv_u, %hw_id, %hv_r', %ρ', ⟨%Hwp_k, %h_sym, %h_back, %h_notmp, %h_rest_ρ, %h_u_ρ, %h_idr_ρ,
      %h_hv_upd, %h_bot_id, %h_nonbot_id, %h_u_eq⟩⟩⟩
  ihave Hwp' : HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ $$ [Hwp]
  · iapply Hwp_k $$ Hwp
  ihave Hvf_back := Hclose_vf $$ %L %S %ρ %v %u_llbc %hu %fb_u %fl_u %v_r [] Hvf_u
  · ipureintro; exact ⟨Val.update_self_of_lookup hvl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  icases Hvf_back with ⟨%v_llbc₀, %hv_r₀, ⟨%hvu0, %hhu0⟩, Hvf_all⟩
  rw [llbcVal_update_self_of_lookup hvl_llbc] at hvu0; cases hvu0
  rw [hllcValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hhu0; cases hhu0
  rw [← hfb_id, ← hfl_id]
  imod (llbcInv_pin_holeAddr hsub hvl_llbc hha_llbc) $$ Hinv with ⟨%a, #Hha⟩
  ihave Hpt_loc : (loc ↦llbc v_llbc) $$ [Hpt]
  · iapply (show optPointsToLoc (GF := GF) (idRtLoc? uMap bMap id_r) v_llbc ⊢ (loc ↦llbc v_llbc) by
      rw [hloc_some]; exact .rfl) $$ Hpt
  imod (LLBC.Iris.llbcInv_mutBorrow hsub hvl_llbc hsz_bot
    (toLLBCValHole_insideSharedValue_of_insideShared hnotInShr)) $$ Hinv [Hpt_loc] with
    ⟨%ℓ_llbc, %u_anon, %v_llbc', %hvu_llbc, Hpt', Hanon, _, _⟩
  · iframe Hha Hpt_loc
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_llbc else L ℓ'
  have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hc)
    simp [L', hne]
  have hwf' := hwf.preserves_freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty haddr h_sym
  have hfind_st := state_freshMutLoan_findSharedLoanVal? hwf.uniqueLoanShr hwf'.uniqueLoanShr
    hget hvl hvu (holeToValHole_insideSharedValue_of_insideShared hnotInShr) hfreshAnon hne_u
  ihave Hvf_L' : OwnValLoanFrac (GF := GF) L' S ρ (fracsEnv id_r) (loanFracsEnv id_r) v_r v_llbc hv_r $$ [Hvf_all]
  · iapply (OwnValLoanFrac.congr_loanMap (L₀ := L) (L₁ := L') fun ℓ' hc =>
      (hL'_fresh ℓ' (.inl ⟨id_r, v_r, hget, hc⟩)).symm) $$ Hvf_all
  icases (OwnValLoanFrac.lookup_update_acc hvl hvh_ns) $$ Hvf_L' with
    ⟨%u_llbc', %hu', %fb_u', %fb_ctx', %fl_u', %fl_ctx', ⟨%hvl_llbc', %hvl_hv', %hfb_id', %hfl_id', _⟩,
      Hvf_u', Hclose_vf'⟩
  rw [hvl_llbc] at hvl_llbc'; cases hvl_llbc'
  rw [hvl_hv] at hvl_hv'; cases hvl_hv'
  ihave Hvf_lm : OwnValLoanFrac (GF := GF) L' S ρ' FracMap.empty FracMap.empty (.loanMut ℓ τ)
      (.loanMut ℓ_llbc (toLLBCTy τ)) hw_id $$ []
  · dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro
    exact ⟨by simp [L'], sizeof_toLLBCTy τ, rfl, rfl⟩
  ihave Hvf_r'_out := Hclose_vf' $$ %L' %S %ρ' %(.loanMut ℓ τ) %(.loanMut ℓ_llbc (toLLBCTy τ)) %hw_id
    %FracMap.empty %FracMap.empty %v_r' [] Hvf_lm
  · ipureintro
    exact ⟨hvu, fun _ _ => rfl, fun _ _ => rfl, fun σ _ => h_sym σ⟩
  icases Hvf_r'_out with ⟨%v_llbc₂, %hv_r₂, ⟨%hvu_llbc₂, %hvu_hv₂⟩, Hvf_r'⟩
  rw [hvu_llbc] at hvu_llbc₂; cases hvu_llbc₂
  rw [h_hv_upd] at hvu_hv₂; cases hvu_hv₂
  ihave Hvf_u_ad : OwnValLoanFrac (GF := GF) L' S ρ fb_u' fl_u' v u_llbc hv_u $$ [Hvf_u']
  · rcases h_u_eq with rfl | hbl
    · iexact Hvf_u'
    · iapply (OwnValLoanFrac.fml_of_bot_or_loanMut_hv hbl hv_u) $$ Hvf_u'
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then some u_anon else uMap u'
  let fracs' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then fb_u' else if id' == id_r then FracMap.add FracMap.empty fb_ctx' else fracsEnv id'
  let loanFracs' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then fl_u' else if id' == id_r then FracMap.add FracMap.empty fl_ctx' else loanFracsEnv id'
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have huMap'_id_r : idRtLoc? uMap' bMap id_r = some loc := by
    cases id_r with
    | var x => exact hloc_some
    | unnamed u₀ =>
      have hu₀ : u₀ ≠ u := fun h => hne_u (congrArg Ident.unnamed h)
      simpa [idRtLoc?, uMap', hu₀] using hloc_some
  ihave Hw : OwnIdEntry (GF := GF) L' S ρ' uMap' bMap fracs' loanFracs' (.unnamed u) (.borrowMut ℓ v) $$
      [Hanon Hvf_u_ad]
  · iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap) (fracs := fracs') (loanFracs := loanFracs')
      (id := .unnamed u) (loc := .anon u_anon) (by simp [idRtLoc?, uMap']) (fun _ => h_u_ρ)) $$ [Hanon]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hanon
    dsimp only [OwnValLoanFrac]; iexists u_llbc
    isplitl []; · ipureintro; simp [L']
    · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte]
      iapply (OwnValLoanFrac.congr_env fun σ hcs => (h_sym σ).symm) $$ Hvf_u_ad
  ihave Hid' : OwnIdEntry (GF := GF) L' S ρ' uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hpt' Hvf_r']
  · iapply (OwnIdEntry.mk_some_loc huMap'_id_r ?_) $$ Hpt'
    · intro hnb; cases hb : freshMutLoanIsBotId h v with
      | true => exact (h_bot_id hb).2
      | false => exact h_idr_ρ (h_nonbot_id hb).2
    · have hfr : fracs' id_r = FracMap.add FracMap.empty fb_ctx' := by simp [fracs', hne_u]
      have hflr : loanFracs' id_r = FracMap.add FracMap.empty fl_ctx' := by simp [loanFracs', hne_u]
      rw [hfr, hflr]; iexact Hvf_r'
  ihave Hpool' : shrTokBag (GF := GF) L' S f_pool' ls_pool $$ [Hpool]
  · iapply (shrTokBag_congr_loanMap (L₀ := L) (L₁ := L') (f := f_pool') fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [f_pool'] at hs
      simp [L', hne])
    cases hf_ℓ : f_pool ℓ with
    | none =>
      have hfeq : f_pool' = f_pool := funext fun ℓ' => by by_cases h' : ℓ' = ℓ <;> simp [f_pool', h', hf_ℓ]
      rw [hfeq]; iexact Hpool
    | some q₀ =>
      icases (shrTokBag_extract_single L S hf_ℓ (hcov ℓ (by simp [hf_ℓ])) hls).mp $$ Hpool with ⟨_, Hrp⟩
      iexact Hrp
  have hfold_eq := foldEnvFrac_move (v := .borrowMut ℓ v) fracsEnv fb_u' (FracMap.add FracMap.empty fb_ctx')
    hget (by rw [hfb_id', FracMap.empty_add]) hfreshAnon
  have hfold_loan_eq := foldEnvFrac_move (v := .borrowMut ℓ v) loanFracsEnv fl_u' (FracMap.add FracMap.empty fl_ctx')
    hget (by rw [hfl_id', FracMap.empty_add]) hfreshAnon
  have hcs_env : ∀ ℓ', (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)) id' = some w' ∧
      w'.containsLoanShr ℓ' = Bool.true) → ∃ id' w', Ω_l id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
    rintro ℓ' ⟨id', w', hg', hc'⟩
    simp only [State.set_apply] at hg'; split at hg'
    · cases hg'; exact ⟨id_r, v_r, hget, containsLoanShr_of_val_lookup hvl hc'⟩
    · split at hg'
      · cases hg'; rcases containsLoanShr_of_val_update hvu hc' with h1 | h2
        · exact ⟨id_r, v_r, hget, h1⟩
        · simp [Val.containsLoanShr] at h2
      · exact ⟨id', w', hg', hc'⟩
  have hq_ℓ : qTargets ℓ = none := by
    cases hq0 : qTargets ℓ with
    | none => rfl
    | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan hfreshLoan (hqt ℓ q hq0).1)
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      f_pool'.add ((foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).env fracs').add
        (foldAbsFrac Ω_l.abs fracsOut)) ℓ' =
      f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' :=
    fun ℓ' hne => by rw [hfold_eq]; dsimp only [FracMap.add]; simp [f_pool', hne]
  have hclm_imp : ∀ ℓ', ℓ' ≠ ℓ → ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).containsLoanMut ℓ' →
      Ω_l.containsLoanMut ℓ' := by
    rintro ℓ' hne (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
    · simp only [State.set_apply] at hg'; split at hg'
      · cases hg'; exact .inl ⟨id_r, v_r, hget, mv_containsLoanMut_of_lookup hvl hc'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_lm
          · exact .inl ⟨id_r, v_r, hget, hc_old⟩
          · simp [Val.containsLoanMut, beq_false_of_ne hne] at hc_lm
        · exact .inl ⟨id', w', hg', hc'⟩
    · exact .inr ⟨B, hB, hcB⟩
  have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' →
      ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).containsLoan ℓ' := by
    rintro ℓ' (⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩)
    · by_cases hid : id₀ = id_r
      · subst hid; rw [hget] at hg₀; cases hg₀
        cases hcv : v.containsLoan ℓ'
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
            containsLoan_of_val_lookup_update_false hvl hvu hcv hcz⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self _ _ _, by simp [Val.containsLoan, hcv]⟩
      · have hnu : id₀ ≠ .unnamed u := by
          rintro rfl
          have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
            rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfreshAnon] at hg1; cases hg1
        exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
    · exact .inr ⟨B, hB, hcB⟩
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L', S, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool', ls_pool
    isplitl []
    · ipureintro
      have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).abs = Ω_l.abs := rfl
      refine ⟨h_notmp hnoTmp, hnd, hls, (fun ℓ' hs => hcov ℓ' (by
          by_cases h' : ℓ' = ℓ; subst h'; simp [f_pool'] at hs; simpa [f_pool', h'] using hs)),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ' hc'
        have hcl_old : Ω_l.containsLoanShr ℓ' := hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr
        have hne : ℓ' ≠ ℓ := fun he => by
          subst he; rcases hcl_old with ⟨id', w', hg', hc0⟩ | ⟨B, hB, hc0⟩
          · exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc0⟩)
          · exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc0⟩)
        simpa [f_pool', hne] using hpool_res ℓ' hcl_old
      · intro ℓ' hex
        have hne : ℓ' ≠ ℓ := fun he => by
          subst he; obtain ⟨id', w', hg', hc'⟩ := hcs_env ℓ' hex
          exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
        rw [h_abs_eq, hft_ne ℓ' hne, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex)
      · intro ℓ' B hB hc'
        have hne : ℓ' ≠ ℓ := fun he => by
          subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
        rw [h_abs_eq, hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
      · intro ℓ' q hq
        have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
        rw [h_abs_eq, hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
        exact ⟨state_move_containsBorrowShrRes hget hvl hvu hne_u hfreshAnon id hbor,
          fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
      · intro ℓ' hs
        by_cases h' : ℓ' = ℓ
        · subst h'; dsimp only [FracMap.add] at hs
          rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ] at hs
          simp [f_pool', optQpAdd] at hs
        · rw [h_abs_eq, hft_ne ℓ' h'] at hs; exact hS ℓ' hs
      · intro ℓ' v_s hfs; rw [hfind_st ℓ'] at hfs
        obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
        refine ⟨u_pl, hv_s, hs, hns, (hm.congr_loanMap fun ℓ₀ hc₀ => ?_).congr_env fun σ _ => (h_sym σ).symm⟩
        exact (hL'_fresh ℓ₀ (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hfs hc₀)).symm
      · intro ℓ' u_pl hv_s hq hs
        obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
        exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find h_sym hfind_st hew⟩
      · intro ℓ' ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hcl)
        exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
          fun hc => hnmut (hclm_imp ℓ' hne hc), by rw [hL'_fresh ℓ' hcl]; exact hLeq⟩
      · exact hS_ext
    isplitl []; · iexact Hinv
    isplitl [Hw Hid' Hrest]
    · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).env =
          Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) (.borrowMut ℓ v)
            from rfl]
      iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hfreshAnon).2
      isplitl [Hw]; · iexact Hw
      dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
      isplitl [Hid']; · iexact Hid'
      iapply (BI.BigSepM.bigSepM_mono (m := Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)
        fun {id' w'} hdel => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel; split at hdel
      · cases hdel
      · rename_i hne_id
        have hne_id' : id' ≠ id_r := Ne.symm hne_id
        have hnu' : id' ≠ .unnamed u := by
          rintro rfl
          have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by rw [State.set_ne _ _ hne_id']; exact hdel
          rw [hfreshAnon] at hg1; cases hg1
        have hbw : w'.isBot = Bool.false → ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') :=
          fun _ => h_rest_ρ id' hnu' hne_id'
        have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry L' S ρ uMap bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_loanMap fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)
        have h2 : OwnIdEntry (GF := GF) L' S ρ uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry L' S ρ' uMap bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_env hbw fun σ _ => (h_sym σ).symm
        have h3 : OwnIdEntry (GF := GF) L' S ρ' uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry L' S ρ' uMap' bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_uMap fun u' heq => by
            subst heq; have hu_ne : u' ≠ u := fun h' => hnu' (congrArg Ident.unnamed h'); simp [uMap', hu_ne]
        exact ((h1.trans h2).trans h3).trans (OwnIdEntry.congr_frac (by simp [fracs', hnu', hne_id'])
          (by simp [loanFracs', hnu', hne_id']))
    isplitl [Habs]
    · dsimp only [State.set]
      iapply (OwnAbsList.congr_env fun B _ => h_back B.absId)
      iapply (OwnAbsList.congr_loanMap fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩)) $$ Habs
    · iexact Hpool'
  · iexact Hwp'

/-! ### `reborrowMutBorrow` (Guarded) -/

private theorem llbcVal_exists_update_of_lookup :
    ∀ {vh : LLBC.ValHole} {v u w : LLBC.Val},
      v.lookup vh = some u → ∃ v', v.update vh w = some v'
  | .here, _, _, w, _ => ⟨w, rfl⟩
  | .step vh δ, v, u, w, hl => by
    cases δ <;> simp only [LLBC.Val.lookup] at hl <;> simp only [LLBC.Val.update]
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        dsimp only; exact llbcVal_exists_update_of_lookup hm

private theorem llbcVal_containsLoan_of_lookup_notShr {ℓ₀ : LLBC.Loan} :
    ∀ {vh : LLBC.ValHole} {v u : LLBC.Val},
      v.lookup vh = some u → vh.insideSharedValue = Bool.false →
      u.containsLoan ℓ₀ = Bool.true → v.containsLoan ℓ₀ = Bool.true
  | .here, _, _, hl, _, hc => by cases hl; exact hc
  | .step vh δ, v, u, hl, hns, hc => by
    have hns' : vh.insideSharedValue = Bool.false := by
      cases δ <;> simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared,
        Bool.false_or, Bool.true_or] at hns <;> simp_all
    cases δ <;> simp only [LLBC.Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        · refine llbcVal_containsLoan_of_lookup_notShr hm hns' ?_
          all_goals first
            | exact hc
            | (simp [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared] at hns; cases hns)
            | simp [LLBC.Val.containsLoan, hc]

private theorem llbcInv_reborrowMutBorrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {loc : LLBC.Iris.RtLoc} {v_loc u_llbc : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ₀_pl : LLBC.Loan} {τ : Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ₀_pl u_llbc))
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (loc ↦llbc v_loc) ={E}=∗
      ∃ ℓ₁_pl u_anon v_loc',
        ⌜ℓ₁_pl ≠ ℓ₀_pl ∧ v_loc.update vh (.borrowMut ℓ₁_pl u_llbc) = some v_loc'⌝ ∗
        (loc ↦llbc v_loc') ∗
        (u_anon ↦anon (.borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ)))) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  iintro #Hinv Hpt
  unfold LLBC.Iris.LLBCInv
  imod (inv_acc_timeless (N := LLBC.Iris.llbcN) (P := LLBC.Iris.LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold LLBC.Iris.LLBCInvBody
  icases Hbody with ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hpt with %hget
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf.loc_isLLBC loc v_loc hget
  have hisLLBC_u : u_llbc.isLLBC = Bool.true := by
    simpa [LLBC.Val.isLLBC] using LLBC.Val.lookup_isLLBC hisLLBC_loc hlook
  let ℓ₁_pl : LLBC.Loan := LLBC.Iris.freshLoan Ω m_addr
  have hne_ℓ : ℓ₁_pl ≠ ℓ₀_pl := by
    rintro he
    have hc1 := llbcVal_containsLoan_of_lookup_notShr (ℓ₀ := ℓ₀_pl) hlook hnotShr (by simp [LLBC.Val.containsLoan])
    rw [← he, LLBC.Iris.freshLoan_containsLoan_false Ω m_addr hget] at hc1
    cases hc1
  have hfresh_m : Iris.Std.PartialMap.get? (M := LLBC.Iris.LoanMapF) m_addr ℓ₁_pl = none :=
    LLBC.Iris.freshLoan_addr_none Ω m_addr
  have hfresh_Ω : ∀ loc₀ v₀, Ω.get? loc₀ = some v₀ → v₀.containsLoan ℓ₁_pl = Bool.false :=
    fun _ _ hg₀ => LLBC.Iris.freshLoan_containsLoan_false Ω m_addr hg₀
  let u_anon := Ω.freshAnon
  have hfresh_anon : Ω.get? (.anon u_anon) = none := Ω.get?_freshAnon
  obtain ⟨v_loc', hupd⟩ := llbcVal_exists_update_of_lookup (w := .borrowMut ℓ₁_pl u_llbc) hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true :=
    LLBC.Val.update_isLLBC hisLLBC_loc (by simpa [LLBC.Val.isLLBC] using hisLLBC_u) hupd
  let w_anon : LLBC.Val := .borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))
  have hw_anon_llbc : w_anon.isLLBC = Bool.true := rfl
  let addrof' : LLBC.Loan → PL.Addr := fun ℓ' => if ℓ' = ℓ₁_pl then addrof ℓ₀_pl else addrof ℓ'
  have haddrof_eq : addrof' ℓ₀_pl = addrof' ℓ₁_pl := by
    dsimp only [addrof']; split <;> split <;> simp_all
  have hwf_addr' : ∀ ℓ' a', Iris.Std.PartialMap.get? (M := LLBC.Iris.LoanMapF) m_addr ℓ' = some a' →
      addrof' ℓ' = a' := fun ℓ' a' hga => by
    have hne : ℓ' ≠ ℓ₁_pl := by rintro rfl; rw [hfresh_m] at hga; cases hga
    simp [addrof', hne]; exact hwf.addr_sound ℓ' a' hga
  have hcongr : ∀ loc₀ v₀ ℓ', Ω.get? loc₀ = some v₀ → v₀.containsLoan ℓ' = Bool.true →
      addrof ℓ' = addrof' ℓ' := fun loc₀ v₀ ℓ' hg₀ hc₀ => by
    have hne : ℓ' ≠ ℓ₁_pl := by rintro rfl; rw [hfresh_Ω loc₀ v₀ hg₀] at hc₀; cases hc₀
    simp [addrof', hne]
  ihave Hcells₁ := LLBC.Iris.ownStateCells_congr_addrof hcongr $$ Hcells
  have hsz_eq : v_loc'.sizeof = v_loc.sizeof := LLBC.Val.update_sizeof_eq hlook hupd rfl
  have Hloc_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof') hget
  unfold LLBC.Iris.locCells at Hloc_acc
  icases Hloc_acc $$ Hcells₁ with ⟨⟨Hsz_c, Hval_c⟩, Hclose_c⟩
  icases LLBC.Iris.valCellsOpt_lookup_acc vh hlook hnotShr $$ Hval_c with ⟨Hvh, Hclose_vh⟩
  have hcells_eq : LLBC.Iris.valCellsOpt (GF := GF) addrof'
      (LLBC.Iris.valHoleAddr? addrof' v_loc loc.toAddr? vh) (.borrowMut ℓ₀_pl u_llbc) =
      LLBC.Iris.valCellsOpt (GF := GF) addrof'
      (LLBC.Iris.valHoleAddr? addrof' v_loc loc.toAddr? vh) (.borrowMut ℓ₁_pl u_llbc) := by
    cases LLBC.Iris.valHoleAddr? addrof' v_loc loc.toAddr? vh <;>
      dsimp only [LLBC.Iris.valCellsOpt, LLBC.Iris.valCells, LLBC.Iris.valCellsNoAddr] <;>
      rw [haddrof_eq]
  ihave Hvh' := (BIBase.BiEntails.of_eq hcells_eq) $$ Hvh
  ihave Hval_c' := Hclose_vh $$ %(.borrowMut ℓ₁_pl u_llbc) %v_loc' [] Hvh'
  · ipureintro; exact ⟨rfl, hupd⟩
  ihave Hsz_c' : LLBC.Iris.locSizeTok (GF := GF) loc v_loc'.sizeof $$ [Hsz_c]
  · rw [hsz_eq]; iexact Hsz_c
  ihave Hcells₂ := Hclose_c $$ %v_loc' [Hsz_c' Hval_c']
  · iframe Hsz_c' Hval_c'
  have hne_loc : .anon u_anon ≠ loc := by rintro he; rw [he, hget] at hfresh_anon; cases hfresh_anon
  have hfresh_anon' : (Ω.set loc v_loc').get? (.anon u_anon) = none := by
    simpa [LLBC.Iris.RtStateLLBC.set_apply, hne_loc] using hfresh_anon
  have Hwanon_c : ⊢@{IProp GF} LLBC.Iris.locCells addrof' (.anon u_anon) w_anon := by
    dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?,
      LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr, LLBC.Iris.valCells, w_anon]
    isplitl [] <;> ipureintro
    · trivial
    · exact haddrof_eq.symm
  ihave Hcells' : LLBC.Iris.ownStateCells (GF := GF) addrof' ((Ω.set loc v_loc').set (.anon u_anon) w_anon) $$ [Hcells₂]
  · iapply (LLBC.Iris.ownStateCells_insert (addrof := addrof') hfresh_anon').2
    isplitl []
    · iapply Hwanon_c
    · iexact Hcells₂
  imod (LLBC.Iris.pointsToLoc_update v_loc') $$ Hloc Hpt with ⟨Hloc₁, Hpt'⟩
  imod (LLBC.Iris.pointsToAnon_alloc w_anon hfresh_anon') $$ Hloc₁ with ⟨Hloc', Hanon⟩
  imod Hclose $$ [Hloc' Haddr Hcells'] with -
  · iexists (Ω.set loc v_loc').set (.anon u_anon) w_anon, m_addr, addrof'
    iframe Hloc' Haddr Hcells'
    ipureintro; exact ⟨((hwf.update_loc hisLLBC_loc').update_loc hw_anon_llbc).loc_isLLBC, hwf_addr'⟩
  imodintro
  iexists ℓ₁_pl, u_anon, v_loc'
  iframe Hpt' Hanon
  ipureintro; exact ⟨hne_ℓ, hupd⟩

private theorem state_reborrowMutBorrow_findSharedLoanVal?
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁.get? (.unnamed u) = none) (ℓ' : Loan) :
    (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findSharedLoanVal? ℓ' =
      Ω_l.findSharedLoanVal? ℓ' := by
  have h₁ : Ω₁.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    update_preserves_findSharedLoanVal?_of_find_eq hall hu hnotShr hlook hupd
      (by simp [Val.countLoanShr]) (by simp [Val.findSharedLoan?])
  have hamo₁ := (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd
    (hall.uniqueAbsIn h) (by simp [Val.countLoanShr])
  rw [State.findSharedLoanVal?_eq_of_set_no_loanShr hamo₁
    (fun w hw => by rw [hfreshAnon] at hw; cases hw) (by simp [Val.containsLoanShr]), h₁]

private theorem OwnValLoanFrac.rmb_destruct_borrowMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.borrowMut ℓ v) u_llbc hv ⊢
      ∃ w_u, ⌜u_llbc = .borrowMut (L ℓ) w_u⌝ ∗ OwnValLoanFrac L S ρ fb fl v w_u hv := by
  dsimp only [OwnValLoanFrac]; exact .rfl

private theorem OwnValLoanFrac.rmb_of_borrowMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {ℓ : Loan} {v : Val} {w_u : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v w_u hv ⊢
      OwnValLoanFrac L S ρ fb fl (.borrowMut ℓ v) (.borrowMut (L ℓ) w_u) hv := by
  dsimp only [OwnValLoanFrac]; iintro H; iexists w_u; isplitl []
  · ipureintro; rfl
  · iexact H

private theorem reborrowMutBorrow_wp_prep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog : HLLC.Prog}
    {Ω_l : State} {ρ : HLLCEnv}
    {h : Hole} {id_r : Ident} {ℓ₀ : Loan} {v : Val}
    {hv_r hu : HLLC.Val} {e_v : HLLC.Expr}
    (hnotInAbs : h.insideAbs = Bool.false) (hroot : h.root = .id id_r)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hρ_r : ρ.lookup? (identToHLLC id_r) = some hv_r)
    (hvl_hv : hllcValLookup? hv_r (holeToValHole h) = some hu)
    (hsym : ∀ σ τ, v = .sym σ τ → ρ.lookup? (symVar σ) = some hu) :
    ∀ (Φ : HLLC.Iris.Post GF),
      HLLC.Iris.wp E prog (e_v.substMany ρ) Φ = iprop(|={E}=> Φ (HLLC.Iris.RtVal.val hu)) := by
  cases he with
  | noneHole hnone _ =>
    obtain ⟨e_s, he_s⟩ := holeToExprStateHLLC_isSome_move hnotInAbs hlook rfl rfl
    rw [he_s] at hnone; cases hnone
  | someHole hsome =>
    intro Φ
    cases hv_eq : v with
    | sym σ τ =>
      refine wp_substMany_holeToExprStateHLLC hsome
        (fun _ _ hs => by rw [hlook] at hs; simp [Option.map, Val.stripLoans] at hs)
        (fun _ σ' _ hs => by
          rw [hlook] at hs; simp [Option.map, Val.stripLoans, hv_eq] at hs
          obtain ⟨_, rfl, _⟩ := hs; exact hsym _ _ hv_eq)
        (fun _ _ => evalHolePrev?_of_hllcValLookup? hnotInAbs hroot hρ_r hvl_hv) Φ
    | lit _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | borrowMut _ _
    | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      refine wp_substMany_holeToExprStateHLLC hsome
        (fun _ _ hs => by rw [hlook] at hs; simp [Option.map, Val.stripLoans] at hs)
        (fun _ _ _ hs => by rw [hlook] at hs; simp [Option.map, Val.stripLoans, hv_eq] at hs)
        (fun _ _ => evalHolePrev?_of_hllcValLookup? hnotInAbs hroot hρ_r hvl_hv) Φ

private theorem state_reborrowMutBorrow_containsLoanShr_env
    {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {vh : ValHole}
    {ℓ₀ ℓ₁ : Loan} {τ : Ty} {u : Unnamed}
    (hget : Ω_l.get? id_r = some v_r) (hvl : v_r.lookup vh = some (.borrowMut ℓ₀ v))
    (hvu : v_r.update vh (.borrowMut ℓ₁ v) = some v_r') (ℓ' : Loan) :
    (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).get? id' = some w' ∧
        w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω_l.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  simp only [State.set_apply] at hg'
  split at hg'
  · cases hg'; cases hc'
  · split at hg'
    · cases hg'
      have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hvl hvu (by simp [Val.countLoanShr])
      have hcr : v_r.containsLoanShr ℓ' = Bool.true :=
        Val.containsLoanShr_iff_countLoanShr_pos.mpr
          (hcnt ▸ Val.containsLoanShr_iff_countLoanShr_pos.mp hc')
      exact ⟨id_r, v_r, hget, hcr⟩
    · exact ⟨id', w', hg', hc'⟩

private theorem HLLCEnv.lookup?_set_anon_sym {ρ : HLLCEnv} (u : Unnamed) (hu : HLLC.Val) (σ : SymId) :
    (ρ.set (anonVar u) hu).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  have hne : symVar σ ≠ anonVar u := fun he => by
    have h := congrArg (fun s : String => s.toList[1]?) he
    simp [symVar, anonVar] at h
  simp [HLLCEnv.lookup?_set, hne]

private theorem HLLCEnv.lookup?_set_anon_back {ρ : HLLCEnv} (u : Unnamed) (hu : HLLC.Val) (A : AbsId) :
    (ρ.set (anonVar u) hu).lookup? (backVar A) = ρ.lookup? (backVar A) := by
  have hne : backVar A ≠ anonVar u := fun he => by
    have h := congrArg (fun s : String => s.toList[1]?) he
    simp [backVar, anonVar] at h
  simp [HLLCEnv.lookup?_set, hne]

private theorem HLLCEnv.lookup?_set_anon_ident_ne {ρ : HLLCEnv} {id : Ident} {u : Unnamed}
    (hne : id ≠ .unnamed u) (hu : HLLC.Val) :
    (ρ.set (anonVar u) hu).lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := by
  have hne' : identToHLLC id ≠ anonVar u := fun h => hne (identToHLLC_inj.mp h)
  simp [HLLCEnv.lookup?_set, hne']

private theorem reborrowMutBorrow_update_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {v_r v_r' v : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {ℓ₁_pl : LLBC.Loan}
    {v_llbc v_llbc' w_u : LLBC.Val} {hv_r hu : HLLC.Val}
    (hvl : v_r.lookup vh = some (.borrowMut ℓ₀ v))
    (hvu : v_r.update vh (.borrowMut ℓ₁ v) = some v_r')
    (hns : vh.insideSharedValue = Bool.false)
    (hnot : v_r.containsLoan ℓ₁ = Bool.false) (hne0 : ℓ₀ ≠ ℓ₁)
    (hvl_llbc : v_llbc.lookup (toLLBCValHole vh) = some (.borrowMut (L ℓ₀) w_u))
    (hvl_hv : hllcValLookup? hv_r vh = some hu)
    (hupd_llbc : v_llbc.update (toLLBCValHole vh) (.borrowMut ℓ₁_pl w_u) = some v_llbc') :
    let L' := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then ℓ₁_pl else L ℓ'
    OwnValLoanFrac (GF := GF) L S ρ fb fl v_r v_llbc hv_r ⊢
      OwnValLoanFrac L' S ρ fb fl v_r' v_llbc' hv_r := by
  intro L'
  iintro Hvf_r
  ihave Hvf_r' := (OwnValLoanFrac.congr_loanMap_put_ne (ℓ_pl := ℓ₁_pl) hnot) $$ Hvf_r
  icases (OwnValLoanFrac.lookup_update_acc (L := L') hvl hns) $$ Hvf_r' with
    ⟨%u₁, %hu₁, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hl_u, %hh_u, %hfb_eq, %hfl_eq, _⟩, Hvf_u, Hclose⟩
  rw [hvl_llbc] at hl_u; cases hl_u
  rw [hvl_hv] at hh_u; cases hh_u
  have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne0]
  have hL'1 : L' ℓ₁ = ℓ₁_pl := by simp [L']
  icases OwnValLoanFrac.rmb_destruct_borrowMut $$ Hvf_u with ⟨%w₁, %hw₁, Hvf_v⟩
  rw [← hL'0] at hw₁; cases hw₁
  ihave Hvf_new : OwnValLoanFrac (GF := GF) L' S ρ fb_u fl_u (.borrowMut ℓ₁ v) (.borrowMut ℓ₁_pl w_u) hu
    $$ [Hvf_v]
  · rw [← hL'1]; iapply (OwnValLoanFrac.rmb_of_borrowMut (L := L') (ℓ := ℓ₁)) $$ Hvf_v
  ihave Hres_ex := Hclose $$ %L' %S %ρ %(.borrowMut ℓ₁ v) %(.borrowMut ℓ₁_pl w_u) %hu %fb_u %fl_u %v_r' []
    Hvf_new
  · ipureintro; exact ⟨hvu, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  icases Hres_ex with ⟨%v_llbc₁, %hv_r₁, ⟨%hu_llbc₁, %hu_hv₁⟩, Hres⟩
  rw [hupd_llbc] at hu_llbc₁; cases hu_llbc₁
  rw [hllcValUpdate?_self hv_r vh hvl_hv] at hu_hv₁; cases hu_hv₁
  rw [← hfb_eq, ← hfl_eq]; iexact Hres

theorem stateRel_reborrowMutBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ : State} {ρ : HLLCEnv} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {k_r e_v : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁.get? (.unnamed u) = none)
    (he : HoleOrValToExprHLLC Ω_l h v e_v) (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((HLLC.Expr.letIn (anonVar u) e_v k_r).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  cases hr_eq : h.root with
  | abs a i =>
    have hin : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
    rw [hin] at hnotInAbs; cases hnotInAbs
  | id id_r =>
    have hlook' := hlook
    rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
    change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some (.borrowMut ℓ₀ v) at hlook'
    cases hg_eq : Ω_l.get? id_r with
    | none => rw [hg_eq] at hlook'; cases hlook'
    | some v_r =>
      rw [hg_eq] at hlook'
      change v_r.lookup (holeToValHole h) = some (.borrowMut ℓ₀ v) at hlook'
      have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by
        rw [hr_eq]; exact hg_eq
      obtain ⟨v_r', hvu, hupd₁⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
      have hupd₁_eq : Ω₁ = Ω_l.set id_r v_r' := by
        rw [hr_eq] at hupd₁; change some (Ω_l.set id_r v_r') = some Ω₁ at hupd₁
        cases hupd₁; rfl
      subst hupd₁_eq
      have hne_u : id_r ≠ .unnamed u := by
        rintro rfl; simp [State.set_apply] at hfreshAnon
      have hno_bor : valHasNoBorrowMutAndLoans v_r = Bool.false :=
        valHasNoBorrowMutAndLoans_lookup_false hlook' rfl
      have hnb_r : v_r.isBot = Bool.false := by
        cases hvb : v_r.isBot with
        | false => rfl
        | true => cases v_r <;> simp_all [Val.isBot, valHasNoBorrowMutAndLoans]
      have hnot_ℓ₁_root : v_r.containsLoan ℓ₁ = Bool.false :=
        hfreshLoan.containsLoan_false_of_lookup hlook_root
      have hne01 : ℓ₀ ≠ ℓ₁ := fun he => by
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook
        subst he; simp [Val.containsLoan] at hc
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        simpa [holeToValHole_insideSharedValue] using hnotInShr
      unfold OwnStateFrameAt
      iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
      icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes (not_containsBorrowShrRes_of_freshLoan hfreshLoan)) $$ Hst with
        ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
      unfold OwnStateWith
      icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
        %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
      icases OwnIdEntry.elim_borrowMut_or_loan hno_bor $$ Hid_r with
        ⟨%loc, %v_llbc, %hv_r, ⟨%hloc_some, %hρ_r⟩, Hpt, Hvf_r⟩
      icases OwnValLoanFrac.lookup_update_acc hlook' hvh_ns $$ Hvf_r with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, _⟩, Hvf_u, Hclose⟩
      icases OwnValLoanFrac.rmb_destruct_borrowMut $$ Hvf_u with ⟨%w_u, %hu_eq, Hvf_v'⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_v' with
        ⟨Hvf_v', %hm_v⟩
      have hsym : ∀ σ τ, v = .sym σ τ → ρ.lookup? (symVar σ) = some hu := fun σ τ hv => by
        subst hv; exact hm_v.1
      have Hwp_ev := reborrowMutBorrow_wp_prep (GF := GF) (E := E) (prog := prog_hllc) hnotInAbs hr_eq hlook he
        (hρ_r hnb_r) hvl_hv hsym
      have Hwp_eq : HLLC.Iris.wp (GF := GF) E prog_hllc
          ((HLLC.Expr.letIn (anonVar u) e_v k_r).substMany ρ) Φ =
          iprop(|={E}=> HLLC.Iris.wp E prog_hllc (k_r.substMany (ρ.set (anonVar u) hu)) Φ) := by
        rw [wp_substMany_letIn_bind, Hwp_ev]; rfl
      ihave Hwp_m : iprop(|={E}=> HLLC.Iris.wp (GF := GF) E prog_hllc
          (k_r.substMany (ρ.set (anonVar u) hu)) Φ) $$ [Hwp]
      · rw [← Hwp_eq]; iexact Hwp
      imod Hwp_m with Hwp'
      subst hu_eq
      have hns_llbc := toLLBCValHole_insideSharedValue_of_insideShared hnotInShr
      imod (llbcInv_reborrowMutBorrow (τ := τ) hsub hvl_llbc hns_llbc) $$ Hinv Hpt with
        ⟨%ℓ₁_pl, %u_anon, %v_llbc', ⟨%hne_ℓ, %hupd_llbc⟩, Hpt', Hanon⟩
      ihave Hvf_b := OwnValLoanFrac.rmb_of_borrowMut (L := L) (ℓ := ℓ₀) $$ Hvf_v'
      ihave Hres_b := Hclose $$ %L %S %ρ %(.borrowMut ℓ₀ v) %(.borrowMut (L ℓ₀) w_u) %hu %fb_u %fl_u %v_r [] Hvf_b
      · ipureintro; exact ⟨Val.update_self_of_lookup hlook', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      icases Hres_b with ⟨%v_llbc₀, %hv_r₀, ⟨%hupd_llbc₀, %hupd_hv₀⟩, Hvf_r0⟩
      rw [llbcVal_update_self_of_lookup hvl_llbc] at hupd_llbc₀; cases hupd_llbc₀
      rw [hllcValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hupd_hv₀; cases hupd_hv₀
      ihave Hvf_r0' : OwnValLoanFrac (GF := GF) L S ρ (fracsEnv id_r) (loanFracsEnv id_r) v_r v_llbc hv_r $$ [Hvf_r0]
      · rw [hfb_id, hfl_id]; iexact Hvf_r0
      let L' : Loan → LLBC.Loan := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then ℓ₁_pl else L ℓ'
      let ρ' : HLLCEnv := ρ.set (anonVar u) hu
      ihave Hvf_r' := reborrowMutBorrow_update_ownVal hlook' hvu hvh_ns hnot_ℓ₁_root hne01
        hvl_llbc hvl_hv hupd_llbc $$ Hvf_r0'
      ihave Hvf_r'' := OwnValLoanFrac.congr_env (fun σ _ => (HLLCEnv.lookup?_set_anon_sym u hu σ).symm) $$ Hvf_r'
      let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if (u' == u) = Bool.true then some u_anon else uMap u'
      let fracs' : Ident → FracMap := fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty else fracsEnv id'
      let loanFracs' : Ident → FracMap := fun id' =>
        if (id' == .unnamed u) = Bool.true then FracMap.empty else loanFracsEnv id'
      let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then none else f_pool ℓ'
      have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne : ℓ' ≠ ℓ₁ := fun he => hfreshLoan (he ▸ hc)
        simp [L', hne]
      have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne01]
      have hL'1 : L' ℓ₁ = ℓ₁_pl := by simp [L']
      have huMap'_id_r : idRtLoc? uMap' bMap id_r = some loc := by
        cases id_r with
        | var x => exact hloc_some
        | unnamed j =>
          have hju : j ≠ u := fun h => hne_u (congrArg Ident.unnamed h)
          simpa [idRtLoc?, uMap', hju] using hloc_some
      have hnb_r' : v_r'.isBot = Bool.false :=
        val_isBot_eq_of_update hlook' hvu rfl ▸ hnb_r
      ihave Hid' : OwnIdEntry (GF := GF) L' S ρ' uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hpt' Hvf_r'']
      · iapply (OwnIdEntry.mk_some_loc huMap'_id_r
          (fun _ => (HLLCEnv.lookup?_set_anon_ident_ne hne_u hu).trans (hρ_r hnb_r))) $$ Hpt'
        · simp only [fracs', loanFracs', beq_false_of_ne hne_u, Bool.false_eq_true, ↓reduceIte]; iexact Hvf_r''
      ihave Hvf_u_new : OwnValLoanFrac (GF := GF) L' S ρ' FracMap.empty FracMap.empty
          (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.borrowMut (L ℓ₀) (.loanMut ℓ₁_pl (toLLBCTy τ))) hu $$ []
      · rw [← hL'0]
        iapply (OwnValLoanFrac.rmb_of_borrowMut (L := L') (ℓ := ℓ₀))
        dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro
        exact ⟨by rw [hL'1], sizeof_toLLBCTy τ, rfl, rfl⟩
      ihave Hw : OwnIdEntry (GF := GF) L' S ρ' uMap' bMap fracs' loanFracs' (.unnamed u)
          (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) $$ [Hanon Hvf_u_new]
      · iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap) (fracs := fracs') (loanFracs := loanFracs')
          (id := .unnamed u) (loc := .anon u_anon) (hv := hu) (by simp [idRtLoc?, uMap'])
          (fun _ => by simp [identToHLLC, ρ', HLLCEnv.lookup?_set])) $$ [Hanon]
        · unfold LLBC.Iris.pointsToAnon; iexact Hanon
        · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte]; iexact Hvf_u_new
      ihave Hpool' : shrTokBag (GF := GF) L' S f_pool' ls_pool $$ [Hpool]
      · iapply (shrTokBag_clear_single_congr_loanMap ℓ₁ hls hcov
          (fun ℓ' hne => by dsimp only [L']; simp [beq_false_of_ne hne])) $$ Hpool
      have hfind_st := fun ℓ' => state_reborrowMutBorrow_findSharedLoanVal? (τ := τ)
        hwf.wf.allUniqueAbs hwf.uniqueLoanShr hnotInShr hlook hupd hfreshAnon ℓ'
      have hfold_eq : foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env fracs' =
          foldEnvFrac Ω_l.env fracsEnv := by
        have hfr_eq : fracs' = fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty
            else if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id' :=
          funext fun id' => by
            by_cases h1 : id' = .unnamed u <;> by_cases h2 : id' = id_r <;> simp [fracs', h1, h2]
        rw [hfr_eq]
        exact foldEnvFrac_move fracsEnv FracMap.empty (fracsEnv id_r) hg_eq
          (FracMap.empty_add _).symm hfreshAnon
      have hfold_loan_eq : foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env
          loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv := by
        have hfr_eq : loanFracs' = fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty
            else if (id' == id_r) = Bool.true then loanFracsEnv id_r else loanFracsEnv id' :=
          funext fun id' => by
            by_cases h1 : id' = .unnamed u <;> by_cases h2 : id' = id_r <;> simp [loanFracs', h1, h2]
        rw [hfr_eq]
        exact foldEnvFrac_move loanFracsEnv FracMap.empty (loanFracsEnv id_r) hg_eq
          (FracMap.empty_add _).symm hfreshAnon
      have hcs_env := state_reborrowMutBorrow_containsLoanShr_env (τ := τ) (u := u) hg_eq hlook' hvu
      have hclm_imp : ∀ ℓ', ℓ' ≠ ℓ₁ →
          ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).containsLoanMut ℓ' →
          Ω_l.containsLoanMut ℓ' := by
        rintro ℓ' hne (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
        · simp only [State.set_apply] at hg'; split at hg'
          · cases hg'; simp [Val.containsLoanMut, beq_false_of_ne hne] at hc'
          · split at hg'
            · cases hg'
              rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_w
              · exact .inl ⟨id_r, v_r, hg_eq, hc_old⟩
              · exact .inl ⟨id_r, v_r, hg_eq, mv_containsLoanMut_of_lookup hlook' (by simpa [Val.containsLoanMut] using hc_w)⟩
            · exact .inl ⟨id', w', hg', hc'⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hcl_mono : ∀ ℓ', ℓ' ≠ ℓ₁ → Ω_l.containsLoan ℓ' →
          ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).containsLoan ℓ' := by
        intro ℓ' hne1 hc
        by_cases h0 : ℓ' = ℓ₀
        · subst h0; exact .inl ⟨.unnamed u, _, State.set_self _ _ _, by simp [Val.containsLoan]⟩
        · rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              refine .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], ?_⟩
              rw [val_containsLoan_of_update hlook' hvu
                (by simp [Val.containsLoan, beq_false_of_ne h0, beq_false_of_ne hne1])]
              exact hcz
            · have hnu : id₀ ≠ .unnamed u := by
                rintro rfl
                have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
                  rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
                rw [hfreshAnon] at hg1; cases hg1
              exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
          · exact .inr ⟨B, hB, hcB⟩
      have hq_ℓ : qTargets ℓ₁ = none := by
        cases hq : qTargets ℓ₁ with
        | none => rfl
        | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan hfreshLoan (hqt ℓ₁ q hq).1)
      imodintro
      iexists ρ'
      isplitl []
      · ipureintro
        exact ReorgWF.preserves_reborrowMutBorrow hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty
          hnotInShr hnotInAbs (HLLCEnv.lookup?_set_anon_sym u hu)
      isplitr [Hwp']
      · iexists L', S, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool', ls_pool
        isplitl []
        · ipureintro
          have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).abs = Ω_l.abs := rfl
          have hft_ne : ∀ ℓ', ℓ' ≠ ℓ₁ →
              f_pool'.add ((foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env fracs').add
                (foldAbsFrac Ω_l.abs fracsOut)) ℓ' =
              f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := fun ℓ' hne => by
            dsimp only [FracMap.add]; rw [hfold_eq]; simp [f_pool', hne]
          refine ⟨HLLCEnv.noTmpVars_set hnoTmp (fun idx he => by have h := congrArg (fun s : String => s.toList[1]?) he; simp [anonVar, tmpVar] at h) hu,
            hnd, hls, (fun ℓ' hs => hcov ℓ' (by by_cases he : ℓ' = ℓ₁; subst he; simp [f_pool'] at hs; simpa [f_pool', he] using hs)),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro ℓ' hc'
            have hcl_old : Ω_l.containsLoanShr ℓ' := hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr
            have hne : ℓ' ≠ ℓ₁ := fun he => by
              subst he; rcases hcl_old with ⟨id', w', hg', hc0⟩ | ⟨B, hB, hc0⟩
              · exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc0⟩)
              · exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc0⟩)
            simpa [f_pool', hne] using hpool_res ℓ' hcl_old
          · intro ℓ' hex
            have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; obtain ⟨id', w', hg', hc'⟩ := hcs_env ℓ' hex; exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
            rw [h_abs_eq, hft_ne ℓ' hne, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex)
          · intro ℓ' B hB hc'
            have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
            rw [h_abs_eq, hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
          · intro ℓ' q hq
            have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
            rw [h_abs_eq, hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
            refine ⟨?_, fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
            rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
            · by_cases hid : id₀ = id_r
              · subst hid; rw [hg_eq] at hg₀; cases hg₀
                exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
                  val_containsBorrowShrRes_of_update_imp hlook' hvu id hcz⟩
              · have hnu : id₀ ≠ .unnamed u := by
                  rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
                  rw [hfreshAnon] at hg1; cases hg1
                exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
            · exact .inr ⟨B, hB, hcB⟩
          · intro ℓ' hs
            by_cases h' : ℓ' = ℓ₁
            · subst h'; dsimp only [FracMap.add] at hs
              rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ] at hs
              simp [f_pool', optQpAdd] at hs
            · rw [h_abs_eq, hft_ne ℓ' h'] at hs; exact hS ℓ' hs
          · intro ℓ' v_s hfs; rw [hfind_st ℓ'] at hfs
            obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
            refine ⟨u_pl, hv_s, hs, hns, (hm.congr_loanMap fun ℓ_c hc_c => ?_).congr_env
              fun σ _ => (HLLCEnv.lookup?_set_anon_sym u hu σ).symm⟩
            exact (hL'_fresh ℓ_c (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hfs hc_c)).symm
          · intro ℓ' u_pl hv_s hq hs
            obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
            exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find (HLLCEnv.lookup?_set_anon_sym u hu) hfind_st hew⟩
          · intro ℓ' ℓ_pl hLe
            obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
            have hne1 : ℓ' ≠ ℓ₁ := fun he => hfreshLoan (he ▸ hcl)
            exact ⟨hcl_mono ℓ' hne1 hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
              fun hc => hnmut (hclm_imp ℓ' hne1 hc), by rw [hL'_fresh ℓ' hcl]; exact hLeq⟩
          · exact hS_ext
        isplitl []; · iexact Hinv
        isplitl [Hw Hid' Hrest]
        · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env =
              Iris.Std.PartialMap.insert (M := StateF) (Ω_l.set id_r v_r').env (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) from rfl]
          iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfreshAnon).2
          isplitl [Hw]; · iexact Hw
          dsimp only [State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
          isplitl [Hid']; · iexact Hid'
          iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => ?_) $$ Hrest
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
          · cases hdel
          · rename_i hne_id
            have hne_id' : id' ≠ id_r := Ne.symm hne_id
            have hnu' : id' ≠ .unnamed u := by
              rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by rw [State.set_ne _ _ hne_id']; exact hdel
              rw [hfreshAnon] at hg1; cases hg1
            have hbw : w'.isBot = Bool.false → ρ'.lookup? (identToHLLC id') = ρ.lookup? (identToHLLC id') :=
              fun _ => HLLCEnv.lookup?_set_anon_ident_ne hnu' hu
            have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' w' ⊢
                OwnIdEntry L' S ρ uMap bMap fracsEnv loanFracsEnv id' w' :=
              OwnIdEntry.congr_loanMap fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)
            have h2 : OwnIdEntry (GF := GF) L' S ρ uMap bMap fracsEnv loanFracsEnv id' w' ⊢
                OwnIdEntry L' S ρ' uMap bMap fracsEnv loanFracsEnv id' w' :=
              OwnIdEntry.congr_env hbw fun σ _ => (HLLCEnv.lookup?_set_anon_sym u hu σ).symm
            have h3 : OwnIdEntry (GF := GF) L' S ρ' uMap bMap fracsEnv loanFracsEnv id' w' ⊢
                OwnIdEntry L' S ρ' uMap' bMap fracsEnv loanFracsEnv id' w' :=
              OwnIdEntry.congr_uMap fun u' heq => by subst heq; have hu_ne : u' ≠ u := fun h' => hnu' (congrArg Ident.unnamed h'); simp [uMap', hu_ne]
            exact ((h1.trans h2).trans h3).trans (OwnIdEntry.congr_frac (by simp [fracs', hnu'])
              (by simp [loanFracs', hnu']))
        isplitl [Habs]
        · dsimp only [State.set]
          iapply (OwnAbsList.congr_env fun B _ => HLLCEnv.lookup?_set_anon_back u hu B.absId)
          iapply (OwnAbsList.congr_loanMap fun B hB ℓ' hc => hL'_fresh ℓ'
            (.inr ⟨B, hB, hc⟩)) $$ Habs
        · iexact Hpool'
      · iexact Hwp'

-- @@REGION sr-mut END

-- @@REGION sr-shr BEGIN
/-! ### `freshSharedLoan` (Guarded) -/

private theorem val_containsBorrowShrRes_of_findSharedLoan? {z w : Val} {ℓ₀ ℓ : Loan}
    (hf : z.findSharedLoan? ℓ₀ = some w) (hc : w.containsBorrowShrRes ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true := by
  induction z with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hf; exact ih hf
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h0 : z₀.findSharedLoan? ℓ₀ with
    | some w₀ => rw [h0] at hf; cases hf; simp [Val.containsBorrowShrRes, ih₀ h0]
    | none => rw [h0] at hf; simp [Val.containsBorrowShrRes, ih₁ hf]
  | loanShr ℓ' z ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases h' : ℓ' = ℓ₀
    · subst h'; simp at hf; subst hf; exact hc
    · simp [beq_false_of_ne h'] at hf; exact ih hf

private theorem evalVal_congr_fresh_findSharedLoanVal?
    {Ω Ω' : State} {ρ : HLLCEnv} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hu : Ω.UniqueLoanShr)
    (hne_find : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ')
    {w : Val} {hv? : Option HLLC.Val}
    (hc : w.containsBorrowShrRes ℓ = Bool.false) (hev : EvalVal Ω ρ w hv?) :
    EvalVal Ω' ρ w hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ' τ => exact .loanMut ℓ' τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hc
    exact .pair (ih₀ hc.1) (ih₁ hc.2)
  | left τ _ ih => exact .left τ (ih hc)
  | right τ _ ih => exact .right τ (ih hc)
  | borrowMut ℓ' _ ih => exact .borrowMut ℓ' (ih hc)
  | loanShr ℓ' _ ih => exact .loanShr ℓ' (ih hc)
  | @borrowShr ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [Val.containsBorrowShrRes] at hc
    have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
      cases hcw : w_s.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        exfalso
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
          ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
        · exact hfresh (.inl ⟨id, z, hid, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩)
        · exact hfresh (.inr ⟨A, hA, by simp only [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨z, hz_mem, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩⟩)
    exact .borrowShr τ ((hne_find ℓ' hne).trans hfind) (ih hws_not)
  | @borrowRes ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [Val.containsBorrowShrRes] at hc
    have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
      cases hcw : w_s.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        exfalso
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
          ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
        · exact hfresh (.inl ⟨id, z, hid, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩)
        · exact hfresh (.inr ⟨A, hA, by simp only [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨z, hz_mem, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩⟩)
    exact .borrowRes τ ((hne_find ℓ' hne).trans hfind) (ih hws_not)

private theorem hole_absId?_none_of_insideAbs_false :
    ∀ {h : Hole}, h.insideAbs = Bool.false → h.absId? = none
  | .id _, _ => rfl
  | .abs _ _, h => by simp [Hole.insideAbs] at h
  | .step h' _, h => hole_absId?_none_of_insideAbs_false (h := h') h

private theorem state_freshSharedLoan_findSharedLoanVal?
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) (hu_r : Ω_r.UniqueLoanShr)
    (hnotShr : h.insideSharedValue = Bool.false) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some v)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r) :
    Ω_r.findSharedLoanVal? ℓ = some v ∧
      ∀ ℓ', ℓ' ≠ ℓ → Ω_r.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  refine ⟨?_, fun ℓ' hne => ?_⟩
  · have hlook_r := State.lookup_of_update hupd
    have huniq_r : h.UniqueAbsIn Ω_r := by
      unfold Hole.UniqueAbsIn; rw [hole_absId?_none_of_insideAbs_false hnotAbs]; trivial
    exact State.findSharedLoanVal?_of_lookup (hu_r ℓ) hlook_r huniq_r (by simp [Val.findSharedLoan?])
  · exact update_preserves_findSharedLoanVal?_of_find_eq hall hu hnotShr hlook hupd
      (by simp [Val.countLoanShr, hne])
      (by simp [Val.findSharedLoan?, beq_false_of_ne hne.symm])

theorem val_containsLoanShr_of_findSharedLoan? {z w : Val} {ℓ : Loan}
    (hz : z.findSharedLoan? ℓ = some w) : z.containsLoanShr ℓ = Bool.true := by
  induction z with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hz
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hz; simp [Val.containsLoanShr, ih hz]
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hz
    cases h0 : z₀.findSharedLoan? ℓ with
    | some w₀ => rw [h0] at hz; cases hz; simp [Val.containsLoanShr, ih₀ h0]
    | none => rw [h0] at hz; simp [Val.containsLoanShr, ih₁ hz]
  | loanShr ℓ' z ih =>
    simp only [Val.findSharedLoan?] at hz
    by_cases h' : ℓ' = ℓ
    · subst h'; simp [Val.containsLoanShr]
    · simp [beq_false_of_ne h'] at hz; simp [Val.containsLoanShr, ih hz]

private theorem state_freshSharedLoan_containsLoanShr_env
    {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {vh : ValHole} {ℓ ℓ' : Loan}
    (hget : Ω_l.get? id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hvu : v_r.update vh (.loanShr ℓ v) = some v_r') (hne : ℓ' ≠ ℓ) :
    (∃ id' w', (Ω_l.set id_r v_r').get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω_l.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  simp only [State.set_apply] at hg'
  split at hg'
  · cases hg'
    have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hvl hvu (by simp [Val.countLoanShr, hne])
    exact ⟨id_r, v_r, hget, Val.containsLoanShr_iff_countLoanShr_pos.mpr
      (hcnt ▸ Val.containsLoanShr_iff_countLoanShr_pos.mp hc')⟩
  · exact ⟨id', w', hg', hc'⟩

private theorem evalVal_of_canTakeImmBor_match {L : Loan → LLBC.Loan} {S : ShrCtx} {qTargets : FracMap}
    {Ω_l : State} {ρ : HLLCEnv} (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ∀ {v : Val} {u_pl : LLBC.Val} {hu : HLLC.Val},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      ValMatchesLLBC L S ρ v u_pl hu → EvalVal Ω_l ρ v (some hu)
  | .lit l, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .lit l
  | .sym σ τ, _, _, _, _, hm => by rw [← hm.1]; exact .sym σ τ
  | .left v₀ τ₁, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm₀)
  | .right v₁ τ₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₁⟩
    exact .right τ₀ (evalVal_of_canTakeImmBor_match (v := v₁) hagree hcan hqv hm₁)
  | .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (evalVal_of_canTakeImmBor_match hagree hcan.1
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₀)
      (evalVal_of_canTakeImmBor_match hagree hcan.2
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₁)
  | .borrowShr ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | .borrowRes ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm₀)
  | .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm =>
    .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm.2)
  | .bot _, _, _, hcan, _, _ | .loanMut _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [Val.canTakeImmBor] at hcan

private theorem shrTokBag_deposit_fresh_single {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} (ℓ : Loan) {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {u_pl : LLBC.Val} {hu : HLLC.Val} {q : Qp}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_pl, hu)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ') :
    let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
    shrTokBag (GF := GF) L S f_pool ls_pool -∗
      (ℓ_pl ↦shr{q} u_pl) -∗ (ℓ_pl ↦addr a) -∗
      shrTokBag L' S' ((FracMap.single ℓ (ShrFrac.const q)).add f_pool') (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) := by
  intro f_pool'
  iintro Hpool Hshr Haddr
  ihave Hpool₁ := (shrTokBag_clear_single_congr_loanMap ℓ hls hcov hL_ne) $$ Hpool
  ihave Hpool₂ : shrTokBag (GF := GF) L' S' f_pool' ls_pool $$ [Hpool₁]
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ his => by
      have hne : ℓ' ≠ ℓ := by rintro rfl; simp at his
      exact (hS_ne ℓ' hne).symm) $$ Hpool₁
  ihave Hopt : optShrTok (GF := GF) L' S' ℓ (some (ShrFrac.const q)) $$ [Hshr Haddr]
  · dsimp only [optShrTok]; iexists a, u_pl, hu
    isplitl []
    · ipureintro; exact hS_ℓ
    · rw [hL_ℓ]
      isplitl [Hshr]
      · iapply (shrLoanTokFrac_const_equiv ℓ_pl q u_pl).mpr; iexact Hshr
      · iexact Haddr
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' his =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ; subst he; simp [f_pool'] at his; simp [f_pool', he] at his; exact his)
  iapply (shrTokBag_deposit_single L' S' ℓ (ShrFrac.const q) hls hcov') $$ [Hopt Hpool₂]
  iframe Hopt Hpool₂

theorem stateRel_freshSharedLoan_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {h : Hole} {v : Val} {ℓ : Loan}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l) (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false)
    (haddr : holeHasLLBCAddr h = Bool.true) :
    ⊢@{IProp GF}
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ := by
  cases hr_eq : h.root with
  | abs _ _ =>
    have hin : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
    rw [hin] at hnotInAbs; cases hnotInAbs
  | id id_r =>
    have hlook' := hlook
    rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
    change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some v at hlook'
    cases hg_eq : Ω_l.get? id_r with
    | none => rw [hg_eq] at hlook'; cases hlook'
    | some v_r =>
      rw [hg_eq] at hlook'
      change v_r.lookup (holeToValHole h) = some v at hlook'
      have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by rw [hr_eq]; exact hg_eq
      obtain ⟨v_r', hvu, hupd₁⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
      have hupd_eq : Ω_r = Ω_l.set id_r v_r' := by
        rw [hr_eq] at hupd₁; change some (Ω_l.set id_r v_r') = some Ω_r at hupd₁; cases hupd₁; rfl
      have hwf' : ReorgWF Ω_r ρ :=
        ReorgWF.preserves_freshSharedLoan hwf hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
          hnotInShr hnotInAbs haddr
      have hnot_ℓ_root : v_r.containsLoan ℓ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_root
      have hnot_ℓ_v : v.containsLoan ℓ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook
      have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
        cases hcb : v.containsBorrowShrRes ℓ with
        | false => rfl
        | true => exact False.elim (by have := valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact hcb); rw [hnot_ℓ_v] at this; cases this)
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        simpa [holeToValHole_insideSharedValue] using hnotInShr
      have hno_br_st : ¬ Ω_l.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfreshLoan
      have hno_ls_env : ¬ ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true :=
        fun ⟨id, w, hg, hc⟩ => hfreshLoan (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩)
      unfold OwnStateFrameAt
      iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩
      icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes hno_br_st) $$ Hst with
        ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
      icases (OwnStateWith.loanFracs_none_of_not_env_containsLoanShr hno_ls_env) $$ Hst with
        ⟨Hst, ⟨%hfl_ℓ, _⟩⟩
      unfold OwnStateWith
      icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
        %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
      icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hopt, Hvf_r⟩
      obtain ⟨loc, hloc_is, hha_llbc⟩ := holeHasLLBCAddr_spec haddr hr_eq hlook'
        (by cases id_r <;> simp [hvar_ok]) hno_r
      have hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hcb => by
        cases hq_eq : qTargets ℓ' with
        | none => rfl
        | some q =>
          exact absurd (hwf.envBorrowsHaveLoan id_r v_r ℓ' hg_eq (containsBorrowShrRes_of_val_lookup hlook' hcb))
            (hqt ℓ' q hq_eq).2.1
      icases OwnValLoanFrac.lookup_update_acc hlook' hvh_ns $$ Hvf_r with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb, %hfl, _⟩, Hvf_u, Hclose⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_u with
        ⟨Hvf_u, %hm_v⟩
      have hev_v : EvalVal Ω_l ρ v (some hu) := evalVal_of_canTakeImmBor_match hagree hcan hq_v hm_v
      ihave Hres_b := Hclose $$ %L %S %ρ %v %u_llbc %hu %fb_u %fl_u %v_r [] Hvf_u
      · ipureintro; exact ⟨Val.update_self_of_lookup hlook', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      icases Hres_b with ⟨%v_llbc₀, %hv_r₀, ⟨%hupd_llbc₀, %hupd_hv₀⟩, Hvf_r0⟩
      rw [llbcVal_update_self_of_lookup hvl_llbc] at hupd_llbc₀; cases hupd_llbc₀
      rw [hllcValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hupd_hv₀; cases hupd_hv₀
      rw [← hfb, ← hfl]
      have Hpt_eq : optPointsToLoc (GF := GF) (idRtLoc? uMap bMap id_r) v_llbc = (loc ↦llbc v_llbc) := by
        rw [hloc_is]; rfl
      ihave Hpt : loc ↦llbc v_llbc $$ [Hopt]
      · rw [← Hpt_eq]; iexact Hopt
      imod (llbcInv_pin_holeAddr hsub hvl_llbc hha_llbc) $$ Hinv with ⟨%a, Ha⟩
      have hns_llbc := toLLBCValHole_insideSharedValue_of_insideShared hnotInShr
      imod (LLBC.Iris.llbcInv_create_shr_loan hsub hvl_llbc hns_llbc) $$ Hinv Ha Hpt with
        ⟨%ℓ_pl, %v_llbc', %hupd_llbc, Hpt', #Haddr_tok, Hshr_tok⟩
      icases (OwnValLoanFrac.create_top_loanShr_at_hole (ℓ_new := ℓ) hlook' hvu hvh_ns hvl_llbc hupd_llbc
          hnot_ℓ_root) $$ Haddr_tok Hshr_tok Hvf_r0 with ⟨%δ, %hu', %hhl', Hcarved, Hvf_r'⟩
      rw [hvl_hv] at hhl'; cases hhl'
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_llbc.stripShrLoans, hu))
      let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
      let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
      let ls_pool' : List Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
      let loanFracsEnv' : Ident → FracMap := fun id' =>
        if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
      have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
      have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
      have hS_ℓ : S' ℓ = some (u_llbc.stripShrLoans, hu) := ShrCtx.put_self S ℓ _
      have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
      ihave Hpool' := (shrTokBag_deposit_fresh_single (a := a) ℓ hls hcov hL_ℓ hL_ne hS_ℓ hS_ne) $$
        Hpool Hcarved Haddr_tok
      have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc =>
        hL_ne ℓ' (fun he => hfreshLoan (he ▸ hc))
      have hS'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc =>
        hS_ne ℓ' (fun he => hfreshLoan (he ▸ hc))
      ihave Hvf_r'' : OwnValLoanFrac (GF := GF) L' S' ρ (fracsEnv id_r) (loanFracsEnv' id_r) v_r' v_llbc' hv_r
        $$ [Hvf_r']
      · simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hvf_r'
      ihave Hid' : OwnIdEntry (GF := GF) L' S' ρ uMap bMap fracsEnv loanFracsEnv' id_r v_r' $$ [Hpt' Hvf_r'']
      · iapply (OwnIdEntry.mk_some_loc hloc_is
          (fun hnb => hρ_r (val_isBot_eq_of_update hlook' hvu
            (by cases hv_e : v <;> simp_all [Val.canTakeImmBor, Val.isBot]) ▸ hnb))) $$ Hpt' Hvf_r''
      have hq_ℓ : qTargets ℓ = none := by
        cases hq : qTargets ℓ with
        | none => rfl
        | some q => exact False.elim (hno_br_st (hqt ℓ q hq).1)
      have hfind_st := state_freshSharedLoan_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr
        hwf'.uniqueLoanShr hnotInShr hnotInAbs hlook hupd
      have hfold_eq : foldEnvFrac Ω_r.env fracsEnv = foldEnvFrac Ω_l.env fracsEnv := by
        rw [hupd_eq]; dsimp only [State.set]
        have hfe := foldEnvFrac_set_of_some fracsEnv (fracsEnv id_r) hg_eq (w := v_r')
        rw [show (fun id' => if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id') = fracsEnv from
          funext fun id' => by by_cases he : id' = id_r <;> simp [he]] at hfe
        exact hfe.trans (foldEnvFrac_delete fracsEnv hg_eq).symm
      have hfl_eq : foldEnvFrac Ω_r.env loanFracsEnv' =
          FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω_l.env loanFracsEnv) := by
        rw [hupd_eq]; dsimp only [State.set]
        have hfe := foldEnvFrac_set_of_some loanFracsEnv (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r))
          hg_eq (w := v_r')
        simp only [loanFracsEnv']
        rw [hfe, foldEnvFrac_delete loanFracsEnv hg_eq, FracMap.add_assoc]
      have h_abs_eq : Ω_r.abs = Ω_l.abs := by rw [hupd_eq]; rfl
      have hft_ℓ : f_pool''.add ((foldEnvFrac Ω_r.env fracsEnv).add (foldAbsFrac Ω_r.abs fracsOut)) ℓ =
          some (ShrFrac.const δ) := by
        dsimp only [FracMap.add, f_pool'']
        rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ]
        simp [f_pool', FracMap.single, optQpAdd]
      have hfl_ℓ' : foldEnvFrac Ω_r.env loanFracsEnv' ℓ = some (ShrFrac.const δ) := by
        rw [hfl_eq]; dsimp only [FracMap.add]; rw [hfl_ℓ]; simp [FracMap.single, optQpAdd]
      have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
          f_pool''.add ((foldEnvFrac Ω_r.env fracsEnv).add (foldAbsFrac Ω_r.abs fracsOut)) ℓ' =
          f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := fun ℓ' hne => by
        dsimp only [FracMap.add, f_pool'']
        rw [hfold_eq, h_abs_eq]
        simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, f_pool']
        cases f_pool ℓ' <;> simp [optQpAdd]
      have hfl_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω_r.env loanFracsEnv' ℓ' = foldEnvFrac Ω_l.env loanFracsEnv ℓ' :=
        fun ℓ' hne => by
          rw [hfl_eq]; dsimp only [FracMap.add]
          simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          cases foldEnvFrac Ω_l.env loanFracsEnv ℓ' <;> simp [optQpAdd]
      have hcs_env := fun (ℓ' : Loan) (hne : ℓ' ≠ ℓ) =>
        state_freshSharedLoan_containsLoanShr_env (ℓ' := ℓ') hg_eq hlook' hvu hne
      have hcl_r_imp : ∀ ℓ', ℓ' ≠ ℓ → Ω_r.containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := fun ℓ' hne hcl' =>
        hcl'.elim (fun hex => .inl (hcs_env ℓ' hne (hupd_eq ▸ hex))) (fun hex => .inr (by rwa [← h_abs_eq]))
      have hclm_r_imp : ∀ ℓ', Ω_r.containsLoanMut ℓ' → Ω_l.containsLoanMut ℓ' := fun ℓ' hc => by
        rw [hupd_eq] at hc
        rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
        · by_cases hid : id₀ = id_r
          · subst hid; rw [State.set_self] at hg₀; cases hg₀
            refine .inl ⟨id₀, v_r, hg_eq, ?_⟩
            rw [← val_containsLoanMut_of_update hlook' hvu rfl]; exact hcz
          · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid] at hg₀, hcz⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hcl_r_mono : ∀ ℓ', ℓ' ≠ ℓ → Ω_l.containsLoan ℓ' → Ω_r.containsLoan ℓ' := fun ℓ' hne hc => by
        rw [hupd_eq]
        rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
        · by_cases hid : id₀ = id_r
          · subst hid; rw [hg_eq] at hg₀; cases hg₀
            refine .inl ⟨id₀, v_r', State.set_self _ _ _, ?_⟩
            rw [val_containsLoan_of_update hlook' hvu (by simp [Val.containsLoan, beq_false_of_ne hne])]
            exact hcz
          · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid], hcz⟩
        · exact .inr ⟨B, hB, hcB⟩
      imodintro
      isplitl []
      · ipureintro; exact hwf'
      iexists L', S', uMap, fracsEnv, loanFracsEnv', fracsReq, fracsOut, f_pool'', ls_pool'
      isplitl []
      · ipureintro
        refine ⟨hnoTmp, by rw [h_abs_eq]; exact hnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls]
        · intro ℓ' hs
          by_cases he : ℓ' = ℓ
          · subst he; dsimp only [ls_pool']; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
          · dsimp only [f_pool'', FracMap.add, FracMap.single] at hs
            simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, f_pool'] at hs
            have hm' : ℓ' ∈ ls_pool := hcov ℓ' (by cases hf : f_pool ℓ' <;> simp [hf, optQpAdd] at hs <;> simp)
            dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hm']
        · intro ℓ' hcl'
          by_cases he : ℓ' = ℓ
          · subst he
            simp only [f_pool'', f_pool', FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte,
              optQpAdd, ← PosFrac.const_toShrFrac]
            exact optFracIsPos_some_toShrFrac (PosFrac.const δ)
          · have hps := hpool_res ℓ' (hcl_r_imp ℓ' he hcl')
            simpa [f_pool'', f_pool', he, FracMap.single, optQpAdd] using hps
        · intro ℓ' hex
          by_cases he : ℓ' = ℓ
          · subst he; rw [hft_ℓ, hfl_ℓ']
          · rw [hft_ne ℓ' he, hfl_ne ℓ' he]; exact hshr_e ℓ' (hcs_env ℓ' he (hupd_eq ▸ hex))
        · intro ℓ' B hB hc'
          rw [h_abs_eq] at hB
          have hne : ℓ' ≠ ℓ := fun he => by
            subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
          rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
        · intro ℓ' q hq
          have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
          rw [hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
          refine ⟨?_, fun hc => hnoc (hcl_r_imp ℓ' hne hc), hft⟩
          rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · rw [hupd_eq]; by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              exact .inl ⟨id₀, v_r', State.set_self _ _ _,
                val_containsBorrowShrRes_of_update_imp hlook' hvu (fun hc => by simp [Val.containsBorrowShrRes, hc]) hcz⟩
            · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid], hcz⟩
          · exact .inr ⟨B, by rwa [h_abs_eq], hcB⟩
        · intro ℓ' hs
          by_cases he : ℓ' = ℓ
          · subst he; simp [S', ShrCtx.put_self]
          · rw [hft_ne ℓ' he] at hs; rw [hS_ne ℓ' he]; exact hS ℓ' hs
        · intro ℓ' v_shr hf
          by_cases he : ℓ' = ℓ
          · subst he; rw [hfind_st.1] at hf; cases hf
            refine ⟨u_llbc.stripShrLoans, hu, hS_ℓ, LLBC.Val.hasNoLoanShr_stripShrLoans _, ?_⟩
            exact (hm_v.congr_loanMap fun ℓ₀ hc =>
              (hL_ne ℓ₀ fun he0 => by subst he0; rw [hnot_ℓ_v] at hc; cases hc).symm).congr_shrCtx fun ℓ₀ hc =>
              (hS_ne ℓ₀ fun he0 => by subst he0; rw [hnot_ℓ_v] at hc; cases hc).symm
          · rw [hfind_st.2 ℓ' he] at hf
            obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf
            refine ⟨u_pl, hv_s, (hS_ne ℓ' he).trans hs0, hns0, ?_⟩
            exact (hvm0.congr_loanMap fun ℓ₀ hc =>
              (hL'_fresh ℓ₀ (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hf hc)).symm).congr_shrCtx
              fun ℓ₀ hc =>
              (hS'_fresh ℓ₀ (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hf hc)).symm
        · intro ℓ' u_pl hv_s hq hs
          by_cases he : ℓ' = ℓ
          · subst he; rw [hS_ℓ] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨v, hfind_st.1, evalVal_congr_fresh_findSharedLoanVal? hfreshLoan hwf.uniqueLoanShr
              hfind_st.2 hnot_br_v hev_v⟩
          · rw [hS_ne ℓ' he] at hs
            obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
            have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
              cases hcb : w_s.containsBorrowShrRes ℓ with
              | false => rfl
              | true =>
                exfalso
                rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hfw with
                  ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
                · exact hfreshLoan (.inl ⟨id', z', hg', valContainsLoan_of_containsBorrowShrRes
                    (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz' hcb)⟩)
                · exact hfreshLoan (.inr ⟨B, hB, by
                    simp only [RegionAbs.containsLoan, List.any_eq_true]
                    exact ⟨z', hz_mem, valContainsLoan_of_containsBorrowShrRes
                      (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz' hcb)⟩⟩)
            exact ⟨w_s, (hfind_st.2 ℓ' he).trans hfw,
              evalVal_congr_fresh_findSharedLoanVal? hfreshLoan hwf.uniqueLoanShr hfind_st.2 hws_not hew⟩
        · intro ℓ' ℓ_pl' hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
          have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hcl)
          exact ⟨hcl_r_mono ℓ' hne hcl, fun hc => hnshr (hcl_r_imp ℓ' hne hc),
            fun hc => hnmut (hclm_r_imp ℓ' hc), by rw [hL_ne ℓ' hne]; exact hLeq⟩
        · intro ℓ' us hs
          obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
          have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
          exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩
      isplitl []; · iexact Hinv
      isplitl [Hid' Hrest]
      · rw [hupd_eq]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
        isplitl [Hid']; · iexact Hid'
        iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => ?_) $$ Hrest
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
        · cases hdel
        · rename_i hne_id
          have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
          exact ((OwnIdEntry.congr_loanMap (fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩))).trans
            (OwnIdEntry.congr_shrCtx fun ℓ' hc => hS'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩))).trans
            (OwnIdEntry.congr_frac rfl (by simp [loanFracsEnv', hne']))
      isplitl [Habs]
      · rw [h_abs_eq]
        iapply (OwnAbsList.congr_shrCtx fun B hB ℓ' hc => hS'_fresh ℓ' (.inr ⟨B, hB, hc⟩))
        iapply (OwnAbsList.congr_loanMap fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩)) $$ Habs
      · iexact Hpool'

/-! ### `freshSharedBorrow` -/

private theorem evalVal_sym_of_stripLoans {Ω : State} {ρ : HLLCEnv} {σ : SymId} {τ : Ty}
    {hv : HLLC.Val} :
    ∀ {v : Val}, v.stripLoans = .sym σ τ → EvalVal Ω ρ v (some hv) →
      ρ.lookup? (symVar σ) = some hv := by
  intro v hst hev
  induction v with
  | sym σ' τ' => cases hst; exact (EvalVal.det hev (.sym σ τ)).symm
  | loanShr ℓ' w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_borrowMut_sym_of_stripLoans {Ω : State} {ρ : HLLCEnv}
    {ℓ' : Loan} {σ : SymId} {τ : Ty} {hv : HLLC.Val} :
    ∀ {v : Val}, v.stripLoans = .borrowMut ℓ' (.sym σ τ) → EvalVal Ω ρ v (some hv) →
      ρ.lookup? (symVar σ) = some hv := by
  intro v hst hev
  induction v with
  | borrowMut ℓ₀ w =>
    simp only [Val.stripLoans, Val.borrowMut.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact (EvalVal.det hev (.borrowMut ℓ₀ (.sym σ τ))).symm
  | loanShr ℓ₀ w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | sym _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [Val.stripLoans] at hst

theorem freshSharedBorrow_wp_prep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {Ω_l : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val}
    {u_pl : LLBC.Val} {hv_s : HLLC.Val} {e_v : HLLC.Expr}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hev_v : EvalVal Ω_l ρ v (some hv_s)) (hs : S ℓ = some (u_pl, hv_s)) :
    ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id w) ⊢
      ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id w) ∗
      ⌜∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wp E prog (e_v.substMany ρ) Φ = iprop(|={E}=> Φ (HLLC.Iris.RtVal.val hv_s))⌝ := by
  cases he with
  | noneHole _ htr =>
    iintro Henv; isplitl [Henv]; · iexact Henv
    ipureintro; intro Φ; exact wp_substMany_translateVal htr hev_v Φ
  | someHole hsome =>
    by_cases hsym_or : (∃ σ τ, v.stripLoans = .sym σ τ) ∨ (∃ ℓ' σ τ, v.stripLoans = .borrowMut ℓ' (.sym σ τ))
    · iintro Henv; isplitl [Henv]; · iexact Henv
      ipureintro; intro Φ
      refine wp_substMany_holeToExprStateHLLC hsome
        (fun σ τ hst => by
          rw [hlook] at hst; simp only [Option.map, Val.stripLoans, Option.some.injEq] at hst
          exact evalVal_sym_of_stripLoans hst hev_v)
        (fun ℓ' σ τ hst => by
          rw [hlook] at hst; simp only [Option.map, Val.stripLoans, Option.some.injEq] at hst
          exact evalVal_borrowMut_sym_of_stripLoans hst hev_v)
        (fun hs1 hs2 => by
          exfalso
          rcases hsym_or with ⟨σ, τ, hs⟩ | ⟨ℓ', σ, τ, hs⟩
          · exact hs1 σ τ (by rw [hlook]; simp [Option.map, Val.stripLoans, hs])
          · exact hs2 ℓ' σ τ (by rw [hlook]; simp [Option.map, Val.stripLoans, hs])) Φ
    · have hna : h.insideAbs = Bool.false := by
        unfold holeToExprStateHLLC at hsome
        rw [hlook] at hsome; dsimp only [Option.map, Val.stripLoans] at hsome
        cases hst : v.stripLoans with
        | sym σ τ => exact absurd (.inl ⟨σ, τ, hst⟩) hsym_or
        | borrowMut ℓ' w =>
          cases w with
          | sym σ τ => exact absurd (.inr ⟨ℓ', σ, τ, hst⟩) hsym_or
          | _ => rw [hst] at hsome; exact holeToExprHLLC_insideAbs_false hsome
        | bot _ | loanMut _ _ => rw [hst] at hsome; cases hsome
        | lit _ | left _ _ | right _ _ | pair _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          rw [hst] at hsome; exact holeToExprHLLC_insideAbs_false hsome
      cases hr_eq : h.root with
      | abs _ _ =>
        have hin : h.insideAbs = Bool.true := by
          rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
        rw [hin] at hna; cases hna
      | id id_r =>
        have hlook' := hlook
        rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
        change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some (.loanShr ℓ v) at hlook'
        cases hg_eq : Ω_l.get? id_r with
        | none => rw [hg_eq] at hlook'; cases hlook'
        | some v_r =>
          rw [hg_eq] at hlook'
          change v_r.lookup (holeToValHole h) = some (.loanShr ℓ v) at hlook'
          have hno_shr : valHasNoBorrowMutAndLoans v_r = Bool.false :=
            valHasNoBorrowMutAndLoans_lookup_false hlook' rfl
          have hnb_r : v_r.isBot = Bool.false := by
            cases hvb : v_r.isBot with
            | false => rfl
            | true => cases v_r <;> simp_all [Val.isBot, valHasNoBorrowMutAndLoans]
          iintro Henv
          icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
          icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar, %hno, %hρ_r⟩, Hpt, Hvf_r⟩
          icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_r with
            ⟨Hvf_r, %hm_r⟩
          obtain ⟨u_sub, hu, _, hvl_hv, hm_u⟩ := ValMatchesLLBC.lookup hlook' hm_r
          have hu_eq : hu = hv_s := by
            have hSℓ : S ℓ = some (u_sub, hu) := hm_u.1
            rw [hs] at hSℓ; cases hSℓ; rfl
          subst hu_eq
          isplitl [Hpt Hvf_r Hrest]
          · iapply (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).2
            isplitl [Hpt Hvf_r]
            · iapply (OwnIdEntry_equiv id_r v_r).mpr
              iexists v_llbc, hv_r
              isplitl []; · ipureintro; exact ⟨hvar, hno, hρ_r⟩
              iframe Hpt Hvf_r
            · iexact Hrest
          · ipureintro; intro Φ
            refine wp_substMany_holeToExprStateHLLC hsome
              (fun σ τ hst => by
                rw [hlook] at hst; simp only [Option.map, Val.stripLoans, Option.some.injEq] at hst
                exact evalVal_sym_of_stripLoans hst hev_v)
              (fun ℓ' σ τ hst => by
                rw [hlook] at hst; simp only [Option.map, Val.stripLoans, Option.some.injEq] at hst
                exact evalVal_borrowMut_sym_of_stripLoans hst hev_v)
              (fun _ _ => evalHolePrev?_of_hllcValLookup? hna hr_eq (hρ_r hnb_r) hvl_hv) Φ

private theorem ownValLoanFrac_of_optShrTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {ℓ₀ : Loan} (τ₀ : Ty) {q₀ : PosFrac} {hv : HLLC.Val}
    (hS : ∃ u_pl, S ℓ₀ = some (u_pl, hv)) :
    optShrTok (GF := GF) L S ℓ₀ (some q₀.toShrFrac) ⊢
      OwnValLoanFrac L S ρ (FracMap.single ℓ₀ q₀.toShrFrac) FracMap.empty (.borrowShr ℓ₀ τ₀)
        (LLBC.Val.borrowShr (L ℓ₀)) hv := by
  obtain ⟨u_pl, hS_eq⟩ := hS
  unfold optShrTok OwnValLoanFrac
  iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
  have heq : u' = u_pl ∧ hv' = hv := by rw [hS_eq] at hS'; cases hS'; exact ⟨rfl, rfl⟩
  rcases heq with ⟨rfl, rfl⟩
  iexists q₀, a_pl, u', hv'
  isplitl []; · ipureintro; exact ⟨rfl, hS_eq, rfl, rfl, rfl⟩
  · iframe Hshr Haddr

theorem stateRel_freshSharedBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
    {k_r e_v : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = none) (he : HoleOrValToExprHLLC Ω_l h v e_v)
    (hty : EqUpToRegions v.ty τ) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((HLLC.Expr.letIn (anonVar u) e_v k_r).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ) hlook
    (hwf.wf.allUniqueAbs.uniqueAbsIn h)
  have hcs_ℓ : Ω_l.containsLoanShr ℓ := by
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hfind_v with
      ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
    · exact .inl ⟨id', z', hg', val_containsLoanShr_of_findSharedLoan? hz'⟩
    · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hz_mem, val_containsLoanShr_of_findSharedLoan? hz'⟩⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
    %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  have hf_pool := hpool_res ℓ hcs_ℓ
  obtain ⟨q₀, hfq⟩ := optFracIsPos_iff.mp hf_pool
  have htot_ℓ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ).isSome = Bool.true := by
    dsimp only [FracMap.add]; rw [hfq]
    exact (by intro y; cases y <;> rfl : ∀ y, (optQpAdd (some q₀.toShrFrac) y).isSome = Bool.true) _
  have hS_ℓ := hS ℓ htot_ℓ
  cases hS_eq : S ℓ with
  | none => rw [hS_eq] at hS_ℓ; cases hS_ℓ
  | some p =>
  obtain ⟨u_pl, hv_s⟩ := p
  have hqt_ℓ : qTargets ℓ = none := by
    cases hqt_eq : qTargets ℓ with
    | none => rfl
    | some q₁ => exact False.elim ((hqt ℓ q₁ hqt_eq).2.1 hcs_ℓ)
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ u_pl hv_s hqt_ℓ hS_eq
  have hev_v : EvalVal Ω_l ρ v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  icases (freshSharedBorrow_wp_prep (E := E) (prog := prog_hllc) hlook he hev_v hS_eq) $$ Henv with
    ⟨Henv, %Hwp_ev⟩
  let ρ' := ρ.set (anonVar u) hv_s
  have hρ_sym : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ => by
    simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm]
  have hwf' := hwf.preserves_freshSharedBorrow (ρ' := ρ') hlook hfreshAnon he hty hρ_sym
  have hnoTmp' : ρ'.NoTmpVars := HLLCEnv.noTmpVars_set hnoTmp (anonVar_ne_tmpVar u) hv_s
  ihave Hwp' : HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ $$ [Hwp]
  · rw [wp_substMany_letIn_bind, Hwp_ev _, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]; iexact Hwp
  ihave Hst0 : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool]
  · unfold OwnStateWith
    isplitl []
    · ipureintro
      exact ⟨hnoTmp, hnd, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
    iframe Hinv Henv Habs Hpool
  ihave Hst1 : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ' $$ [Hst0]
  · iapply (OwnStateWith.congr_env hnoTmp' (fun σ _ => hρ_sym σ) (fun id' w' hg' _ => by
      have hne : id' ≠ .unnamed u := by rintro rfl; rw [hfreshAnon] at hg'; cases hg'
      have hnv : identToHLLC id' ≠ anonVar u := fun hc => hne (identToHLLC_inj.mp hc)
      simp [ρ', HLLCEnv.lookup?_set, hnv])
      (fun A _ => by simp [ρ', HLLCEnv.lookup?_set, (anonVar_ne_backVar u A.absId).symm]))
    iexact Hst0
  clear hval hagree
  unfold OwnStateWith
  icases Hst1 with ⟨⟨_, _, _, _, _, _, _, _, _, %hval, %hagree, _, _⟩, _, Henv, Habs, Hpool⟩
  have hmem : ℓ ∈ ls_pool := hcov ℓ hf_pool.isSome
  icases (shrTokBag_extract_single L S hfq hmem hls).mp $$ Hpool with ⟨Htok, Hmid⟩
  have hsplit_eq : some q₀.toShrFrac = optQpAdd (some q₀.half.toShrFrac) (some q₀.half.toShrFrac) := by
    have hhalf : ShrFrac.half q₀.toShrFrac = q₀.half.toShrFrac := Subtype.ext rfl
    rw [← hhalf]
    exact (optQpAdd_half_self (some q₀.toShrFrac)).symm
  rw [hsplit_eq]
  icases (optShrTok_split L S ℓ (some q₀.half.toShrFrac) (some q₀.half.toShrFrac)).mp $$ Htok with ⟨H₁, H₂⟩
  let f_mid : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  let f_pool' := FracMap.add (FracMap.single ℓ q₀.half.toShrFrac) f_mid
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then none else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then FracMap.single ℓ q₀.half.toShrFrac else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then FracMap.empty else loanFracsEnv id'
  have hne_of_get : ∀ id' w', Ω_l.env.get? id' = some w' → id' ≠ .unnamed u := fun id' w' hg he => by
    subst he; change Ω_l (.unnamed u) = some _ at hg; rw [hfreshAnon] at hg; cases hg
  have hadd_half : FracMap.add f_pool' (FracMap.single ℓ q₀.half.toShrFrac) = f_pool := by
    funext ℓ'; by_cases hl : ℓ' = ℓ
    · subst hl; simp only [f_pool', f_mid, FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte, hfq]
      rw [optQpAdd_none_right]
      have hhalf : ShrFrac.half q₀.toShrFrac = q₀.half.toShrFrac := Subtype.ext rfl
      rw [← hhalf]
      exact optQpAdd_half_self (some q₀.toShrFrac)
    · simp [f_pool', f_mid, hl, FracMap.add_apply, FracMap.single]
  have hpe_eq : FracMap.add f_pool' (foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env fracsEnv') =
      FracMap.add f_pool (foldEnvFrac Ω_l.env fracsEnv) := by
    change FracMap.add f_pool'
      (foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω_l.env (.unnamed u) (.borrowShr ℓ τ))
        fracsEnv') = _
    rw [foldEnvFrac_insert fracsEnv' hfreshAnon]; simp only [fracsEnv', beq_self_eq_true, ↓reduceIte]
    have hcon : foldEnvFrac Ω_l.env fracsEnv' = foldEnvFrac Ω_l.env fracsEnv :=
      foldEnvFrac_congr fun id' w' hg => by simp [fracsEnv', hne_of_get id' w' hg]
    rw [hcon, ← FracMap.add_assoc, hadd_half]
  have hft_eq : FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env
      fracsEnv') (foldAbsFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) := by
    change f_pool'.add ((foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env fracsEnv').add
      (foldAbsFrac Ω_l.abs fracsOut)) = _
    rw [← FracMap.add_assoc, hpe_eq, FracMap.add_assoc]
  have hfl_eq : foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env loanFracsEnv' =
      foldEnvFrac Ω_l.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω_l.env (.unnamed u) (.borrowShr ℓ τ))
      loanFracsEnv' = _
    rw [foldEnvFrac_insert loanFracsEnv' hfreshAnon]
    simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
    exact foldEnvFrac_congr fun id' w' hg => by simp [hne_of_get id' w' hg]
  have hisSome : ∀ ℓ', (f_pool' ℓ').isSome = (f_pool ℓ').isSome := fun ℓ' => by
    by_cases hl : ℓ' = ℓ
    · subst hl; simp [f_pool', f_mid, hfq, FracMap.add_apply, FracMap.single, optQpAdd]
    · simp [f_pool', f_mid, hl, FracMap.add_apply, FracMap.single]
  have hisPos : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ') := fun ℓ' h => by
    by_cases hl : ℓ' = ℓ
    · subst hl; simp only [f_pool', f_mid, FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte,
        optQpAdd]
      exact optFracIsPos_some_toShrFrac q₀.half
    · simpa [f_pool', f_mid, hl, FracMap.add_apply, FracMap.single] using h
  ihave Hbag' : shrTokBag (GF := GF) L S f_pool' ls_pool $$ [H₁ Hmid]
  · ihave Hdep : shrTokBag (GF := GF) L S ((FracMap.single ℓ q₀.half.toShrFrac).add f_mid)
        (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) $$ [H₁ Hmid]
    · iapply (shrTokBag_deposit_single (GF := GF) L S (f := f_mid) ℓ q₀.half.toShrFrac hls fun ℓ' hs => by
        by_cases hl : ℓ' = ℓ
        · subst hl; exact hmem
        · refine hcov ℓ' ?_; simpa [f_mid, hl] using hs)
      isplitl [H₁]; · iexact H₁
      · iexact Hmid
    · simp only [hmem, ↓reduceIte]; iexact Hdep
  have hfind_eq : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).findSharedLoanVal? ℓ' =
      Ω_l.findSharedLoanVal? ℓ' :=
    fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hwf.uniqueLoanShr ℓ')
      (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl
  have hcl_imp : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoanShr ℓ' →
      Ω_l.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, w, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hclm_imp : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoanMut ℓ' →
      Ω_l.containsLoanMut ℓ' := by
    rintro ℓ' (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanMut] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, w, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' → (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoan ℓ' := by
    rintro ℓ' (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · have hid : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hg; cases hg
      exact .inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  imodintro
  iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L, S, uMap', fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool', ls_pool
    isplitl []
    · ipureintro
      refine ⟨hnoTmp', hnd, hls, fun ℓ' hs => hcov ℓ' (hisSome ℓ' ▸ hs),
        fun ℓ' hc => hisPos ℓ' (hpool_res ℓ' (hcl_imp ℓ' hc)),
        fun ℓ' hex => ?_, fun ℓ' B hB hcB => ?_, fun ℓ' q hq => ?_, fun ℓ' hs => ?_,
        fun ℓ' v_shr hf => hval ℓ' v_shr ((hfind_eq ℓ').symm.trans hf),
        hagree.congr_state (fun ℓ' _ _ => hfind_eq ℓ') (fun ℓ' _ => hfind_eq ℓ'),
        fun ℓ' ℓ_pl hLe => ?_, hS_ext⟩
      · rw [hft_eq, hfl_eq]; apply hshr_e; rcases hex with ⟨id, w, hg, hcw⟩
        by_cases hid : id = .unnamed u
        · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
        · rw [State.set_ne _ _ hid] at hg; exact ⟨id, w, hg, hcw⟩
      · rw [hft_eq]; exact hshr_a ℓ' B hB hcB
      · obtain ⟨hbor, hnoc, hft_q⟩ := hqt ℓ' q hq
        refine ⟨?_, fun hc => hnoc (hcl_imp ℓ' hc), by rw [hft_eq]; exact hft_q⟩
        rcases hbor with ⟨id, w, hg, hcb⟩ | ⟨B, hB, hcb⟩
        · have hid : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hg; cases hg
          exact .inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcb⟩
        · exact .inr ⟨B, hB, hcb⟩
      · rw [hft_eq] at hs; exact hS ℓ' hs
      · obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hcl_imp ℓ' hc), fun hc => hnmut (hclm_imp ℓ' hc), hLeq⟩
    isplitl []; · iexact Hinv
    dsimp only [State.set]
    isplitl [Henv H₂]
    · iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfreshAnon).2
      isplitl [H₂]
      · dsimp only [OwnIdEntry, OwnAnonEntry]
        have hu'_none : uMap' u = none := by simp [uMap']
        have hfrac_eq : fracsEnv' (.unnamed u) = FracMap.single ℓ q₀.half.toShrFrac := by simp [fracsEnv']
        have hlfrac_eq : loanFracsEnv' (.unnamed u) = FracMap.empty := by simp [loanFracsEnv']
        rw [hu'_none, hfrac_eq, hlfrac_eq]
        iexists LLBC.Val.borrowShr (L ℓ), hv_s
        isplitl []; · ipureintro; exact ⟨rfl, fun _ => by simp [ρ', HLLCEnv.lookup?_set]⟩
        · iapply (ownValLoanFrac_of_optShrTok τ ⟨u_pl, hS_eq⟩) $$ H₂
      · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hget' => ?_) $$ Henv
        have hne' : id' ≠ .unnamed u := hne_of_get id' u' hget'
        exact ((OwnIdEntry.congr_uMap (uMap' := uMap') fun u0 heq => by
            subst heq; simp [uMap', mt (fun (he : u0 = u) => congrArg Ident.unnamed he) hne']).trans
          (OwnIdEntry.congr_frac (by simp [fracsEnv', hne']) (by simp [loanFracsEnv', hne'])))
    · iframe Habs Hbag'
  · iexact Hwp'

-- @@REGION sr-shr END

-- @@REGION sr-merge BEGIN
private theorem MergeAbs.slot_decomp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∃ canc lm₀_rem bm₁_rem : List (Loan × Ty),
      (regionAbsLoanMutTys A₀).Perm (canc ++ lm₀_rem) ∧
      (regionAbsLoanMutTys A).Perm (lm₀_rem ++ regionAbsLoanMutTys A₁) ∧
      (regionAbsBorrowMutTys A₁).Perm (canc ++ bm₁_rem) ∧
      (regionAbsBorrowMutTys A).Perm (regionAbsBorrowMutTys A₀ ++ bm₁_rem) ∧
      (∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true →
        (A₀.containsBorrowShrRes ℓ || A₁.containsBorrowShrRes ℓ) = Bool.true) ∧
      (∀ ℓ, A₀.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.true) ∧
      (∀ ℓ, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        A₀.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, (A₀.containsLoanShr ℓ || A₁.containsLoanShr ℓ) = Bool.true → A.containsLoanShr ℓ = Bool.true) := by
  induction hm with
  | union A₀ A₁ absId =>
    refine ⟨[], regionAbsLoanMutTys A₀, regionAbsBorrowMutTys A₁, .rfl, ?_, .rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [regionAbsLoanMutTys]
    · simp [regionAbsBorrowMutTys]
    · intro ℓ h; simpa [RegionAbs.containsBorrowShrRes, List.any_append] using h
    · intro ℓ h; simp [RegionAbs.containsBorrowShrRes, List.any_append] at h ⊢; exact .inl h
    · intro ℓ h₁ h; simp [RegionAbs.containsBorrowShrRes, List.any_append] at h₁ h
      obtain ⟨x, hx, hcx⟩ := h₁; exact absurd hcx (by simp [h.2 x hx])
    · intro ℓ h; simpa [RegionAbs.containsLoanShr, List.any_append] using h
  | mutCancel hvals₀ hvals₁ hmerge ih =>
    rename_i A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hc₁, hc₂, hc₃, hc₄⟩ := ih
    have hlm0 : (regionAbsLoanMutTys A₀).Perm ((ℓ, τ) :: regionAbsLoanMutTys { A₀ with vals := pre₀ ++ suf₀ }) := by
      simp only [regionAbsLoanMutTys, hvals₀, List.flatMap_append, List.flatMap_cons,
        activeLoanMutTys, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have hbm1 : (regionAbsBorrowMutTys A₁).Perm ((ℓ, τ) :: regionAbsBorrowMutTys { A₁ with vals := pre₁ ++ suf₁ }) := by
      simp only [regionAbsBorrowMutTys, hvals₁, List.flatMap_append, List.flatMap_cons,
        activeBorrowMutTys, Val.ty, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have hlm1 : regionAbsLoanMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsLoanMutTys A₁ := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    have hbm0 : regionAbsBorrowMutTys { A₀ with vals := pre₀ ++ suf₀ } = regionAbsBorrowMutTys A₀ := by
      simp [regionAbsBorrowMutTys, hvals₀, activeBorrowMutTys]
    have hb0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsBorrowShrRes ℓ' =
        A₀.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, Val.containsBorrowShrRes]
    have hb1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ' =
        A₁.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, Val.containsBorrowShrRes]
    have hs0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ' =
        A₀.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₀, List.any_append, Val.containsLoanShr]
    have hs1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoanShr ℓ' =
        A₁.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₁, List.any_append, Val.containsLoanShr]
    refine ⟨(ℓ, τ) :: canc, lm₀_rem, bm₁_rem,
      hlm0.trans (.cons _ hp_lm0), hlm1 ▸ hp_lmA,
      hbm1.trans (.cons _ hp_bm1), hbm0 ▸ hp_bmA, fun ℓ' h => ?_, fun ℓ' h => ?_, fun ℓ' h h' => ?_,
      fun ℓ' h => ?_⟩
    · have := hc₁ ℓ' h; rwa [hb0, hb1] at this
    · exact hc₂ ℓ' (by rw [hb0]; exact h)
    · rw [← hs0]; exact hc₃ ℓ' (by rw [hb1]; exact h) h'
    · exact hc₄ ℓ' (by rw [hs0, hs1]; exact h)
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hc₁, hc₂, hc₃, hc₄⟩ := ih
    have hlm1 : regionAbsLoanMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsLoanMutTys A₁ := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    have hbm1 : regionAbsBorrowMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsBorrowMutTys A₁ := by
      simp [regionAbsBorrowMutTys, hvals₁, activeBorrowMutTys]
    have hb1 : ∀ ℓ', A₁.containsBorrowShrRes ℓ' = ((ℓ' == ℓ) ||
        ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ') := fun ℓ' => by
      simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false]
      cases (pre₁.any fun v => v.containsBorrowShrRes ℓ') <;> cases (ℓ' == ℓ) <;> simp
    have hs1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoanShr ℓ' = A₁.containsLoanShr ℓ' :=
      fun ℓ' => by simp [RegionAbs.containsLoanShr, hvals₁, List.any_append, Val.containsLoanShr]
    have hA₀ℓ : A₀.containsLoanShr ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨_, hloan, by simp [Val.containsLoanShr]⟩
    refine ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hlm1 ▸ hp_lmA, hbm1 ▸ hp_bm1, hp_bmA,
      fun ℓ' h => ?_, hc₂, fun ℓ' h h' => ?_, fun ℓ' h => ?_⟩
    · have := hc₁ ℓ' h; rw [hb1]; cases h0 : A₀.containsBorrowShrRes ℓ' <;> simp_all
    · rw [hb1] at h
      by_cases he : ℓ' = ℓ
      · subst he; exact hA₀ℓ
      · simp [he] at h; exact hc₃ ℓ' h h'
    · exact hc₄ ℓ' (by rw [hs1]; exact h)

theorem mrg_optQpAdd_isSome {x y : Option ShrFrac} :
    (optQpAdd x y).isSome = (x.isSome || y.isSome) := by
  cases x <;> cases y <;> rfl

private theorem mrg_le_listSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {xs : List Val} {z : Val}, z ∈ xs → cnt z ≤ listSumCnt cnt xs
  | [], _, h => nomatch h
  | x :: xs, z, h => by
    have ih : z ∈ xs → cnt z ≤ listSumCnt cnt xs := fun h' => mrg_le_listSumCnt_of_mem h'
    simp only [listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem mrg_le_absSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B : RegionAbs}, B ∈ As → listSumCnt cnt B.vals ≤ absSumCnt cnt As
  | [], _, h => nomatch h
  | A :: As, B, hB => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp hB with rfl | h'
    · omega
    · have := mrg_le_absSumCnt_of_mem (cnt := cnt) h'; omega

private theorem mrg_two_le_absSumCnt {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B₁ B₂ : RegionAbs}, B₁ ∈ As → B₂ ∈ As → B₁.absId ≠ B₂.absId →
      listSumCnt cnt B₁.vals + listSumCnt cnt B₂.vals ≤ absSumCnt cnt As
  | [], _, _, h, _, _ => nomatch h
  | A :: As, B₁, B₂, h₁, h₂, hne => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd rfl hne
      · have := mrg_le_absSumCnt_of_mem (cnt := cnt) h₂'; omega
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · have := mrg_le_absSumCnt_of_mem (cnt := cnt) h₁'; omega
      · have := mrg_two_le_absSumCnt (cnt := cnt) h₁' h₂' hne; omega

private theorem mrg_listSumCnt_pos {B : RegionAbs} {ℓ : Loan} (h : B.containsLoanShr ℓ = Bool.true) :
    1 ≤ listSumCnt (Val.countLoanShr ℓ) B.vals := by
  obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp h
  exact Nat.le_trans (Val.containsLoanShr_iff_countLoanShr_pos.mp hcz) (mrg_le_listSumCnt_of_mem hz)

private theorem mrg_abs_loanShr_unique {Ω : State} (hu : Ω.UniqueLoanShr) {B₁ B₂ : RegionAbs}
    (h₁ : B₁ ∈ Ω.abs) (h₂ : B₂ ∈ Ω.abs) (hne : B₁.absId ≠ B₂.absId) {ℓ : Loan}
    (hc : B₁.containsLoanShr ℓ = Bool.true) : B₂.containsLoanShr ℓ = Bool.false := by
  cases hc₂ : B₂.containsLoanShr ℓ
  · rfl
  · have := mrg_two_le_absSumCnt (cnt := Val.countLoanShr ℓ) h₁ h₂ hne
    have := mrg_listSumCnt_pos hc; have := mrg_listSumCnt_pos hc₂
    have := (hu ℓ).2.2.1; omega

private theorem mrg_abs_loanShr_not_env {Ω : State} (hu : Ω.UniqueLoanShr) {B : RegionAbs}
    (hB : B ∈ Ω.abs) {ℓ : Loan} (hc : B.containsLoanShr ℓ = Bool.true) :
    ¬ ∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true := by
  rintro ⟨id, v, hg, hcv⟩
  exact (hu ℓ).2.2.2 ⟨⟨id, v, hg, Val.containsLoanShr_iff_countLoanShr_pos.mp hcv⟩,
    Nat.le_trans (mrg_listSumCnt_pos hc) (mrg_le_absSumCnt_of_mem hB)⟩

private theorem mrg_optQp_rearrange (a b c k : Option ShrFrac) :
    optQpAdd a (optQpAdd b (optQpAdd c k)) = optQpAdd (optQpAdd a (optQpAdd b k)) c := by
  apply srQv_inj; intro p; simp only [srQv_add]; grind

private theorem mrg_optQp_assoc3 (p e r c : Option ShrFrac) :
    optQpAdd p (optQpAdd e (optQpAdd r c)) = optQpAdd (optQpAdd p (optQpAdd e r)) c := by
  apply srQv_inj; intro q; simp only [srQv_add]; grind

/-! ### Section 4b: `.loanShr`-Free `mergeAbs` and `toAbs` Soundness -/

private theorem sum_two_le_map {α : Type} [DecidableEq α] (f : α → Nat) {xs : List α} {a b : α}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    f a + f b ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, List.map_cons, List.sum_cons] at hnd ha hb ⊢
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · have := list_le_sum (List.mem_map_of_mem (f := f) hb); omega
    · have := list_le_sum (List.mem_map_of_mem (f := f) ha); omega
    · have := ih hnd.2 ha hb; omega

private theorem disj_loansMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A₀ A₁ : RegionAbs}
    (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : Val, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := fun v => by
    induction v <;> simp_all [activeLoanMutTys, Val.countLoanMut, List.count_append]
    · split <;> simp_all [eq_comm]
  have hvs : ∀ vs : List Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
      (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
    induction vs with | nil => simp | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
  have hc0 : 1 ≤ A₀.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [show regionAbsLoanMutTys A₀ = A₀.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hc1 : 1 ≤ A₁.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)
    rw [show regionAbsLoanMutTys A₁ = A₁.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hsum := sum_two_le_map (fun B => B.countLoanMut ℓ)
    (List.Pairwise.of_map RegionAbs.absId (fun {_ _} h he => h (congrArg RegionAbs.absId he)) hwf.allUniqueAbs)
    hA₀ hA₁ (fun h => hne (congrArg RegionAbs.absId h))
  have hle := (hwf.uniqueLoanMut ℓ).2.2.1
  change (Ω.abs.map fun B => B.countLoanMut ℓ).sum ≤ 1 at hle; omega

private theorem disj_borrowsMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A₀ A₁ : RegionAbs}
    (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : Val, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v; induction v with
    | borrowMut ℓ' z ih =>
      simp only [activeBorrowMutTys, Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ => simp only [activeBorrowMutTys, List.map_append, List.count_append, Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, Val.countBorrowMut]
  have hvs : ∀ vs : List Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
      (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
      have := hcv v; omega
  have hc0 : 1 ≤ A₀.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)) (hvs A₀.vals)
  have hc1 : 1 ≤ A₁.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)) (hvs A₁.vals)
  have hsum := sum_two_le_map (fun B => B.countBorrowMut ℓ)
    (List.Pairwise.of_map RegionAbs.absId (fun {_ _} h he => h (congrArg RegionAbs.absId he)) hwf.allUniqueAbs)
    hA₀ hA₁ (fun h => hne (congrArg RegionAbs.absId h))
  have hle := (hwf.uniqueBorrowMut ℓ).2.2.1
  change (Ω.abs.map fun B => B.countBorrowMut ℓ).sum ≤ 1 at hle; omega

private theorem lookupLoanVal_append_left {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List HLLC.Val}
    {p : Loan × Ty} (hlen : h₁.length = s₁.length) (hmem : p ∈ s₁) :
    lookupLoanVal (((s₁ ++ s₂).map toTypedSlot).zip (h₁ ++ h₂)) (toTypedSlot p) =
      lookupLoanVal ((s₁.map toTypedSlot).zip h₁) (toTypedSlot p) := by
  induction s₁ generalizing h₁ with
  | nil => cases hmem
  | cons hd tl ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanVal, List.findSome?_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · by_cases heq : toTypedSlot hd = toTypedSlot p
      · simp [heq]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact ih hlen hmem

private theorem lookupLoanVal_append_right {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List HLLC.Val}
    {p : Loan × Ty} (hlen : h₁.length = s₁.length) (hnot : p.1 ∉ s₁.map Prod.fst) :
    lookupLoanVal (((s₁ ++ s₂).map toTypedSlot).zip (h₁ ++ h₂)) (toTypedSlot p) =
      lookupLoanVal ((s₂.map toTypedSlot).zip h₂) (toTypedSlot p) := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with | nil => rfl | cons _ _ => cases hlen
  | cons hd tl ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : toTypedSlot hd ≠ toTypedSlot p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private def mergeLoans (ls₁ ls₂ : List Loan) : List Loan :=
  ls₂.foldr (fun ℓ acc => if ℓ ∈ acc then acc else ℓ :: acc) ls₁

private theorem mem_mergeLoans {ls₁ ls₂ : List Loan} {ℓ : Loan} :
    ℓ ∈ mergeLoans ls₁ ls₂ ↔ ℓ ∈ ls₁ ∨ ℓ ∈ ls₂ := by
  induction ls₂ with
  | nil => simp [mergeLoans]
  | cons hd tl ih =>
    dsimp only [mergeLoans, List.foldr_cons]; split <;> simp only [List.mem_cons]
    · constructor
      · intro h; rcases ih.mp h with h₁ | h₂; exact .inl h₁; exact .inr (.inr h₂)
      · rintro (h₁ | (rfl | h₂)); exact ih.mpr (.inl h₁); exact ‹_›; exact ih.mpr (.inr h₂)
    · constructor
      · rintro (rfl | h); exact .inr (.inl rfl); rcases ih.mp h with h₁ | h₂; exact .inl h₁; exact .inr (.inr h₂)
      · rintro (h₁ | (rfl | h₂)); exact .inr (ih.mpr (.inl h₁)); exact .inl rfl; exact .inr (ih.mpr (.inr h₂))

private theorem mergeLoans_nodup {ls₁ ls₂ : List Loan} (h₁ : ls₁.Nodup) : (mergeLoans ls₁ ls₂).Nodup := by
  induction ls₂ with
  | nil => exact h₁
  | cons hd tl ih =>
    dsimp only [mergeLoans, List.foldr_cons]; split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem shrTokBag_merge {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) L S f₁ ls₁ ∗ shrTokBag L S f₂ ls₂ ⊢
      shrTokBag L S (FracMap.add f₁ f₂) (mergeLoans ls₁ ls₂) := by
  have hnd := mergeLoans_nodup hn₁ (ls₂ := ls₂)
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add L S f₁ f₂ (mergeLoans ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ fun ℓ hs => mem_mergeLoans.mpr (.inl (hcov₁ ℓ hs))).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ fun ℓ hs => mem_mergeLoans.mpr (.inr (hcov₂ ℓ hs))).1 $$ H₂

private theorem lookupLoanVal_zip_map (xs : List (Loan × Ty)) (f : (Loan × HLLC.Ty) → HLLC.Val)
    (hnd : (xs.map Prod.fst).Nodup) {p : Loan × Ty} (hp : p ∈ xs) :
    lookupLoanVal ((xs.map toTypedSlot).zip (xs.map (fun q => f (toTypedSlot q)))) (toTypedSlot p) = f (toTypedSlot p) := by
  induction xs with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hp
    simp only [List.map_cons, List.zip_cons_cons, lookupLoanVal, List.findSome?_cons]
    rcases hp with rfl | hp
    · simp
    · have hne : toTypedSlot hd ≠ toTypedSlot p := fun h => hnd.1 ((congrArg Prod.fst h).symm ▸ List.mem_map_of_mem hp)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hp

private theorem mem_regionAbsLoanMutTys_containsLoanMut {A : RegionAbs} {p : Loan × Ty}
    (hp : p ∈ regionAbsLoanMutTys A) : A.containsLoanMut p.1 = Bool.true := by
  simp only [regionAbsLoanMutTys, List.mem_flatMap] at hp
  rcases hp with ⟨w, hw, hpw⟩
  have hcw : ∀ v : Val, p ∈ activeLoanMutTys v → v.containsLoanMut p.1 = Bool.true := fun v hv => by
    induction v <;> simp_all [activeLoanMutTys, Val.containsLoanMut]
    · rcases hv with h | h <;> simp [*]
  exact List.any_eq_true.mpr ⟨w, hw, hcw w hpw⟩

private theorem mem_regionAbsBorrowMutTys_containsBorrowMut {A : RegionAbs} {p : Loan × Ty}
    (hp : p ∈ regionAbsBorrowMutTys A) : A.containsBorrowMut p.1 = Bool.true := by
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  rcases hp with ⟨w, hw, hpw⟩
  have hcw : ∀ v : Val, p ∈ activeBorrowMutTys v → v.containsBorrowMut p.1 = Bool.true := fun v hv => by
    induction v <;> simp_all [activeBorrowMutTys, Val.containsBorrowMut]
    · rcases hv with h | h <;> simp [*]
  exact List.any_eq_true.mpr ⟨w, hw, hcw w hpw⟩

private theorem MergeAbs.merge_ext_props {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hmerge : MergeAbs A₀ A₁ A)
    (hnlm₀ : A₀.containsLoanMut ℓ = Bool.false)
    (hnls₀ : A₀.containsLoanShr ℓ = Bool.false) :
    (∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals) ∧
    (A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true →
      A.containsBorrowMut ℓ = Bool.true) ∧
    (A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true →
      A.containsBorrowShrRes ℓ = Bool.true) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    refine ⟨fun w hw => List.mem_append.mp hw, ?_, ?_⟩
    · intro h; simp only [RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]; exact h
    · intro h; simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true]; exact h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanMut ℓ = Bool.true := by
          simp [RegionAbs.containsLoanMut, hvals₀, Val.containsLoanMut, hEq]
        rw [hnlm₀] at hcon; cases hcon
    have hnlm₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ
      · rfl
      · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanMut ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnlm₀] at hcon; cases hcon
    have hnls₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ
      · rfl
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanShr ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀' hnls₀'
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · left; rw [hvals₀]; rcases List.mem_append.mp h₀ with h | h <;> simp [h]
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowMut, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, hne, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₁ ⊢
        exact h₁
  | @sharedCancel A₀ A₁ A ℓ_c _ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanShr ℓ = Bool.true :=
          List.any_eq_true.mpr ⟨.loanShr ℓ_c v, hloan, by simp [Val.containsLoanShr, hEq]⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀ hnls₀
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · exact Or.inl h₀
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, hne, Bool.or_false] at h₁ ⊢
        exact h₁

private theorem ownAbsEntry_mergeAbs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req₀ f_out₀ q_req₁ f_out₁ : FracMap} {A₀ A₁ A : RegionAbs}
    (hm : MergeAbs A₀ A₁ A)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnd_lm₀ : ((regionAbsLoanMutTys A₀).map Prod.fst).Nodup)
    (hnd_lm₁ : ((regionAbsLoanMutTys A₁).map Prod.fst).Nodup)
    (hdisj_lm : ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1)
    (hnd_bm₀ : ((regionAbsBorrowMutTys A₀).map Prod.fst).Nodup)
    (hnd_bm₁ : ((regionAbsBorrowMutTys A₁).map Prod.fst).Nodup)
    (hdisj_bm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr (A.loansMutTyped.zip inVars))
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁))
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    let body := letTuple inVars (.var (tmpVar 0)) (letTuple outVars₁
      (HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁))
      (letTuple outVars₀ (HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀))
        (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
      (tmpScratch + inVars.length)) tmpScratch
    let ρ' := ρ.set (backVar A.absId) (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0))))
    let c : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then none else f_out₁ ℓ
    let keep₁ : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then f_out₁ ℓ else none
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req₀ f_out₀ A₀ -∗
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req₁ f_out₁ A₁ -∗
    OwnAbsEntry E prog_hllc L S ρ' (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁)
      (FracMap.add f_out₀ keep₁) A := by
  intro m m₁ n₀ n₁ inVars outVars₁ outVars₀ argsFor₁ argsFor₀ mergedOutExprs tmpScratch body ρ' c keep₁
  obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hcb₁, hcb₂, _, hcs₄⟩ :=
    MergeAbs.slot_decomp hm
  have hnd_lm_c0 : ((canc ++ lm₀_rem).map Prod.fst).Nodup := (hp_lm0.map Prod.fst).nodup_iff.mp hnd_lm₀
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := by
    rw [(hp_lmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_lr : (lm₀_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
    refine ⟨hnd_lr, hnd_lm₁, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_lm p (hp_lm0.symm.subset (List.mem_append_right _ hp)) q hq)
  have hnd_bm_c1 : ((canc ++ bm₁_rem).map Prod.fst).Nodup := (hp_bm1.map Prod.fst).nodup_iff.mp hnd_bm₁
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := by
    rw [(hp_bmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
    refine ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)))
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#Hag₀, %f₀, %raw₀, ⟨%hf₀_eq, %hq_req₀⟩, Hraw₀, %hf_out₀, Hfun₀⟩
    ⟨#Hag₁, %f₁, %raw₁, ⟨%hf₁_eq, %hq_req₁⟩, Hraw₁, %hf_out₁, Hfun₁⟩
  isplitl []
  · iapply (TriplesAddrAgree.union (R₁ := NestedShrTriple A₀.vals) (R₂ := NestedShrTriple A₁.vals)
      fun ℓs p ℓ ⟨z, hz, hT⟩ => (MergeAbs.vals_mem hm z hz).imp (fun h => ⟨z, h, hT⟩) (fun h => ⟨z, h, hT⟩))
    iframe Hag₀ Hag₁
  iexists (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0)))), []
  isplitl []
  · ipureintro; refine ⟨by simp [ρ', HLLCEnv.lookup?_set], fun ℓ hs => ?_⟩
    apply hcs₄ ℓ
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
    rcases hs with h | h
    · cases hq : q_req₀ ℓ with
      | none => rw [hq] at h; cases hc : c ℓ <;> simp [hc, optQpSub] at h
      | some _ => simp [hq_req₀ ℓ (by rw [hq]; rfl)]
    · simp [hq_req₁ ℓ h]
  · isplitl []; · dsimp only [rawShrTokBag, BI.bigSepL]; itrivial
    isplitl []
    · ipureintro; intro ℓ; rw [FracMap.add_apply, mrg_optQpAdd_isSome]
      by_cases hA : A.containsBorrowShrRes ℓ = Bool.true
      · have h01 := hcb₁ ℓ hA
        simp only [keep₁, hA, ↓reduceIte, hf_out₀ ℓ, hf_out₁ ℓ]; exact h01
      · have h0 : (f_out₀ ℓ).isSome = Bool.false := by
          rw [hf_out₀ ℓ]; cases h0' : A₀.containsBorrowShrRes ℓ
          · rfl
          · exact absurd (hcb₂ ℓ h0') hA
        have hA' : A.containsBorrowShrRes ℓ = Bool.false := Bool.eq_false_iff.mpr hA
        simp only [keep₁, hA', Bool.false_eq_true, ↓reduceIte, h0, Option.isSome_none, Bool.or_false]
    · iintro %inHVs %hlen_in
      have hlen_lA : inHVs.length = (regionAbsLoanMutTys A).length := by
        simpa [regionAbsLoanMutTys_length] using hlen_in
      let inTable := A.loansMutTyped.zip inHVs
      let hvs_lm0 := lm₀_rem.map (fun p => lookupLoanVal inTable (toTypedSlot p))
      let argsFor₁_vals := A₁.loansMutTyped.map (lookupLoanVal inTable)
      have hlen_a1 : argsFor₁_vals.length = A₁.numLoansMut := by
        dsimp only [argsFor₁_vals]; rw [List.length_map, loansMutTyped_length]
      icases Hfun₁ $$ %argsFor₁_vals %hlen_a1 with ⟨%outHVs₁, ⟨%hlen_o1, %happ₁⟩, Hvs₁⟩
      let outTable₁ := A₁.borrowsMutTyped.zip outHVs₁
      let hvs_canc := canc.map (fun p => lookupLoanVal outTable₁ (toTypedSlot p))
      let hvs_bm1 := bm₁_rem.map (fun p => lookupLoanVal outTable₁ (toTypedSlot p))
      let argsFor₀_vals := A₀.loansMutTyped.map (lookupLoanVal (outTable₁ ++ inTable))
      have hlen_a0 : argsFor₀_vals.length = A₀.numLoansMut := by
        dsimp only [argsFor₀_vals]; rw [List.length_map, loansMutTyped_length]
      icases Hfun₀ $$ %argsFor₀_vals %hlen_a0 with ⟨%outHVs₀, ⟨%hlen_o0, %happ₀⟩, Hvs₀⟩
      let outTable₀ := A₀.borrowsMutTyped.zip outHVs₀
      let mergedOut_vals := A.borrowsMutTyped.map (lookupLoanVal (outTable₀ ++ outTable₁))
      iexists mergedOut_vals; isplitl []
      · ipureintro; refine ⟨?_, fun Ψ => wp_app_mergeAbsClosure A₀ A₁ A hf₁_eq hf₀_eq hlen_in hlen_o1 hlen_o0 happ₁ happ₀ Ψ⟩
        dsimp only [mergedOut_vals]; rw [List.length_map, borrowsMutTyped_length]
      · iintro %ls_in ⟨%hnd_in, %hcov_in⟩ Hmut Hbag _
        icases (shrTokBag_add L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
        let slotSep : (Loan × Ty) → HLLC.Val → IProp GF := fun p hv => iprop(∃ (u_pl : LLBC.Unnamed)
          (v_llbc : LLBC.Val), (u_pl ↦anon (.borrowMut (L p.1) v_llbc)) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
        have hperm_l : slotListSep slotSep (regionAbsLoanMutTys A) inHVs ⊢
            slotListSep slotSep (lm₀_rem ++ regionAbsLoanMutTys A₁) (hvs_lm0 ++ argsFor₁_vals) := by
          have har : argsFor₁_vals = (regionAbsLoanMutTys A₁).map (fun p =>
              lookupLoanVal ((regionAbsLoanMutTys A).map toTypedSlot |>.zip inHVs) (toTypedSlot p)) := by
            simp [argsFor₁_vals, loansMutTyped_eq_map, inTable, List.map_map, Function.comp_def]
          have hhl : hvs_lm0 = lm₀_rem.map (fun p =>
              lookupLoanVal ((regionAbsLoanMutTys A).map toTypedSlot |>.zip inHVs) (toTypedSlot p)) := by
            simp [hvs_lm0, loansMutTyped_eq_map, inTable]
          rw [har, hhl, ← List.map_append]
          exact slotListSep_perm slotSep hp_lmA.symm hnd_lm_A hlen_lA
        have hlen_lm0 : hvs_lm0.length = lm₀_rem.length := List.length_map _
        ihave Hmut_sl : slotListSep slotSep (regionAbsLoanMutTys A) inHVs $$ [Hmut]
        · rw [← absMutLoanInputs_eq_slotListSep]; iexact Hmut
        ihave Hmut_sp : slotListSep slotSep (lm₀_rem ++ regionAbsLoanMutTys A₁) (hvs_lm0 ++ argsFor₁_vals) $$ [Hmut_sl]
        · iapply hperm_l; iexact Hmut_sl
        icases (slotListSep_append slotSep hlen_lm0).1 $$ Hmut_sp with ⟨Hlm0, Hlm1⟩
        ihave Hlm1' : absMutLoanInputs (GF := GF) L (regionAbsLoanMutTys A₁) argsFor₁_vals $$ [Hlm1]
        · rw [absMutLoanInputs_eq_slotListSep]; iexact Hlm1
        have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
        imod Hvs₁ $$ %ls_in %hcov₁ Hlm1' Hq₁ Hraw₁ with
          ⟨%ls_o1, ⟨%hnd_o1, %hcov_o1⟩, Hbm1_all, Hsh_o1⟩
        have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
          funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
        have hsplit_ent : shrTokBag (GF := GF) L S f_out₁ ls_o1 ⊢
            shrTokBag L S c ls_o1 ∗ shrTokBag L S keep₁ ls_o1 := by
          rw [← hsplit₁]; exact (shrTokBag_add L S c keep₁ ls_o1).1
        icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
        have hlen_b1 : outHVs₁.length = (regionAbsBorrowMutTys A₁).length := by
          simpa [regionAbsBorrowMutTys_length] using hlen_o1
        have hperm_b1 : slotListSep slotSep (regionAbsBorrowMutTys A₁) outHVs₁ ⊢
            slotListSep slotSep (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) := by
          have hc_eq : hvs_canc = canc.map (fun p => lookupLoanVal ((regionAbsBorrowMutTys A₁).map toTypedSlot |>.zip outHVs₁) (toTypedSlot p)) := by
            simp [hvs_canc, borrowsMutTyped_eq_map, outTable₁]
          have hb_eq : hvs_bm1 = bm₁_rem.map (fun p => lookupLoanVal ((regionAbsBorrowMutTys A₁).map toTypedSlot |>.zip outHVs₁) (toTypedSlot p)) := by
            simp [hvs_bm1, borrowsMutTyped_eq_map, outTable₁]
          rw [hc_eq, hb_eq, ← List.map_append]
          exact slotListSep_perm slotSep hp_bm1.symm hnd_bm₁ hlen_b1
        have hlen_canc : hvs_canc.length = canc.length := List.length_map _
        ihave Hbm1_sl : slotListSep slotSep (regionAbsBorrowMutTys A₁) outHVs₁ $$ [Hbm1_all]
        · rw [← absMutBorrowOutputs_eq_slotListSep]; iexact Hbm1_all
        ihave Hbm1_sp : slotListSep slotSep (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) $$ [Hbm1_sl]
        · iapply hperm_b1; iexact Hbm1_sl
        icases (slotListSep_append slotSep hlen_canc).1 $$ Hbm1_sp with ⟨Hcanc, Hbm1⟩
        have hargs0_eq : argsFor₀_vals = (regionAbsLoanMutTys A₀).map (fun p =>
            lookupLoanVal (((canc ++ lm₀_rem).map toTypedSlot).zip (hvs_canc ++ hvs_lm0)) (toTypedSlot p)) := by
          simp only [argsFor₀_vals, loansMutTyped_eq_map, List.map_map, Function.comp_def]
          refine List.map_congr_left fun p hp => ?_
          have hnd_canc : (canc.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.1
          have hnd_lr' : (lm₀_rem.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
          have hp_c0 := hp_lm0.subset hp
          rcases List.mem_append.mp hp_c0 with hpc | hpl
          · rw [lookupLoanVal_append_left hlen_canc hpc]
            have hmem_o1 : toTypedSlot p ∈ outTable₁.map Prod.fst := by
              rw [List.map_fst_zip (Nat.le_of_eq (by rw [borrowsMutTyped_length]; exact hlen_o1.symm)),
                borrowsMutTyped_eq_map]
              exact List.mem_map_of_mem (hp_bm1.symm.subset (List.mem_append_left _ hpc))
            rw [lookupLoanVal_append_of_mem hmem_o1]
            dsimp only [hvs_canc]
            exact (lookupLoanVal_zip_map canc (fun q => lookupLoanVal outTable₁ q) hnd_canc hpc).symm
          · have hnot_c : p.1 ∉ canc.map Prod.fst := fun hm => by
              rw [List.map_append, List.nodup_append] at hnd_lm_c0
              exact hnd_lm_c0.2.2 p.1 hm p.1 (List.mem_map_of_mem hpl) rfl
            have hnot_b1 : p.1 ∉ (regionAbsBorrowMutTys A₁).map Prod.fst := fun hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
              have hcA := mem_regionAbsLoanMutTys_containsLoanMut (A := A) (hp_lmA.symm.subset (List.mem_append_left _ hpl))
              have hc0 := mem_regionAbsLoanMutTys_containsLoanMut hp
              have hc1 := mem_regionAbsBorrowMutTys_containsBorrowMut hq
              rw [hqp] at hc1
              rw [hnoUncanc p.1 hc0 hc1] at hcA; cases hcA
            have hnot_o1 : (toTypedSlot p).1 ∉ outTable₁.map (fun e => e.1.1) := by
              rw [show outTable₁.map (fun e => e.1.1) = (outTable₁.map Prod.fst).map Prod.fst from (List.map_map).symm,
                List.map_fst_zip (Nat.le_of_eq (by rw [borrowsMutTyped_length]; exact hlen_o1.symm)),
                borrowsMutTyped_eq_map, List.map_map]
              simpa [toTypedSlot, Function.comp_def] using hnot_b1
            rw [lookupLoanVal_append_right hlen_canc hnot_c, lookupLoanVal_append_of_not_mem hnot_o1]
            dsimp only [hvs_lm0]
            exact (lookupLoanVal_zip_map lm₀_rem (fun q => lookupLoanVal inTable q) hnd_lr' hpl).symm
        ihave Hlm0_in : absMutLoanInputs (GF := GF) L (regionAbsLoanMutTys A₀) argsFor₀_vals $$ [Hcanc Hlm0]
        · rw [absMutLoanInputs_eq_slotListSep, hargs0_eq]
          iapply (slotListSep_perm slotSep hp_lm0 hnd_lm_c0 (by simp [hvs_canc, hvs_lm0]))
          iapply (slotListSep_append slotSep hlen_canc).2; iframe Hcanc Hlm0
        have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [c] at hs; split at hs
          · simp at hs
          · exact hcov_o1 ℓ hs
        have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
        ihave Hm0 : shrTokBag (GF := GF) L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
            (mergeLoans ls_in ls_o1) $$ [Hq₀' Hc]
        · iapply (shrTokBag_merge hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
        have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
          fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self _ _
        icases (shrTokBag_split_le L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
        have hcov₀ : (mergeLoans ls_in ls_o1).Nodup ∧
            ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := by
          refine ⟨mergeLoans_nodup hnd_in, fun ℓ hs => ?_⟩
          have h := optQpLe_isSome (hle0 ℓ) hs
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
          rcases h with h | h
          · exact mem_mergeLoans.mpr (.inl (hcov_q0' ℓ h))
          · exact mem_mergeLoans.mpr (.inr (hcov_c ℓ h))
        imod Hvs₀ $$ %(mergeLoans ls_in ls_o1) %hcov₀ Hlm0_in Hq₀ Hraw₀ with
          ⟨%ls_o0, ⟨%hnd_o0, %hcov_o0⟩, Hbm0, Hsh_o0⟩
        have hlen_b0 : outHVs₀.length = (regionAbsBorrowMutTys A₀).length := by
          simpa [regionAbsBorrowMutTys_length] using hlen_o0
        have hmout_eq : mergedOut_vals = (regionAbsBorrowMutTys A).map (fun p =>
            lookupLoanVal (((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map toTypedSlot).zip (outHVs₀ ++ hvs_bm1)) (toTypedSlot p)) := by
          simp only [mergedOut_vals, borrowsMutTyped_eq_map, List.map_map, Function.comp_def]
          refine List.map_congr_left fun p hp => ?_
          have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
          rcases List.mem_append.mp (hp_bmA.subset hp) with hp0 | hp1
          · rw [lookupLoanVal_append_left hlen_b0 hp0]
            have hmem_o0 : toTypedSlot p ∈ outTable₀.map Prod.fst := by
              rw [List.map_fst_zip (Nat.le_of_eq (by rw [borrowsMutTyped_length]; exact hlen_o0.symm)),
                borrowsMutTyped_eq_map]
              exact List.mem_map_of_mem hp0
            rw [lookupLoanVal_append_of_mem hmem_o0]; simp [outTable₀, borrowsMutTyped_eq_map]
          · have hnot_b0 : p.1 ∉ (regionAbsBorrowMutTys A₀).map Prod.fst := fun hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
              exact hdisj_bm q hq p (hp_bm1.symm.subset (List.mem_append_right _ hp1)) hqp
            have hnot_o0 : (toTypedSlot p).1 ∉ outTable₀.map (fun e => e.1.1) := by
              rw [show outTable₀.map (fun e => e.1.1) = (outTable₀.map Prod.fst).map Prod.fst from (List.map_map).symm,
                List.map_fst_zip (Nat.le_of_eq (by rw [borrowsMutTyped_length]; exact hlen_o0.symm)),
                borrowsMutTyped_eq_map, List.map_map]
              simpa [toTypedSlot, Function.comp_def] using hnot_b0
            rw [lookupLoanVal_append_right hlen_b0 hnot_b0, lookupLoanVal_append_of_not_mem hnot_o0]
            dsimp only [hvs_bm1]
            exact (lookupLoanVal_zip_map bm₁_rem (fun q => lookupLoanVal outTable₁ q) hnd_br hp1).symm
        have hnd_bm_comb : ((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
          exact ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => by
            rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
            exact hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)) heq⟩
        have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [keep₁] at hs; split at hs
          · exact hcov_o1 ℓ hs
          · simp at hs
        imodintro
        iexists mergeLoans ls_o0 ls_o1
        isplitl []
        · ipureintro
          refine ⟨mergeLoans_nodup hnd_o0, fun ℓ hs => ?_⟩
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
          rcases hs with h | h
          · exact mem_mergeLoans.mpr (.inl (hcov_o0 ℓ h))
          · exact mem_mergeLoans.mpr (.inr (hcov_keep ℓ h))
        isplitl [Hbm0 Hbm1]
        · ihave Hbm0_sl : slotListSep slotSep (regionAbsBorrowMutTys A₀) outHVs₀ $$ [Hbm0]
          · rw [← absMutBorrowOutputs_eq_slotListSep]; iexact Hbm0
          rw [absMutBorrowOutputs_eq_slotListSep, hmout_eq]
          iapply (slotListSep_perm slotSep hp_bmA hnd_bm_comb (by simp [hlen_b0, hvs_bm1]))
          iapply (slotListSep_append slotSep hlen_b0).2
          iframe Hbm0_sl Hbm1
        · iapply (shrTokBag_merge hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep

theorem stateRel_mergeAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : HLLCEnv} {A₀ A₁ A : RegionAbs} {k_r k_l : HLLC.Expr}
    {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsHLLC A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc (k_l.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext
          (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  let Ω₁ := Ω_l.removeAbs A₀.absId; let Ω₂ := Ω₁.removeAbs A₁.absId; let Ω_r := Ω₂.pushAbs A
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr (A.loansMutTyped.zip inVars))
  let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars))
  let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let body := letTuple inVars (.var (tmpVar 0)) (letTuple outVars₁
    (HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁))
    (letTuple outVars₀ (HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀))
      (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
    (tmpScratch + inVars.length)) tmpScratch
  let ρ' := ρ.set (backVar A.absId) (.lam (tmpVar 0) (body.substMany (ρ.erase (tmpVar 0))))
  have hρ_sym : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ => by
    simp [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ A.absId]
  have hwf' := hwf.preserves_mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc hρ_sym
  have hmem₀ := List.mem_of_find?_eq_some hA₀; have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem₁' : A₁ ∈ Ω₁.abs := List.mem_filter.mpr ⟨hmem₁, by simp [hne.symm]⟩
  have hnd_lm₀ := nodup_loansMut_of_mem hwf.wf hmem₀; have hnd_lm₁ := nodup_loansMut_of_mem hwf.wf hmem₁
  have hdisj_lm := disj_loansMut_of_mem hwf.wf hmem₀ hmem₁ hne
  have hnd_bm₀ := nodup_borrowsMut_of_mem hwf.wf hmem₀; have hnd_bm₁ := nodup_borrowsMut_of_mem hwf.wf hmem₁
  have hdisj_bm := disj_borrowsMut_of_mem hwf.wf hmem₀ hmem₁ hne
  have hfind_st : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_mergeAbs hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA₀ hA₁ hne hm.toMergeAbs ℓ
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  rw [wp_substMany_mergeAbsHLLC hm Φ, wp_substMany_synthesizeMergeAbsCont A₀ A₁ A k_r Φ]
  imodintro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · unfold OwnStateWith
    icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
      %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := State.absIds_nodup_removeAbs hnd A₀.absId
    have hfreshA : A.absId ∉ Ω₂.abs.map RegionAbs.absId := fun hm_a => by
      rcases List.mem_map.mp hm_a with ⟨B, hB, hBid⟩
      exact hfreshAbs ⟨B, hB, hBid⟩
    let mergeF : (AbsId → FracMap) → AbsId → FracMap := fun fr a =>
      if a == A.absId then FracMap.add (fr A₀.absId) (fr A₁.absId) else fr a
    let cF : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then none else fracsOut A₁.absId ℓ
    let keepF : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then fracsOut A₁.absId ℓ else none
    let fracsReq' : AbsId → FracMap := fun a => if a == A.absId then
        FracMap.add (fun ℓ => optQpSub (fracsReq A₀.absId ℓ) (cF ℓ)) (fracsReq A₁.absId) else fracsReq a
    let fracsOut' : AbsId → FracMap := fun a => if a == A.absId then FracMap.add (fracsOut A₀.absId) keepF
      else fracsOut a
    have hmF_ne : ∀ fr : AbsId → FracMap, ∀ B ∈ Ω₂.abs, mergeF fr B.absId = fr B.absId := fun fr B hB => by
      have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
      simp [mergeF, hne_B]
    have hmF_A : ∀ fr : AbsId → FracMap, mergeF fr A.absId = FracMap.add (fr A₀.absId) (fr A₁.absId) :=
      fun fr => by simp [mergeF]
    have hfold_gen : ∀ fr : AbsId → FracMap, foldAbsFrac Ω_r.abs (mergeF fr) = foldAbsFrac Ω_l.abs fr := by
      intro fr
      have hf0 : foldAbsFrac Ω_l.abs fr = FracMap.add (fr A₀.absId) (foldAbsFrac Ω₁.abs fr) :=
        foldAbsFrac_removeAbs fr hmem₀ hnd
      have hf1 : foldAbsFrac Ω₁.abs fr = FracMap.add (fr A₁.absId) (foldAbsFrac Ω₂.abs fr) :=
        foldAbsFrac_removeAbs fr hmem₁' hnd₁
      have hf_con : foldAbsFrac Ω₂.abs (mergeF fr) = foldAbsFrac Ω₂.abs fr :=
        foldAbsFrac_congr fun B hB => hmF_ne fr B hB
      change foldAbsFrac (Ω₂.abs ++ [A]) (mergeF fr) = foldAbsFrac Ω_l.abs fr
      rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, hf_con, FracMap.add_empty, hmF_A]
      rw [FracMap.add_comm (f := foldAbsFrac Ω₂.abs fr), FracMap.add_assoc, ← hf1, ← hf0]
    have hfo_ne : ∀ B ∈ Ω₂.abs, fracsOut' B.absId = fracsOut B.absId := fun B hB => by
      have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
      simp [fracsOut', hne_B]
    have hfold_r : ∀ fr : AbsId → FracMap,
        foldAbsFrac Ω_r.abs fr = FracMap.add (foldAbsFrac Ω₂.abs fr) (fr A.absId) := by
      intro fr; change foldAbsFrac (Ω₂.abs ++ [A]) fr = _
      rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
    have hsplit₁ : ∀ ℓ, fracsOut A₁.absId ℓ = optQpAdd (cF ℓ) (keepF ℓ) := fun ℓ => by
      simp only [cF, keepF]; split <;> simp
    have hfold_c : ∀ ℓ, foldAbsFrac Ω_l.abs fracsOut ℓ =
        optQpAdd (foldAbsFrac Ω_r.abs fracsOut' ℓ) (cF ℓ) := by
      intro ℓ
      have hL : foldAbsFrac Ω_l.abs fracsOut ℓ =
          optQpAdd (foldAbsFrac Ω₂.abs fracsOut ℓ) (optQpAdd (fracsOut A₀.absId ℓ) (fracsOut A₁.absId ℓ)) := by
        have h1 := congrFun (hfold_gen fracsOut) ℓ
        rw [← h1, hfold_r, FracMap.add_apply, hmF_A, FracMap.add_apply,
          foldAbsFrac_congr (fun B hB => hmF_ne fracsOut B hB)]
      have hR : foldAbsFrac Ω_r.abs fracsOut' ℓ =
          optQpAdd (foldAbsFrac Ω₂.abs fracsOut ℓ) (optQpAdd (fracsOut A₀.absId ℓ) (keepF ℓ)) := by
        rw [hfold_r, FracMap.add_apply, foldAbsFrac_congr hfo_ne]
        simp only [fracsOut', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
      rw [hL, hR, hsplit₁ ℓ]; exact mrg_optQp_rearrange _ _ _ _
    have hFt : ∀ ℓ, FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ =
        optQpAdd (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsOut')) ℓ)
          (cF ℓ) := by
      intro ℓ; simp only [FracMap.add_apply]; rw [hfold_c ℓ]; exact mrg_optQp_assoc3 _ _ _ _
    have henv_r : Ω_r.env = Ω_l.env := rfl
    have hnoTmp' : ρ'.NoTmpVars := fun j => by
      simp [ρ', HLLCEnv.lookup?_set, (backVar_ne_tmpVar A.absId j).symm, hnoTmp j]
    icases (OwnAbsList.focus_abs hnd hmem₀).1 $$ Habs with ⟨HA₀, Habs₁⟩
    ihave Habs₁' : OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut Ω₁.abs $$ [Habs₁]
    · dsimp only [Ω₁, State.removeAbs]; iexact Habs₁
    icases (OwnAbsList.focus_abs hnd₁ hmem₁').1 $$ Habs₁' with ⟨HA₁, Hrest⟩
    icases OwnAbsEntry.extract_dom $$ HA₀ with ⟨HA₀, %hdom₀⟩
    icases OwnAbsEntry.extract_dom $$ HA₁ with ⟨HA₁, %hdom₁⟩
    ihave HA : OwnAbsEntry (GF := GF) E prog_hllc L S ρ' (fracsReq' A.absId) (fracsOut' A.absId) A $$ [HA₀ HA₁]
    · simp only [fracsReq', fracsOut', beq_self_eq_true, ↓reduceIte]
      iapply (ownAbsEntry_mergeAbs hm.toMergeAbs hnoUncanc
        hnd_lm₀ hnd_lm₁ hdisj_lm hnd_bm₀ hnd_bm₁ hdisj_bm) $$ HA₀ HA₁
    obtain ⟨_, _, _, _, _, _, _, _, hcb₂, hcb₃, _⟩ := MergeAbs.slot_decomp hm.toMergeAbs
    have hcF : ∀ ℓ, (cF ℓ).isSome = Bool.true → A₀.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
      simp only [cF] at hs; split at hs
      · simp at hs
      · rename_i hA; rw [hdom₁.2 ℓ] at hs; exact hcb₃ ℓ hs (Bool.eq_false_iff.mpr hA)
    have hcF_none : ∀ ℓ, A₀.containsLoanShr ℓ = Bool.false → cF ℓ = none := fun ℓ h =>
      Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hcF ℓ (by simpa using hs)] at h; cases h)
    have hreq_none : ∀ {B : RegionAbs} {fr : FracMap},
        (∀ ℓ, (fr ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true) →
        ∀ ℓ, B.containsLoanShr ℓ = Bool.false → fr ℓ = none := fun hd ℓ h =>
      Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hd ℓ (by simpa using hs)] at h; cases h)
    have hmemR : ∀ {B}, B ∈ Ω_r.abs ↔ (B ∈ Ω₂.abs ∨ B = A) := fun {B} => by
      simp only [Ω_r, State.pushAbs, List.mem_append, List.mem_singleton]
    have hmem₂ : ∀ {B}, B ∈ Ω₂.abs ↔ ((B ∈ Ω_l.abs ∧ B.absId ≠ A₀.absId) ∧ B.absId ≠ A₁.absId) := fun {B} => by
      simp [Ω₂, Ω₁, State.removeAbs, List.mem_filter]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
    have hcl_imp : ∀ ℓ, Ω_r.containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · rcases hmemR.mp hB with hB2 | rfl
        · exact .inr ⟨B, (hmem₂.mp hB2).1.1, hc⟩
        · rcases MergeAbs.containsLoanShr_imp hm.toMergeAbs hc with h0 | h1
          · exact .inr ⟨A₀, hmem₀, h0⟩
          · exact .inr ⟨A₁, hmem₁, h1⟩
    have hcbr_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ¬ Ω_l.containsLoanShr ℓ → Ω_r.containsBorrowShrRes ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩) hns
      · exact .inl h
      · by_cases h0 : B.absId = A₀.absId
        · rw [mem_abs_eq_of_nodup hnd hmem₀ hB h0] at hc
          exact .inr ⟨A, hmemR.mpr (.inr rfl), hcb₂ ℓ hc⟩
        · by_cases h1 : B.absId = A₁.absId
          · rw [mem_abs_eq_of_nodup hnd hmem₁ hB h1] at hc
            cases hA : A.containsBorrowShrRes ℓ
            · exact absurd (.inr ⟨A₀, hmem₀, hcb₃ ℓ hc hA⟩) hns
            · exact .inr ⟨A, hmemR.mpr (.inr rfl), hA⟩
          · exact .inr ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), hc⟩
    have hclm_imp : ∀ ℓ, Ω_r.containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · rcases hmemR.mp hB with hB2 | rfl
        · exact .inr ⟨B, (hmem₂.mp hB2).1.1, hc⟩
        · rcases MergeAbs.containsLoanMut_imp hm.toMergeAbs hc with h0 | h1
          · exact .inr ⟨A₀, hmem₀, h0⟩
          · exact .inr ⟨A₁, hmem₁, h1⟩
    have hcl_pin : ∀ ℓ, Ω_l.containsLoan ℓ → ¬ Ω_l.containsLoanShr ℓ → ¬ Ω_l.containsLoanMut ℓ →
        Ω_r.containsLoan ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩) hns hnm
      · exact .inl h
      · have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hns (.inr ⟨A₀, hmem₀, h⟩)
        have hnlm₀ : A₀.containsLoanMut ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hnm (.inr ⟨A₀, hmem₀, h⟩)
        have hpart := (regionAbs_containsLoan_iff_parts B ℓ).mp hc
        have hbor : B.containsBorrowShrRes ℓ = Bool.true ∨ B.containsBorrowMut ℓ = Bool.true := by
          rcases hpart with h1 | h2 | h3 | h4
          · exact absurd (.inr ⟨B, hB, h1⟩) hns
          · exact .inl h2
          · exact absurd (.inr ⟨B, hB, h3⟩) hnm
          · exact .inr h4
        have hext := MergeAbs.merge_ext_props hm.toMergeAbs hnlm₀ hnls₀
        by_cases h0 : B.absId = A₀.absId
        · rw [mem_abs_eq_of_nodup hnd hmem₀ hB h0] at hbor
          refine .inr ⟨A, hmemR.mpr (.inr rfl), (regionAbs_containsLoan_iff_parts A ℓ).mpr ?_⟩
          rcases hbor with h2 | h4
          · exact .inr (.inl (hext.2.2 (.inl h2)))
          · exact .inr (.inr (.inr (hext.2.1 (.inl h4))))
        · by_cases h1 : B.absId = A₁.absId
          · rw [mem_abs_eq_of_nodup hnd hmem₁ hB h1] at hbor
            refine .inr ⟨A, hmemR.mpr (.inr rfl), (regionAbs_containsLoan_iff_parts A ℓ).mpr ?_⟩
            rcases hbor with h2 | h4
            · exact .inr (.inl (hext.2.2 (.inr h2)))
            · exact .inr (.inr (.inr (hext.2.1 (.inr h4))))
          · exact .inr ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), hc⟩
    iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
    isplitl []
    · ipureintro
      refine ⟨hnoTmp', hwf'.wf.allUniqueAbs, hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ h
        have hcn : cF ℓ = none := hcF_none ℓ (Bool.eq_false_iff.mpr fun h0 =>
          mrg_abs_loanShr_not_env hwf.uniqueLoanShr hmem₀ h0 h)
        have := hshr_e ℓ h; rw [hFt ℓ, hcn, optQpAdd_none_right] at this; exact this
      · intro ℓ B hB hc
        rcases hmemR.mp hB with hB2 | rfl
        · have hneA : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB2)
          simp only [fracsReq', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
          have hB0 := (hmem₂.mp hB2).1.1
          have hneB0 : A₀.absId ≠ B.absId := fun he => (hmem₂.mp hB2).1.2 he.symm
          have hcn : cF ℓ = none :=
            hcF_none ℓ (Bool.eq_false_iff.mpr fun h0 => by
              rw [mrg_abs_loanShr_unique hwf.uniqueLoanShr hmem₀ hB0 hneB0 h0] at hc; cases hc)
          have := hshr_a ℓ B hB0 hc; rw [hFt ℓ, hcn, optQpAdd_none_right] at this; exact this
        · simp only [fracsReq', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
          rcases MergeAbs.containsLoanShr_imp hm.toMergeAbs hc with h0 | h1
          · have h1n := mrg_abs_loanShr_unique hwf.uniqueLoanShr hmem₀ hmem₁ hne h0
            rw [hreq_none hdom₁.1 ℓ h1n, optQpAdd_none_right]
            have h00 := hshr_a ℓ A₀ hmem₀ h0; rw [hFt ℓ] at h00
            exact optQpLe_optQpSub h00
          · have h0n := mrg_abs_loanShr_unique hwf.uniqueLoanShr hmem₁ hmem₀ (Ne.symm hne) h1
            have hcn : cF ℓ = none := hcF_none ℓ h0n
            rw [hreq_none hdom₀.1 ℓ h0n, hcn, optQpSub_none_left, optQpAdd_none_left]
            have h11 := hshr_a ℓ A₁ hmem₁ h1; rw [hFt ℓ, hcn, optQpAdd_none_right] at h11
            exact h11
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        have hcn : cF ℓ = none := hcF_none ℓ (Bool.eq_false_iff.mpr fun h => hnoc (.inr ⟨A₀, hmem₀, h⟩))
        refine ⟨hcbr_imp ℓ hbor hnoc, fun hc => hnoc (hcl_imp ℓ hc), ?_⟩
        rw [hFt ℓ, hcn, optQpAdd_none_right] at hft; exact hft
      · intro ℓ hs; exact hS ℓ (by rw [hFt ℓ, mrg_optQpAdd_isSome, hs, Bool.true_or])
      · intro ℓ v_shr hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hmv⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf)
        exact ⟨u_pl, hv_s, hSℓ, hns, hmv.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · exact (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state
          (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨hcl_pin ℓ hcl hnshr hnmut, fun hc => hnshr (hcl_imp ℓ hc), fun hc => hnmut (hclm_imp ℓ hc), hLeq⟩
      · exact hS_ext
    · isplitl []; · iexact Hinv
      isplitl [Henv]
      · dsimp only [State.pushAbs, State.removeAbs]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (by simp [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar])
          fun σ _ => (hρ_sym σ).symm
      isplitl [Hrest HA]
      · dsimp only [OwnAbsList, State.pushAbs, State.removeAbs]
        iapply BI.BigSepL.bigSepL_append.2; isplitl [Hrest]
        · ihave Hrest' : ([∗list] A ∈ ((Ω_l.abs.filter (fun B => B.absId != A₀.absId)).filter (fun B => B.absId != A₁.absId)),
              OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A) $$ [Hrest]
          · dsimp only [Ω₁, State.removeAbs]; iexact Hrest
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hB => ?_) $$ Hrest'
          have hB' : B ∈ Ω₂.abs := List.mem_of_getElem? hB
          have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB')
          have hne_bv : backVar B.absId ≠ backVar A.absId := fun h => hne_B (backVar_inj.mp h)
          simp only [fracsReq', fracsOut', beq_false_of_ne hne_B, Bool.false_eq_true, ↓reduceIte]
          exact OwnAbsEntry.congr_env (by simp [ρ', HLLCEnv.lookup?_set, hne_bv])
        · iapply BI.BigSepL.bigSepL_cons.2; isplitl [HA]; · iexact HA
          · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
      · iexact Hpool
  · iexact Hwp

-- @@REGION sr-merge END

-- @@REGION sr-toabs BEGIN
private theorem llbcInv_anon_split_pair {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {u_anon : LLBC.Unnamed} {v₀ v₁ : LLBC.Val} :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (u_anon ↦anon (.pair v₀ v₁)) ={E}=∗
      ∃ u₀ u₁ : LLBC.Unnamed, (u₀ ↦anon v₀) ∗ (u₁ ↦anon v₁) := by
  iapply (LLBC.Iris.llbcInv_open hsub)
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  ihave Hpt' : ((LLBC.Iris.LLBCGS.locName GF) ↪◯MAP[LLBC.Iris.RtLoc.anon u_anon] (LLBC.Val.pair v₀ v₁)) $$ [Hpt]
  · unfold LLBC.Iris.pointsToAnon LLBC.Iris.pointsToLoc; iexact Hpt
  icases ghost_map_lookup $$ Hloc Hpt' with %hget
  have hisLLBC := hwf.loc_isLLBC (.anon u_anon) (.pair v₀ v₁) hget
  simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at hisLLBC
  let Ω₁ := Ω.set (.anon u_anon) (.lit .unit)
  let u₀ := Ω₁.freshAnon
  have hnone₀ : Ω₁ (.anon u₀) = none := Ω₁.get?_freshAnon
  let Ω₂ := Ω₁.set (.anon u₀) v₀
  let u₁ := Ω₂.freshAnon
  have hnone₁ : Ω₂ (.anon u₁) = none := Ω₂.get?_freshAnon
  imod ghost_map_update (.lit .unit) $$ Hloc Hpt' with ⟨Hloc₁, _⟩
  ihave Hloc₁' : ((LLBC.Iris.LLBCGS.locName GF) ↪●MAP Ω₁) $$ [Hloc₁]
  · exact .rfl
  imod LLBC.Iris.pointsToAnon_alloc v₀ hnone₀ $$ Hloc₁' with ⟨Hloc₂, Hpt₀⟩
  ihave Hloc₂' : ((LLBC.Iris.LLBCGS.locName GF) ↪●MAP Ω₂) $$ [Hloc₂]
  · exact .rfl
  imod LLBC.Iris.pointsToAnon_alloc v₁ hnone₁ $$ Hloc₂' with ⟨Hloc₃, Hpt₁⟩
  imodintro; isplitr [Hpt₀ Hpt₁]
  · iexists Ω₂.set (.anon u₁) v₁, m_addr, addrof
    iframe Haddr Hloc₃
    isplitl []
    · ipureintro; refine ⟨fun loc w hg => ?_, hwf.addr_sound⟩
      simp only [LLBC.Iris.RtStateLLBC.set_apply, Ω₂, Ω₁] at hg
      split at hg
      · cases hg; exact hisLLBC.2
      · split at hg
        · cases hg; exact hisLLBC.1
        · split at hg
          · cases hg; rfl
          · exact hwf.loc_isLLBC loc w hg
    · have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
      unfold LLBC.Iris.locCells LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsOpt LLBC.Iris.valCellsNoAddr at hacc
      icases hacc $$ Hcells with ⟨⟨_, Hv⟩, Hclose⟩
      icases Hv with ⟨Hv₀, Hv₁⟩
      ihave Hc₁ : LLBC.Iris.ownStateCells (GF := GF) addrof Ω₁ $$ [Hclose]
      · iapply Hclose; dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]; isplitl []; · itrivial
        · itrivial
      iapply (LLBC.Iris.ownStateCells_insert hnone₁).2
      isplitl [Hv₁]
      · dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt]; isplitl []; · itrivial
        · iexact Hv₁
      · iapply (LLBC.Iris.ownStateCells_insert hnone₀).2
        isplitl [Hv₀]
        · dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt]; isplitl []; · itrivial
          · iexact Hv₀
        · iexact Hc₁
  · iexists u₀, u₁; iframe Hpt₀ Hpt₁

private theorem llbcInv_anon_unwrap_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {u_anon : LLBC.Unnamed} {v₀ : LLBC.Val} {τ₁ : LLBC.Ty} :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (u_anon ↦anon (.left v₀ τ₁)) ={E}=∗
      ∃ u₀ : LLBC.Unnamed, (u₀ ↦anon v₀) := by
  iapply (LLBC.Iris.llbcInv_open hsub)
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  ihave Hpt' : ((LLBC.Iris.LLBCGS.locName GF) ↪◯MAP[LLBC.Iris.RtLoc.anon u_anon] (LLBC.Val.left v₀ τ₁)) $$ [Hpt]
  · unfold LLBC.Iris.pointsToAnon LLBC.Iris.pointsToLoc; iexact Hpt
  icases ghost_map_lookup $$ Hloc Hpt' with %hget
  have hisLLBC := hwf.loc_isLLBC (.anon u_anon) (.left v₀ τ₁) hget
  simp only [LLBC.Val.isLLBC] at hisLLBC
  let Ω₁ := Ω.set (.anon u_anon) (.lit .unit)
  let u₀ := Ω₁.freshAnon
  have hnone₀ : Ω₁ (.anon u₀) = none := Ω₁.get?_freshAnon
  imod ghost_map_update (.lit .unit) $$ Hloc Hpt' with ⟨Hloc₁, _⟩
  ihave Hloc₁' : ((LLBC.Iris.LLBCGS.locName GF) ↪●MAP Ω₁) $$ [Hloc₁]
  · exact .rfl
  imod LLBC.Iris.pointsToAnon_alloc v₀ hnone₀ $$ Hloc₁' with ⟨Hloc₂, Hpt₀⟩
  imodintro; isplitr [Hpt₀]
  · iexists Ω₁.set (.anon u₀) v₀, m_addr, addrof
    iframe Haddr Hloc₂
    isplitl []
    · ipureintro; refine ⟨fun loc w hg => ?_, hwf.addr_sound⟩
      simp only [LLBC.Iris.RtStateLLBC.set_apply, Ω₁] at hg
      split at hg
      · cases hg; exact hisLLBC
      · split at hg
        · cases hg; rfl
        · exact hwf.loc_isLLBC loc w hg
    · have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
      unfold LLBC.Iris.locCells LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsOpt LLBC.Iris.valCellsNoAddr at hacc
      icases hacc $$ Hcells with ⟨⟨_, Hv⟩, Hclose⟩
      ihave Hc₁ : LLBC.Iris.ownStateCells (GF := GF) addrof Ω₁ $$ [Hclose]
      · iapply Hclose; dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]; isplitl []; · itrivial
        · itrivial
      iapply (LLBC.Iris.ownStateCells_insert hnone₀).2
      isplitl [Hv]
      · dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt]; isplitl []; · itrivial
        · iexact Hv
      · iexact Hc₁
  · iexists u₀; iexact Hpt₀

private theorem llbcInv_anon_unwrap_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {u_anon : LLBC.Unnamed} {v₁ : LLBC.Val} {τ₀ : LLBC.Ty} :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (u_anon ↦anon (.right v₁ τ₀)) ={E}=∗
      ∃ u₁ : LLBC.Unnamed, (u₁ ↦anon v₁) := by
  iapply (LLBC.Iris.llbcInv_open hsub)
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  ihave Hpt' : ((LLBC.Iris.LLBCGS.locName GF) ↪◯MAP[LLBC.Iris.RtLoc.anon u_anon] (LLBC.Val.right v₁ τ₀)) $$ [Hpt]
  · unfold LLBC.Iris.pointsToAnon LLBC.Iris.pointsToLoc; iexact Hpt
  icases ghost_map_lookup $$ Hloc Hpt' with %hget
  have hisLLBC := hwf.loc_isLLBC (.anon u_anon) (.right v₁ τ₀) hget
  simp only [LLBC.Val.isLLBC] at hisLLBC
  let Ω₁ := Ω.set (.anon u_anon) (.lit .unit)
  let u₁ := Ω₁.freshAnon
  have hnone₁ : Ω₁ (.anon u₁) = none := Ω₁.get?_freshAnon
  imod ghost_map_update (.lit .unit) $$ Hloc Hpt' with ⟨Hloc₁, _⟩
  ihave Hloc₁' : ((LLBC.Iris.LLBCGS.locName GF) ↪●MAP Ω₁) $$ [Hloc₁]
  · exact .rfl
  imod LLBC.Iris.pointsToAnon_alloc v₁ hnone₁ $$ Hloc₁' with ⟨Hloc₂, Hpt₁⟩
  imodintro; isplitr [Hpt₁]
  · iexists Ω₁.set (.anon u₁) v₁, m_addr, addrof
    iframe Haddr Hloc₂
    isplitl []
    · ipureintro; refine ⟨fun loc w hg => ?_, hwf.addr_sound⟩
      simp only [LLBC.Iris.RtStateLLBC.set_apply, Ω₁] at hg
      split at hg
      · cases hg; exact hisLLBC
      · split at hg
        · cases hg; rfl
        · exact hwf.loc_isLLBC loc w hg
    · have hacc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
      unfold LLBC.Iris.locCells LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsOpt LLBC.Iris.valCellsNoAddr at hacc
      icases hacc $$ Hcells with ⟨⟨_, Hv⟩, Hclose⟩
      ihave Hc₁ : LLBC.Iris.ownStateCells (GF := GF) addrof Ω₁ $$ [Hclose]
      · iapply Hclose; dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt, LLBC.Iris.valCellsNoAddr]; isplitl []; · itrivial
        · itrivial
      iapply (LLBC.Iris.ownStateCells_insert hnone₁).2
      isplitl [Hv]
      · dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt]; isplitl []; · itrivial
        · iexact Hv
      · iexact Hc₁
  · iexists u₁; iexact Hpt₁


/-! #### `toAbs` (Option A): anonymous values carry no outer loans -/

private theorem toabs_valCellsNoAddr_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {addrof : LLBC.Loan → PL.Addr} :
    ∀ (v : LLBC.Val), LLBC.Iris.valCellsNoAddr (GF := GF) addrof v ⊢ ⌜v.hasOuterLoan = Bool.false⌝
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .borrowMut _ _ => by
      iintro _; ipureintro; rfl
  | .pair v₀ v₁ => by
      dsimp only [LLBC.Iris.valCellsNoAddr]
      iintro ⟨H₀, H₁⟩
      icases toabs_valCellsNoAddr_noOuterLoan v₀ $$ H₀ with %h₀
      icases toabs_valCellsNoAddr_noOuterLoan v₁ $$ H₁ with %h₁
      ipureintro; simp [LLBC.Val.hasOuterLoan, h₀, h₁]
  | .left v _ | .right v _ => by
      dsimp only [LLBC.Iris.valCellsNoAddr]
      iintro H; icases toabs_valCellsNoAddr_noOuterLoan v $$ H with %h
      ipureintro; simpa [LLBC.Val.hasOuterLoan] using h
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _ => by
      dsimp only [LLBC.Iris.valCellsNoAddr]; iintro %h; exact h.elim

private theorem toabs_locCells_anon_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {addrof : LLBC.Loan → PL.Addr} {u : LLBC.Unnamed} {v : LLBC.Val} :
    LLBC.Iris.locCells (GF := GF) addrof (.anon u) v ⊢ ⌜v.hasOuterLoan = Bool.false⌝ := by
  dsimp only [LLBC.Iris.locCells, LLBC.Iris.locSizeTok, LLBC.Iris.RtLoc.toAddr?, LLBC.Iris.valCellsOpt]
  iintro ⟨_, H⟩; iapply toabs_valCellsNoAddr_noOuterLoan $$ H

private theorem toabs_llbcInv_anon_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {u : LLBC.Unnamed} {v : LLBC.Val} :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (u ↦anon v) ={E}=∗
      ⌜v.hasOuterLoan = Bool.false⌝ ∗ (u ↦anon v) := by
  iintro #Hinv Hpt
  iapply (LLBC.Iris.llbcInv_open hsub (P := iprop(u ↦anon v))
    (Q := iprop(⌜v.hasOuterLoan = Bool.false⌝ ∗ (u ↦anon v))) ?_) $$ Hinv Hpt
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  ihave Hpt' : ((LLBC.Iris.RtLoc.anon u) ↦llbc v) $$ [Hpt]
  · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hpt' with %hget
  icases (LLBC.Iris.ownStateCells_lookup_acc (GF := GF) (addrof := addrof) hget) $$ Hcells with
    ⟨Hc, Hclose⟩
  icases ((BI.and_intro .rfl toabs_locCells_anon_noOuterLoan).trans BI.persistent_and_sep_mp) $$ Hc
    with ⟨Hc, %hno⟩
  imodintro
  isplitr [Hpt']
  · iexists Ω, m_addr, addrof
    iframe Hloc Haddr
    isplitl []; · ipureintro; exact hwf
    iapply Hclose $$ Hc
  · isplitl []; · ipureintro; exact hno
    dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt'

private theorem OwnValLoanFrac.toabs_hasOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val},
      OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
        ⌜v_llbc.hasOuterLoan = Bool.false → v.hasOuterLoan = Bool.false⌝ := by
  intro f_bor f_loan v; induction v generalizing f_bor f_loan with
  | loanMut ℓ τ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%τ_llbc, %heq, _⟩; subst heq; ipureintro; intro h; simp [LLBC.Val.hasOuterLoan] at h
  | loanShr ℓ w _ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %_, ⟨%_, %heq, _⟩, _⟩; subst heq; ipureintro; intro h
    simp [LLBC.Val.hasOuterLoan] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro h
    simp only [LLBC.Val.hasOuterLoan, Bool.or_eq_false_iff] at h
    simp [Val.hasOuterLoan, g₀ h.1, g₁ h.2]
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %g; ipureintro; intro h
    simpa [Val.hasOuterLoan] using g (by simpa [LLBC.Val.hasOuterLoan] using h)
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %g; ipureintro; intro h
    simpa [Val.hasOuterLoan] using g (by simpa [LLBC.Val.hasOuterLoan] using h)
  | _ => intro _ _; iintro _; ipureintro; intro _; rfl

private theorem toabs_hasOuterLoan_of_noBorrowMutAndLoans {v : Val}
    (h : valHasNoBorrowMutAndLoans v = Bool.true) : v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [valHasNoBorrowMutAndLoans, Val.hasOuterLoan]

/-- Anonymous values never carry loans at outer positions (outside mutable borrows). -/
private theorem toabs_anon_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {u_pl : LLBC.Unnamed} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ (u_pl ↦anon v_llbc) -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv ={E}=∗
      ⌜v.hasOuterLoan = Bool.false⌝ ∗ (u_pl ↦anon v_llbc) ∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv := by
  iintro #Hinv Hpt Hv
  imod (toabs_llbcInv_anon_noOuterLoan hsub) $$ Hinv Hpt with ⟨%hno, Hpt⟩
  icases ((BI.and_intro .rfl OwnValLoanFrac.toabs_hasOuterLoan).trans BI.persistent_and_sep_mp) $$ Hv
    with ⟨Hv, %himp⟩
  imodintro; isplitl []; · ipureintro; exact himp hno
  iframe Hpt Hv
private theorem llbcVal_update_update_same {v : LLBC.Val} {vh : LLBC.ValHole} {a v₁ b v₂ : LLBC.Val}
    (h₁ : v.update vh a = some v₁) (h₂ : v₁.update vh b = some v₂) :
    v.update vh b = some v₂ := by
  induction vh generalizing a v₁ b v₂ with
  | here => cases h₁; exact h₂
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.update] at h₁ h₂ ⊢
    all_goals split at h₁ <;> try cases h₁
    all_goals
      rename_i heq
      obtain ⟨v', hv', hlk⟩ := LLBC.Val.update_lookup_self v vh heq _
      rw [h₁] at hv'; cases hv'
      split at h₂ <;> try cases h₂
      rename_i heq2
      rw [hlk] at heq2; cases heq2
      exact ih h₁ h₂

private theorem reconstructVal?_of_empty {w : Val} {hv : HLLC.Val}
    {table : List ((Loan × HLLC.Ty) × HLLC.Val)} (hem : w.activeLoansMut = []) :
    reconstructVal? w hv table = some hv := by
  induction w with
  | pair v₀ v₁ => simp [Val.activeLoansMut] at hem; simp [reconstructVal?, hem]
  | left v₀ _ => simp [Val.activeLoansMut] at hem; simp [reconstructVal?, hem]
  | right v₁ _ => simp [Val.activeLoansMut] at hem; simp [reconstructVal?, hem]
  | loanMut _ _ => simp [Val.activeLoansMut] at hem
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.activeLoansMut] at hem; exact ih hem
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

private theorem reconstructVal?_congr_table :
    ∀ {w : Val} {hv : HLLC.Val} {t₁ t₂ : List ((Loan × HLLC.Ty) × HLLC.Val)},
      (∀ p ∈ w.activeLoansMutTyped, lookupLoanVal t₁ p = lookupLoanVal t₂ p) →
      reconstructVal? w hv t₁ = reconstructVal? w hv t₂ := by
  intro w; induction w with
  | loanMut ℓ τ =>
    intro hv t₁ t₂ hcon
    simp only [reconstructVal?]
    exact congrArg some (hcon _ (by simp [Val.activeLoansMutTyped]))
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv t₁ t₂ hcon
    simp only [reconstructVal?]; split
    · rfl
    · cases hv with
      | pair hv₀ hv₁ =>
        dsimp only
        rw [ih₀ (fun p hp => hcon p (by simp [Val.activeLoansMutTyped, hp])),
          ih₁ (fun p hp => hcon p (by simp [Val.activeLoansMutTyped, hp]))]
      | _ => rfl
  | left v₀ _ ih =>
    intro hv t₁ t₂ hcon; simp only [reconstructVal?]; split
    · rfl
    · cases hv with
      | inl hv₀ => dsimp only; rw [ih (fun p hp => hcon p (by simp [Val.activeLoansMutTyped, hp]))]
      | _ => rfl
  | right v₁ _ ih =>
    intro hv t₁ t₂ hcon; simp only [reconstructVal?]; split
    · rfl
    · cases hv with
      | inr hv₁ => dsimp only; rw [ih (fun p hp => hcon p (by simp [Val.activeLoansMutTyped, hp]))]
      | _ => rfl
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro hv t₁ t₂ hcon; exact ih fun p hp => hcon p (by simp [Val.activeLoansMutTyped, hp])
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro _ _ _ _; rfl

private theorem activeLoansMutTyped_eq_map_tys (w : Val) :
    w.activeLoansMutTyped = (activeLoanMutTys w).map toTypedSlot := by
  induction w <;> simp [Val.activeLoansMutTyped, activeLoanMutTys, toTypedSlot, *]

private theorem activeLoansMut_length_eq (w : Val) :
    w.activeLoansMut.length = w.activeLoansMutTyped.length := by
  induction w <;> simp [Val.activeLoansMut, Val.activeLoansMutTyped, *]


/-- Pure HLLC shape of a value, looking through shared loans and mutable borrows. -/
private def toabsShape : Val → HLLC.Val → Prop
  | .left v _, .inl hv => toabsShape v hv
  | .right v _, .inr hv => toabsShape v hv
  | .pair a b, .pair ha hb => toabsShape a ha ∧ toabsShape b hb
  | .loanShr _ v, hv => toabsShape v hv
  | .borrowMut _ v, hv => toabsShape v hv
  | .left _ _, _ | .right _ _, _ | .pair _ _, _ => False
  | _, _ => True

private theorem OwnShrPayload.toabs_shape {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {q : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val},
      OwnShrPayload (GF := GF) L S ρ q a f_bor f_loan v v_llbc hv ⊢ ⌜toabsShape v hv⌝ := by
  intro q a f_bor f_loan v; induction v generalizing q a f_bor f_loan with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, %hv₁, %_, %_, %_, %_, ⟨_, %hhv, _⟩, H₀, H₁⟩
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; subst hhv; exact ⟨h₀, h₁⟩
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, _, H, _⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, _, H, _⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | loanShr ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %_, %_, _, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | borrowMut ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, _, _, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | _ => intro _ _; iintro _; ipureintro; trivial

private theorem OwnValLoanFrac.toabs_shape {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val},
      OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ ⌜toabsShape v hv⌝ := by
  intro f_bor f_loan v; induction v generalizing f_bor f_loan with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, %hv₁, %_, %_, %_, %_, ⟨_, %hhv, _⟩, H₀, H₁⟩
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; subst hhv; exact ⟨h₀, h₁⟩
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, H⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, H⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | loanShr ℓ w _ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %_, _, _, H⟩
    icases OwnShrPayload.toabs_shape $$ H with %h; ipureintro; exact h
  | borrowMut ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | _ => intro _ _; iintro _; ipureintro; trivial

private theorem toabs_reconstructVal?_of_shape (table : List ((Loan × HLLC.Ty) × HLLC.Val)) :
    ∀ {w : Val} {hv : HLLC.Val}, toabsShape w hv → ∃ hv_out, reconstructVal? w hv table = some hv_out := by
  intro w; induction w with
  | loanMut ℓ τ => intro _ _; exact ⟨_, rfl⟩
  | left v₀ τ₁ ih =>
    intro hv h
    cases hv with
    | inl hv₀ =>
      obtain ⟨hv₀', hr⟩ := ih (hv := hv₀) h
      refine ⟨.inl hv₀', ?_⟩
      simp only [reconstructVal?]; split
      · rename_i hem; rw [reconstructVal?_of_empty (List.isEmpty_iff.mp hem)] at hr; cases hr; rfl
      · simp [hr]
    | _ => exact h.elim
  | right v₁ τ₀ ih =>
    intro hv h
    cases hv with
    | inr hv₁ =>
      obtain ⟨hv₁', hr⟩ := ih (hv := hv₁) h
      refine ⟨.inr hv₁', ?_⟩
      simp only [reconstructVal?]; split
      · rename_i hem; rw [reconstructVal?_of_empty (List.isEmpty_iff.mp hem)] at hr; cases hr; rfl
      · simp [hr]
    | _ => exact h.elim
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv h
    cases hv with
    | pair hv₀ hv₁ =>
      obtain ⟨hv₀', hr₀⟩ := ih₀ (hv := hv₀) h.1
      obtain ⟨hv₁', hr₁⟩ := ih₁ (hv := hv₁) h.2
      refine ⟨.pair hv₀' hv₁', ?_⟩
      simp only [reconstructVal?]; split
      · rename_i hem; simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hem
        rw [reconstructVal?_of_empty hem.1] at hr₀; rw [reconstructVal?_of_empty hem.2] at hr₁
        cases hr₀; cases hr₁; rfl
      · simp [hr₀, hr₁, pairHLLCOpt]
    | _ => exact h.elim
  | loanShr _ _ ih | borrowMut _ _ ih => intro hv h; exact ih h
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro hv _; exact ⟨hv, rfl⟩

/-- Ending all loans of a loan-carrying, borrow-free value `w` stored at hole `vh` of an anonymous
    LLBC cell: mutable loans consume their `absMutLoanInputs`, shared loans consume their pool
    tokens (taken from `shrTokBag L S F ls`) and are ended in LLBC (`reorg_endSharedLoan`). -/
private theorem toabs_resolve {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {u_anon : LLBC.Unnamed} {ls : List Loan}
    (hls : ls.Nodup) :
    ∀ {w : Val} {fb fl F : FracMap} {w_llbc : LLBC.Val} {hv_u : HLLC.Val}
      {v_outer : LLBC.Val} {vh : LLBC.ValHole} {loanHVs : List HLLC.Val},
      w.hasNoBorrowsOrBot = Bool.true → w.isEnvVal = Bool.true →
      ((w.activeLoansMutTyped.map Prod.fst).Nodup) →
      (∀ ℓ, w.countLoanShr ℓ ≤ 1) →
      (∀ ℓ, w.containsLoanShr ℓ = Bool.true → F ℓ = fl ℓ) →
      (∀ ℓ, (F ℓ).isSome = Bool.true → ℓ ∈ ls) →
      v_outer.lookup vh = some w_llbc →
      vh.insideSharedValue = Bool.false →
      loanHVs.length = w.activeLoansMutTyped.length →
      LLBC.Iris.LLBCInv -∗
      absMutLoanInputs (GF := GF) L (activeLoanMutTys w) loanHVs -∗
      shrTokBag L S F ls -∗
      OwnValLoanFrac L S ρ fb fl w w_llbc hv_u -∗
      (u_anon ↦anon v_outer) ={E}=∗
      ∃ v_outer' w_out_llbc hv_out,
        ⌜reconstructVal? w hv_u (w.activeLoansMutTyped.zip loanHVs) = some hv_out ∧
         v_outer.update vh w_out_llbc = some v_outer' ∧
         OwnPlainValTy w.ty w_out_llbc hv_out⌝ ∗
        shrTokBag L S (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else F ℓ) ls ∗
        (u_anon ↦anon v_outer') := by
  intro w; induction w with
  | lit l =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs _ _ _ _ _ _ hlook _ _
    iintro _ _ Hbag Hv Hpt
    dsimp only [OwnValLoanFrac]; icases Hv with %h
    obtain ⟨hvl, hhv, _⟩ := h
    subst hvl; subst hhv
    have hF : (fun ℓ => if (Val.lit l).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists v_outer, .lit (toLLBCLit l), .lit (toLLBCLit l)
    isplitl []
    · ipureintro; refine ⟨rfl, llbcVal_update_self_of_lookup hlook, ?_⟩
      cases l <;> simp [Val.ty, toLLBCLit] <;> constructor
    iframe Hbag Hpt
  | sym σ τ =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs _ _ _ _ _ _ hlook _ _
    iintro _ _ Hbag Hv Hpt
    dsimp only [OwnValLoanFrac]; icases Hv with %h
    have hF : (fun ℓ => if (Val.sym σ τ).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists v_outer, w_llbc, hv_u
    isplitl []; · ipureintro; exact ⟨rfl, llbcVal_update_self_of_lookup hlook, h.2.1⟩
    iframe Hbag Hpt
  | loanMut ℓ τ =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs _ _ _ _ _ _ hlook hns hlen
    have hF : (fun ℓ' => if (Val.loanMut ℓ τ).containsLoanShr ℓ' = Bool.true then none else F ℓ') = F := by
      funext ℓ'; simp [Val.containsLoanShr]
    rw [hF]
    cases loanHVs with
    | nil => cases hlen
    | cons hv₀ rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        iintro #Hinv Hmut Hbag Hv Hpt
        dsimp only [OwnValLoanFrac]; icases Hv with ⟨%τ_llbc, %h⟩
        obtain ⟨hvl, hsz, _⟩ := h
        subst hvl
        dsimp only [activeLoanMutTys, absMutLoanInputs]
        icases Hmut with ⟨⟨%u_bor, %v_i_llbc, Hpt_bor, %hp⟩, _⟩
        obtain ⟨v_outer', hupd, _⟩ := LLBC.Val.update_lookup_self v_outer vh hlook v_i_llbc
        let τ_bot := LLBC.Ty.refMut 0 (toLLBCTy τ)
        have hbl : LLBC.Val.lookup (.borrowMut (L ℓ) v_i_llbc) .here = some (.borrowMut (L ℓ) v_i_llbc) := rfl
        have hbu : LLBC.Val.update (.borrowMut (L ℓ) v_i_llbc) .here (.bot τ_bot) = some (.bot τ_bot) := rfl
        ihave Hpt_outer : ((LLBC.Iris.RtLoc.anon u_anon) ↦llbc v_outer) $$ [Hpt]
        · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
        ihave Hpt_b : ((LLBC.Iris.RtLoc.anon u_bor) ↦llbc (.borrowMut (L ℓ) v_i_llbc)) $$ [Hpt_bor]
        · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt_bor
        imod (LLBC.Iris.reorg_endMutBorrow hsub hlook hbl hupd hbu
          (hp.sizeof_eq.trans hsz.symm) rfl hns rfl) $$ Hinv Hpt_outer Hpt_b with ⟨Hpt_new, _⟩
        imodintro; iexists v_outer', v_i_llbc, hv₀
        isplitl []
        · ipureintro
          exact ⟨by simp [reconstructVal?, lookupLoanVal, Val.activeLoansMutTyped], hupd, hp⟩
        iframe Hbag
        dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt_new
  | left v₀ τ₁ ih =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs hnb henv hnd hcnt hF hcov hlook hns hlen
    iintro #Hinv Hmut Hbag Hv Hpt
    dsimp only [OwnValLoanFrac]
    icases Hv with ⟨%v₀_llbc, %τ₁_llbc, %hv₀, %h, Hv₀⟩
    obtain ⟨hvl, hsz, hhv⟩ := h
    subst hvl; subst hhv
    have hlook₀ : v_outer.lookup (.step vh .left) = some v₀_llbc := by simp [LLBC.Val.lookup, hlook]
    have hns₀ : (LLBC.ValHole.step vh .left).insideSharedValue = Bool.false := hns
    ihave Hmut₀ : absMutLoanInputs (GF := GF) L (activeLoanMutTys v₀) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (fl := fl) (F := F) hnb henv hnd (fun ℓ => hcnt ℓ)
      (fun ℓ h => hF ℓ h) hcov hlook₀ hns₀ hlen) $$ Hinv Hmut₀ Hbag Hv₀ Hpt with
      ⟨%v_outer', %w₀_out, %hv₀_out, %hres, Hbag', Hpt'⟩
    obtain ⟨hrec₀, hupd₀, hp₀⟩ := hres
    have hupd : v_outer.update vh (.left w₀_out τ₁_llbc) = some v_outer' := by
      simpa [LLBC.Val.update, hlook] using hupd₀
    have hrec : reconstructVal? (.left v₀ τ₁) (.inl hv₀)
        ((Val.left v₀ τ₁).activeLoansMutTyped.zip loanHVs) = some (.inl hv₀_out) := by
      simp only [reconstructVal?, Val.activeLoansMutTyped]; split
      · rename_i hem; rw [List.isEmpty_iff] at hem
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero
          (by rw [hlen, Val.activeLoansMutTyped, ← activeLoansMut_length_eq, hem]; rfl)
        subst hnil; rw [reconstructVal?_of_empty hem] at hrec₀; cases hrec₀; rfl
      · simp [hrec₀]
    have hFeq : (fun ℓ => if v₀.containsLoanShr ℓ = Bool.true then none else F ℓ) =
        (fun ℓ => if (Val.left v₀ τ₁).containsLoanShr ℓ = Bool.true then none else F ℓ) := rfl
    imodintro; iexists v_outer', .left w₀_out τ₁_llbc, .inl hv₀_out
    isplitl []; · ipureintro; exact ⟨hrec, hupd, .left hp₀ hsz⟩
    rw [← hFeq]; iframe Hbag' Hpt'
  | right v₁ τ₀ ih =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs hnb henv hnd hcnt hF hcov hlook hns hlen
    iintro #Hinv Hmut Hbag Hv Hpt
    dsimp only [OwnValLoanFrac]
    icases Hv with ⟨%v₁_llbc, %τ₀_llbc, %hv₁, %h, Hv₁⟩
    obtain ⟨hvl, hsz, hhv⟩ := h
    subst hvl; subst hhv
    have hlook₁ : v_outer.lookup (.step vh .right) = some v₁_llbc := by simp [LLBC.Val.lookup, hlook]
    have hns₁ : (LLBC.ValHole.step vh .right).insideSharedValue = Bool.false := hns
    ihave Hmut₁ : absMutLoanInputs (GF := GF) L (activeLoanMutTys v₁) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (fl := fl) (F := F) hnb henv hnd (fun ℓ => hcnt ℓ)
      (fun ℓ h => hF ℓ h) hcov hlook₁ hns₁ hlen) $$ Hinv Hmut₁ Hbag Hv₁ Hpt with
      ⟨%v_outer', %w₁_out, %hv₁_out, %hres, Hbag', Hpt'⟩
    obtain ⟨hrec₁, hupd₁, hp₁⟩ := hres
    have hupd : v_outer.update vh (.right w₁_out τ₀_llbc) = some v_outer' := by
      simpa [LLBC.Val.update, hlook] using hupd₁
    have hrec : reconstructVal? (.right v₁ τ₀) (.inr hv₁)
        ((Val.right v₁ τ₀).activeLoansMutTyped.zip loanHVs) = some (.inr hv₁_out) := by
      simp only [reconstructVal?, Val.activeLoansMutTyped]; split
      · rename_i hem; rw [List.isEmpty_iff] at hem
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero
          (by rw [hlen, Val.activeLoansMutTyped, ← activeLoansMut_length_eq, hem]; rfl)
        subst hnil; rw [reconstructVal?_of_empty hem] at hrec₁; cases hrec₁; rfl
      · simp [hrec₁]
    have hFeq : (fun ℓ => if v₁.containsLoanShr ℓ = Bool.true then none else F ℓ) =
        (fun ℓ => if (Val.right v₁ τ₀).containsLoanShr ℓ = Bool.true then none else F ℓ) := rfl
    imodintro; iexists v_outer', .right w₁_out τ₀_llbc, .inr hv₁_out
    isplitl []; · ipureintro; exact ⟨hrec, hupd, .right hp₁ hsz⟩
    rw [← hFeq]; iframe Hbag' Hpt'
  | pair v₀ v₁ ih₀ ih₁ =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs hnb henv hnd hcnt hF hcov hlook hns hlen
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    simp only [Val.activeLoansMutTyped, List.map_append, List.nodup_append] at hnd
    iintro #Hinv Hmut Hbag Hv Hpt
    dsimp only [OwnValLoanFrac]
    icases Hv with ⟨%v₀_llbc, %v₁_llbc, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %h, Hv₀, Hv₁⟩
    obtain ⟨hvl, hhv, _, hfl⟩ := h
    subst hvl; subst hhv
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv₀
      with ⟨Hv₀, %hfl₀⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv₁
      with ⟨Hv₁, %hfl₁⟩
    have hcnt₀ : ∀ ℓ, v₀.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hcnt₁ : ∀ ℓ, v₁.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hdisj : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.true → v₁.containsLoanShr ℓ = Bool.false := fun ℓ h₀ => by
      have h := hcnt ℓ; simp only [Val.countLoanShr] at h
      have p₀ := Val.containsLoanShr_iff_countLoanShr_pos.mp h₀
      cases h₁ : v₁.containsLoanShr ℓ
      · rfl
      · have p₁ := Val.containsLoanShr_iff_countLoanShr_pos.mp h₁; omega
    have hnone : ∀ {fl' : FracMap} {v' : Val} (hfl' : ∀ ℓ, (fl' ℓ).isSome = v'.containsLoanShr ℓ) ℓ,
        v'.containsLoanShr ℓ = Bool.false → fl' ℓ = none := fun hfl' ℓ h => by
      have := hfl' ℓ; rw [h] at this; exact Option.not_isSome_iff_eq_none.mp (by simp [this])
    have hF₀ : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.true → F ℓ = fl₀ ℓ := fun ℓ h₀ => by
      rw [hF ℓ (by simp [Val.containsLoanShr, h₀]), hfl, FracMap.add_apply,
        hnone hfl₁ ℓ (hdisj ℓ h₀), optQpAdd_none_right]
    have hF₁ : ∀ ℓ, v₁.containsLoanShr ℓ = Bool.true →
        (fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ = fl₁ ℓ := fun ℓ h₁ => by
      have h₀ : v₀.containsLoanShr ℓ = Bool.false := by
        cases h : v₀.containsLoanShr ℓ
        · rfl
        · rw [hdisj ℓ h] at h₁; cases h₁
      simp only [h₀, Bool.false_eq_true, ↓reduceIte]
      rw [hF ℓ (by simp [Val.containsLoanShr, h₁]), hfl, FracMap.add_apply, hnone hfl₀ ℓ h₀,
        optQpAdd_none_left]
    have hcov₁ : ∀ ℓ, ((fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ).isSome =
        Bool.true → ℓ ∈ ls := fun ℓ h => by
      simp only at h; split at h
      · simp at h
      · exact hcov ℓ h
    let hvs₀ := loanHVs.take v₀.activeLoansMutTyped.length
    let hvs₁ := loanHVs.drop v₀.activeLoansMutTyped.length
    have hsplit : loanHVs = hvs₀ ++ hvs₁ := (List.take_append_drop _ _).symm
    have hlen₀ : hvs₀.length = v₀.activeLoansMutTyped.length :=
      List.length_take_of_le (by rw [hlen]; simp [Val.activeLoansMutTyped])
    have hlen₁ : hvs₁.length = v₁.activeLoansMutTyped.length := by
      have h := congrArg List.length hsplit; rw [hlen, List.length_append, hlen₀] at h
      simp only [Val.activeLoansMutTyped, List.length_append] at h; omega
    let slotSep : (Loan × Ty) → HLLC.Val → IProp GF := fun p hv => iprop(∃ (u_pl : LLBC.Unnamed)
      (v_llbc : LLBC.Val), (u_pl ↦anon (.borrowMut (L p.1) v_llbc)) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
    ihave Hmut_sl : slotListSep slotSep (activeLoanMutTys v₀ ++ activeLoanMutTys v₁) (hvs₀ ++ hvs₁) $$ [Hmut]
    · rw [← hsplit, ← absMutLoanInputs_eq_slotListSep]
      simp only [activeLoanMutTys]; iexact Hmut
    icases (slotListSep_append slotSep (by rw [hlen₀, activeLoansMutTyped_eq_map_tys, List.length_map])).1
      $$ Hmut_sl with ⟨Hmut₀, Hmut₁⟩
    ihave Hmut₀' : absMutLoanInputs (GF := GF) L (activeLoanMutTys v₀) hvs₀ $$ [Hmut₀]
    · rw [absMutLoanInputs_eq_slotListSep]; iexact Hmut₀
    ihave Hmut₁' : absMutLoanInputs (GF := GF) L (activeLoanMutTys v₁) hvs₁ $$ [Hmut₁]
    · rw [absMutLoanInputs_eq_slotListSep]; iexact Hmut₁
    have hlook₀ : v_outer.lookup (.step vh .fst) = some v₀_llbc := by simp [LLBC.Val.lookup, hlook]
    imod (ih₀ (fb := fb₀) (fl := fl₀) (F := F) hnb.1 henv.1 hnd.1 hcnt₀ hF₀ hcov hlook₀ hns hlen₀) $$
      Hinv Hmut₀' Hbag Hv₀ Hpt with ⟨%v_outer₁, %w₀_out, %hv₀_out, %hres₀, Hbag₁, Hpt₁⟩
    obtain ⟨hrec₀, hupd₀, hp₀⟩ := hres₀
    have hupd₀' : v_outer.update vh (.pair w₀_out v₁_llbc) = some v_outer₁ := by
      simpa [LLBC.Val.update, hlook] using hupd₀
    obtain ⟨v_w, hu_w, hlk₁⟩ := LLBC.Val.update_lookup_self v_outer vh hlook (.pair w₀_out v₁_llbc)
    rw [hupd₀'] at hu_w; cases hu_w
    have hlook₁ : v_outer₁.lookup (.step vh .snd) = some v₁_llbc := by simp [LLBC.Val.lookup, hlk₁]
    imod (ih₁ (fb := fb₁) (fl := fl₁) (F := fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ')
      hnb.2 henv.2 hnd.2.1 hcnt₁ hF₁ hcov₁ hlook₁ hns hlen₁) $$
      Hinv Hmut₁' Hbag₁ Hv₁ Hpt₁ with ⟨%v_outer₂, %w₁_out, %hv₁_out, %hres₁, Hbag₂, Hpt₂⟩
    obtain ⟨hrec₁, hupd₁, hp₁⟩ := hres₁
    have hupd₁' : v_outer₁.update vh (.pair w₀_out w₁_out) = some v_outer₂ := by
      simpa [LLBC.Val.update, hlk₁] using hupd₁
    have hupd := llbcVal_update_update_same hupd₀' hupd₁'
    have hrec : reconstructVal? (.pair v₀ v₁) (.pair hv₀ hv₁)
        ((Val.pair v₀ v₁).activeLoansMutTyped.zip loanHVs) = some (.pair hv₀_out hv₁_out) := by
      rw [hsplit]; simp only [Val.activeLoansMutTyped]; rw [List.zip_append hlen₀.symm]
      let t₀ := v₀.activeLoansMutTyped.zip hvs₀; let t₁ := v₁.activeLoansMutTyped.zip hvs₁
      have hc₀ : reconstructVal? v₀ hv₀ (t₀ ++ t₁) = some hv₀_out := by
        refine (reconstructVal?_congr_table fun p hp => ?_).trans hrec₀
        exact lookupLoanVal_append_of_mem (by rw [List.map_fst_zip (Nat.le_of_eq hlen₀.symm)]; exact hp)
      have hc₁ : reconstructVal? v₁ hv₁ (t₀ ++ t₁) = some hv₁_out := by
        refine (reconstructVal?_congr_table fun p hp => ?_).trans hrec₁
        refine lookupLoanVal_append_of_not_mem (fun hm => ?_)
        rw [show t₀.map (fun e => e.1.1) = (t₀.map Prod.fst).map Prod.fst from (List.map_map).symm,
          List.map_fst_zip (Nat.le_of_eq hlen₀.symm)] at hm
        exact hnd.2.2 p.1 hm p.1 (List.mem_map_of_mem hp) rfl
      simp only [reconstructVal?]; split
      · rename_i hem; simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hem
        have hn₀ : hvs₀ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen₀, ← activeLoansMut_length_eq, hem.1]; rfl)
        have hn₁ : hvs₁ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen₁, ← activeLoansMut_length_eq, hem.2]; rfl)
        rw [hn₀, reconstructVal?_of_empty hem.1] at hrec₀; rw [hn₁, reconstructVal?_of_empty hem.2] at hrec₁
        cases hrec₀; cases hrec₁; rfl
      · dsimp only [t₀, t₁] at hc₀ hc₁; rw [hc₀, hc₁]; rfl
    have hFeq : (fun ℓ => if v₁.containsLoanShr ℓ = Bool.true then none else
          (fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ) =
        (fun ℓ => if (Val.pair v₀ v₁).containsLoanShr ℓ = Bool.true then none else F ℓ) := by
      funext ℓ; simp only [Val.containsLoanShr]
      rcases Bool.eq_false_or_eq_true (v₀.containsLoanShr ℓ) with h₀ | h₀ <;>
        rcases Bool.eq_false_or_eq_true (v₁.containsLoanShr ℓ) with h₁ | h₁ <;> simp [h₀, h₁]
    imodintro; iexists v_outer₂, .pair w₀_out w₁_out, .pair hv₀_out hv₁_out
    isplitl []; · ipureintro; exact ⟨hrec, hupd, .pair hp₀ hp₁⟩
    rw [← hFeq]; iframe Hbag₂ Hpt₂
  | loanShr ℓ x ih =>
    intro fb fl F w_llbc hv_u v_outer vh loanHVs hnb henv hnd hcnt hF hcov hlook hns hlen
    iintro #Hinv Hmut Hbag Hv Hpt
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv
      with ⟨Hv, %hfl⟩
    have hcont : (Val.loanShr ℓ x).containsLoanShr ℓ = Bool.true := by simp [Val.containsLoanShr]
    have hFℓ : F ℓ = fl ℓ := hF ℓ hcont
    obtain ⟨q, hq⟩ : ∃ q, fl ℓ = some q := Option.isSome_iff_exists.mp (by rw [hfl ℓ]; exact hcont)
    have hmem : ℓ ∈ ls := hcov ℓ (by rw [hFℓ, hq]; rfl)
    icases (shrTokBag_extract_single L S (hFℓ.trans hq) hmem hls).1 $$ Hbag with ⟨Htok, Hbag'⟩
    have hcnt_node : (Val.loanShr ℓ x).countLoanShr ℓ ≤ 1 := hcnt ℓ
    ihave Htok' : optShrTok L S ℓ (fl ℓ) $$ [Htok]
    · rw [hq]; iexact Htok
    icases (OwnValLoanFrac.end_top_loanShr_at_hole (v := .loanShr ℓ x) (w := x) (v' := x)
      (vh := .here) rfl rfl rfl hcnt_node) $$ Htok' Hv with
      ⟨%x_llbc, %v_llbc', %a, %hlk, _, Hshr, Hx⟩
    obtain ⟨hll, hlu⟩ := hlk
    have hw_eq : w_llbc = .loanShr (L ℓ) x_llbc := by
      simpa [toLLBCValHole, LLBC.Val.lookup] using hll
    subst hw_eq
    have hv'_eq : v_llbc' = x_llbc := by
      simp only [toLLBCValHole, LLBC.Val.update] at hlu; exact (Option.some.inj hlu).symm
    subst hv'_eq
    obtain ⟨v_outer₁, hupd₁, hlook₁⟩ := LLBC.Val.update_lookup_self v_outer vh hlook v_llbc'
    ihave Hpt_outer : ((LLBC.Iris.RtLoc.anon u_anon) ↦llbc v_outer) $$ [Hpt]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
    imod (LLBC.Iris.reorg_endSharedLoan hsub hlook hupd₁ hns) $$ Hinv Hpt_outer Hshr with Hpt₁
    ihave Hpt₁' : (u_anon ↦anon v_outer₁) $$ [Hpt₁]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt₁
    have hxF : ∀ ℓ', x.containsLoanShr ℓ' = Bool.true →
        (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ' =
        (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else fl ℓ'') ℓ' := fun ℓ' h => by
      simp only; split
      · rfl
      · exact hF ℓ' (by simp [Val.containsLoanShr, h])
    have hxcov : ∀ ℓ', ((fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ').isSome = Bool.true →
        ℓ' ∈ ls := fun ℓ' h => by
      simp only at h; split at h
      · simp at h
      · exact hcov ℓ' h
    ihave Hmut' : absMutLoanInputs (GF := GF) L (activeLoanMutTys x) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (hv_u := hv_u) (fl := fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else fl ℓ'')
      (F := fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'')
      hnb henv hnd (fun ℓ' => by have := hcnt ℓ'; simp only [Val.countLoanShr] at this; omega)
      hxF hxcov hlook₁ hns hlen) $$ Hinv Hmut' Hbag' Hx Hpt₁' with
      ⟨%v_outer', %w_out, %hv_out, %hres, Hbag'', Hpt'⟩
    obtain ⟨hrec, hupd, hp⟩ := hres
    have hFeq : (fun ℓ' => if x.containsLoanShr ℓ' = Bool.true then none else
          (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ') =
        (fun ℓ' => if (Val.loanShr ℓ x).containsLoanShr ℓ' = Bool.true then none else F ℓ') := by
      funext ℓ'; simp only [Val.containsLoanShr]
      by_cases h : ℓ' = ℓ
      · subst h; simp
      · simp [h]
    imodintro; iexists v_outer', w_out, hv_out
    isplitl []; · ipureintro; exact ⟨hrec, llbcVal_update_update_same hupd₁ hupd, hp⟩
    rw [← hFeq]; iframe Hbag'' Hpt'
  | bot _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    intro _ _ _ _ _ _ _ _ hnb; cases hnb
  | ignored _ =>
    intro _ _ _ _ _ _ _ _ _ henv; cases henv

private theorem toabs_noBor_props {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.activeBorrowsMut = [] ∧ activeBorrowMutTys v = [] ∧ (∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    absValNoNestedRef v = Bool.true := by
  refine ⟨?_, ?_, fun ℓ => ?_, ?_⟩ <;>
    induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.activeBorrowsMut, activeBorrowMutTys,
      valContainsBorrowShrRes, absValNoNestedRef]

private theorem toabs_plain_props {v : Val} {ℓ : Loan} (h : v.isPlainVal = Bool.true) :
    absValNoNestedRef v = Bool.true ∧ v.containsLoanShr ℓ = Bool.false := by
  refine ⟨?_, ?_⟩ <;> induction v <;> simp_all [Val.isPlainVal, absValNoNestedRef, Val.containsLoanShr]

private theorem ToAbs.toabs_activeLoanMutTys_eq {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap activeLoanMutTys = activeLoanMutTys w := by
  induction h with
  | empty hp =>
    have hem : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → activeLoanMutTys v = [] := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]
    simp [hem _ hp]
  | plain _ _ hp =>
    have hem : ∀ v : Val, v.isPlainVal = Bool.true → activeLoanMutTys v = [] := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, activeLoanMutTys]
    simp [hem _ hp]
  | sumLeft _ ih => exact ih hnb
  | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2, activeLoanMutTys]
  | mutLoan | sharedLoan => simp [activeLoanMutTys]
  | sharedBorrow | mutBorrow => cases hnb

private theorem ToAbs.toabs_activeLoansMutTyped_eq {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped = w.activeLoansMutTyped := by
  induction h with
  | empty hp =>
    have hem : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.activeLoansMutTyped = [] := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutTyped]
    simp [hem _ hp]
  | plain _ _ hp =>
    have hem : ∀ v : Val, v.isPlainVal = Bool.true → v.activeLoansMutTyped = [] := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMutTyped]
    simp [hem _ hp]
  | sumLeft _ ih => exact ih hnb
  | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2, Val.activeLoansMutTyped]
  | mutLoan | sharedLoan => simp [Val.activeLoansMutTyped]
  | sharedBorrow | mutBorrow => cases hnb

private theorem ToAbs.toabs_borrows_of_noBor {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMut = [] ∧
    (As.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = [] ∧
    (∀ B ∈ As, ∀ v ∈ B.vals, ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    (∀ B ∈ As, ∀ v ∈ B.vals, absValNoNestedRef v = Bool.true) := by
  induction h with
  | empty _ => simp
  | plain _ _ hp =>
    have hb : ∀ v : Val, v.isPlainVal = Bool.true → v.hasNoBorrowsOrBot = Bool.true := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrowsOrBot]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := toabs_noBor_props (hb _ hp)
    refine ⟨by simp [h₁], by simp [h₂], ?_, ?_⟩ <;>
      intro B hB v hv <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv <;> subst hv
    · exact h₃
    · exact h₄
  | mutLoan =>
    refine ⟨by simp [Val.activeBorrowsMut], by simp [activeBorrowMutTys], ?_, ?_⟩ <;>
      intro B hB v hv <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv <;> subst hv
    · intro ℓ; rfl
    · rfl
  | sharedLoan _ _ ℓ v =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := toabs_noBor_props (v := v) (by simpa [Val.hasNoBorrowsOrBot] using hnb)
    refine ⟨by simp [Val.activeBorrowsMut, h₁], by simp [activeBorrowMutTys, h₂], ?_, ?_⟩ <;>
      intro B hB v' hv' <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv' <;> subst hv'
    · intro ℓ'; simpa [valContainsBorrowShrRes] using h₃ ℓ'
    · simpa [absValNoNestedRef] using h₄
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    obtain ⟨a₁, a₂, a₃, a₄⟩ := ihl hnb.1; obtain ⟨b₁, b₂, b₃, b₄⟩ := ihr hnb.2
    refine ⟨by simp [List.flatMap_append, a₁, b₁], by simp [List.flatMap_append, a₂, b₂], ?_, ?_⟩ <;>
      intro B hB <;> rcases List.mem_append.mp hB with hl | hr
    · exact a₃ B hl
    · exact b₃ B hr
    · exact a₄ B hl
    · exact b₄ B hr
  | sharedBorrow | mutBorrow => cases hnb

private theorem ToAbs.toabs_noNestedRef {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hno : v.hasOuterLoan = Bool.false) :
    ∀ A ∈ As, ∀ x ∈ A.vals, absValNoNestedRef x = Bool.true := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ hp =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hx; subst hx
    exact (toabs_plain_props (ℓ := default) hp).1
  | sharedBorrow =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hx; subst hx; rfl
  | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hno
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hno)
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl hno.1 A hl
    · exact ihr hno.2 A hr
  | mutBorrow _ _ hnoBorBot hinner _ _ _ =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx'
      exact (ToAbs.toabs_borrows_of_noBor hinner hnoBorBot).2.2.2 B hB x hxB

private theorem ToAbs.toabs_containsLoanShr_mem {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.true → ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
  induction h with
  | empty hp =>
    intro hc; exfalso
    have : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.containsLoanShr ℓ = Bool.false := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
    rw [this _ hp] at hc; cases hc
  | plain _ _ hp => intro hc; rw [(toabs_plain_props (ℓ := ℓ) hp).2] at hc; cases hc
  | sharedBorrow | mutLoan => intro hc; simp [Val.containsLoanShr] at hc
  | sharedLoan =>
    intro hc; exact ⟨_, List.mem_singleton_self _, by simp [RegionAbs.containsLoanShr, hc]⟩
  | sumLeft _ ih | sumRight _ ih => intro hc; exact ih (by simpa [Val.containsLoanShr] using hc)
  | pair _ _ _ ihl ihr =>
    intro hc; simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨A, hA, hcA⟩ := ihl hc; exact ⟨A, List.mem_append_left _ hA, hcA⟩
    · obtain ⟨A, hA, hcA⟩ := ihr hc; exact ⟨A, List.mem_append_right _ hA, hcA⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro hc
    obtain ⟨B, hB, hcB⟩ := ih (by simpa [Val.containsLoanShr] using hc)
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcB ⊢
    obtain ⟨x, hx, hcx⟩ := hcB
    exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hx⟩), hcx⟩

private theorem toabs_hasNoBorrows_of_noLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.hasNoBorrows]

private theorem toabs_hasNoBorrows_of_plain {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

private theorem toabs_hasNoBorrows_of_noBorBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.hasNoBorrows]

private theorem ToAbs.toabs_exists_containsLoan {v : Val} {As : List RegionAbs} {ℓ : Loan}
    (hto : ToAbs v As) (hcon : v.containsLoan ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoan ℓ = Bool.true := by
  induction hto with
  | empty hp => rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | plain _ _ hp => rw [Val.containsLoan_false_of_isPlainVal hp ℓ] at hcon; cases hcon
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hl | hr
    · obtain ⟨A, hA, hc⟩ := ihl hl; exact ⟨A, List.mem_append_left _ hA, hc⟩
    · obtain ⟨A, hA, hc⟩ := ihr hr; exact ⟨A, List.mem_append_right _ hA, hc⟩
  | sharedBorrow a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | sharedLoan a r ℓ' w =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | mutLoan a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | @mutBorrow ℓ' w As_in a r τ' _ _ _ _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hEq | hw
    · refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp [RegionAbs.containsLoan, Val.containsLoan, hEq]
    · obtain ⟨B, hB, hBc⟩ := ih hw
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hBc
      obtain ⟨z, hz, hzc⟩ := hBc
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨z, List.mem_flatMap.mpr ⟨B, hB, hz⟩, hzc⟩

private def copyBackVars (As : List RegionAbs) (ρ_src ρ_base : HLLCEnv) : HLLCEnv :=
  As.foldr (fun A acc =>
    match ρ_src.lookup? (backVar A.absId) with
    | some hv => acc.set (backVar A.absId) hv
    | none => acc) ρ_base

private theorem copyBackVars_noTmpVars {As : List RegionAbs} {ρ_src ρ_base : HLLCEnv}
    (h : ρ_base.NoTmpVars) : (copyBackVars As ρ_src ρ_base).NoTmpVars := by
  induction As with
  | nil => exact h
  | cons A As ih =>
    dsimp only [copyBackVars, List.foldr_cons]
    cases ρ_src.lookup? (backVar A.absId) with
    | none => exact ih
    | some hv => exact HLLCEnv.noTmpVars_set ih (backVar_ne_tmpVar A.absId) hv

private theorem lookup?_copyBackVars_ne {As : List RegionAbs} {ρ_src ρ_base : HLLCEnv} {y : Var}
    (hne : ∀ A ∈ As, y ≠ backVar A.absId) :
    (copyBackVars As ρ_src ρ_base).lookup? y = ρ_base.lookup? y := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    dsimp only [copyBackVars, List.foldr_cons]
    have hneA := hne A (.head _)
    have ih' := ih (fun B hB => hne B (.tail _ hB))
    cases ρ_src.lookup? (backVar A.absId) with
    | none => exact ih'
    | some hv => dsimp only [copyBackVars] at ih'; rw [HLLCEnv.lookup?_set]; simp only [hneA, ↓reduceIte]; exact ih'

private theorem lookup?_copyBackVars_mem {As : List RegionAbs} {ρ_src ρ_base : HLLCEnv}
    {A : RegionAbs} (hA : A ∈ As) (hsome : (ρ_src.lookup? (backVar A.absId)).isSome = Bool.true) :
    (copyBackVars As ρ_src ρ_base).lookup? (backVar A.absId) = ρ_src.lookup? (backVar A.absId) := by
  induction As with
  | nil => cases hA
  | cons B As ih =>
    dsimp only [copyBackVars, List.foldr_cons]
    rcases List.mem_cons.mp hA with rfl | hmem
    · cases hlu : ρ_src.lookup? (backVar A.absId) with
      | none => simp [hlu] at hsome
      | some hv => simp [HLLCEnv.lookup?_set]
    · by_cases heq : B.absId = A.absId
      · rw [heq]
        cases hlu : ρ_src.lookup? (backVar A.absId) with
        | none => simp [hlu] at hsome
        | some hv => simp [HLLCEnv.lookup?_set]
      · have hne : backVar A.absId ≠ backVar B.absId := fun h => heq (backVar_inj.mp h).symm
        cases ρ_src.lookup? (backVar B.absId) with
        | none => exact ih hmem
        | some hv => dsimp only [copyBackVars] at ih; rw [HLLCEnv.lookup?_set]; simp only [hne, ↓reduceIte]; exact ih hmem

private theorem toAbsClosureEnv_lookup?_of_ne_as {e_u : HLLC.Expr} {v : Val} {hv_u : HLLC.Val}
    {As : List RegionAbs} {idx : Nat} {ρ ρ_out : HLLCEnv}
    (h : ToAbsClosureEnv e_u v hv_u As idx ρ ρ_out)
    {y : Var} (hnb : ∀ A ∈ As, y ≠ backVar A.absId) (hnt : ∀ j, idx ≤ j → y ≠ tmpVar j) :
    ρ_out.lookup? y = ρ.lookup? y := by
  induction h with
  | empty => rfl
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow =>
    simp [HLLCEnv.lookup?_set, hnb _ (.head _)]
  | sumLeft _ ih | sumRight _ ih =>
    exact (ih hnb (fun j hj => hnt j (by omega))).trans (by simp [HLLCEnv.lookup?_set, hnt _ (Nat.le_refl _)])
  | pair _ _ ihl ihr =>
    refine (ihr (fun A hA => hnb A (List.mem_append_right _ hA)) (fun j hj => hnt j (by omega))).trans ?_
    refine (ihl (fun A hA => hnb A (List.mem_append_left _ hA)) (fun j hj => hnt j (by omega))).trans ?_
    simp [HLLCEnv.lookup?_set, hnt _ (Nat.le_refl _), hnt _ (Nat.le_succ _)]

private def optAnonPt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (optPt : Option LLBC.Unnamed) (v_llbc : LLBC.Val) : IProp GF :=
  match optPt with
  | some u_pl => iprop(u_pl ↦anon v_llbc)
  | none => iprop(emp)

private theorem optAnonPt_unwrap_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {optPt : Option LLBC.Unnamed} {v₀ : LLBC.Val} {τ₁ : LLBC.Ty} :
    LLBC.Iris.LLBCInv -∗ optAnonPt (GF := GF) optPt (.left v₀ τ₁) ={E}=∗
      ∃ optPt', ⌜optPt' = none → optPt = none⌝ ∗ optAnonPt (GF := GF) optPt' v₀ := by
  cases optPt with
  | none =>
    iintro _ _; imodintro; iexists none
    isplitl []; · ipureintro; intro _; rfl
    · dsimp only [optAnonPt]; ipureintro; trivial
  | some u_pl =>
    iintro #Hinv Hpt
    ihave Hpt_u : (u_pl ↦anon (.left v₀ τ₁)) $$ [Hpt]; · dsimp only [optAnonPt]; iexact Hpt
    imod (llbcInv_anon_unwrap_left hsub (u_anon := u_pl)) $$ Hinv Hpt_u with ⟨%u₀, Hpt₀⟩
    imodintro; iexists (some u₀)
    isplitl []
    · ipureintro; intro h; cases h
    · dsimp only [optAnonPt]; iexact Hpt₀

private theorem optAnonPt_unwrap_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {optPt : Option LLBC.Unnamed} {v₁ : LLBC.Val} {τ₀ : LLBC.Ty} :
    LLBC.Iris.LLBCInv -∗ optAnonPt (GF := GF) optPt (.right v₁ τ₀) ={E}=∗
      ∃ optPt', ⌜optPt' = none → optPt = none⌝ ∗ optAnonPt (GF := GF) optPt' v₁ := by
  cases optPt with
  | none =>
    iintro _ _; imodintro; iexists none
    isplitl []; · ipureintro; intro _; rfl
    · dsimp only [optAnonPt]; ipureintro; trivial
  | some u_pl =>
    iintro #Hinv Hpt
    ihave Hpt_u : (u_pl ↦anon (.right v₁ τ₀)) $$ [Hpt]; · dsimp only [optAnonPt]; iexact Hpt
    imod (llbcInv_anon_unwrap_right hsub (u_anon := u_pl)) $$ Hinv Hpt_u with ⟨%u₁, Hpt₁⟩
    imodintro; iexists (some u₁)
    isplitl []
    · ipureintro; intro h; cases h
    · dsimp only [optAnonPt]; iexact Hpt₁

private theorem optAnonPt_split_pair {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {optPt : Option LLBC.Unnamed} {v₀ v₁ : LLBC.Val} :
    LLBC.Iris.LLBCInv -∗ optAnonPt (GF := GF) optPt (.pair v₀ v₁) ={E}=∗
      ∃ opt₀ opt₁, ⌜(opt₀ = none → optPt = none) ∧ (opt₁ = none → optPt = none)⌝ ∗
        optAnonPt (GF := GF) opt₀ v₀ ∗ optAnonPt (GF := GF) opt₁ v₁ := by
  cases optPt with
  | none =>
    iintro _ _; imodintro; iexists none, none; isplitl []; · ipureintro; exact ⟨fun _ => rfl, fun _ => rfl⟩
    isplitl []; · dsimp only [optAnonPt]; ipureintro; trivial
    · dsimp only [optAnonPt]; ipureintro; trivial
  | some u_pl =>
    iintro #Hinv Hpt
    ihave Hpt_u : (u_pl ↦anon (.pair v₀ v₁)) $$ [Hpt]; · dsimp only [optAnonPt]; iexact Hpt
    imod (llbcInv_anon_split_pair hsub (u_anon := u_pl)) $$ Hinv Hpt_u with ⟨%u₀, %u₁, Hpt₀, Hpt₁⟩
    imodintro; iexists (some u₀), (some u₁)
    isplitl []
    · ipureintro; exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    isplitl [Hpt₀]
    · dsimp only [optAnonPt]; iexact Hpt₀
    · dsimp only [optAnonPt]; iexact Hpt₁

private theorem flatMap_activeLoansMut_length_eq (vs : List Val) :
    (vs.flatMap Val.activeLoansMut).length = (vs.flatMap Val.activeLoansMutTyped).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeLoansMut_length_eq, ih]

private theorem hasNoLoansOrBorrows_noBorShr {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false := fun ℓ => by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, valContainsBorrowShrRes]

private theorem isPlainVal_props {v : Val} (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
    v.activeLoansMut = [] ∧ v.activeBorrowsMut = [] := by
  refine ⟨fun ℓ => ?_, ?_, ?_, ?_, ?_⟩ <;>
    induction v <;> simp_all [Val.isPlainVal, valContainsBorrowShrRes, activeLoanMutTys,
      activeBorrowMutTys, Val.activeLoansMut, Val.activeBorrowsMut]

private theorem ToAbs.containsBorrowShrRes_iff' {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (∃ A ∈ As, A.containsBorrowShrRes ℓ = Bool.true) ↔ v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | empty hplain =>
    have hno := hasNoLoansOrBorrows_noBorShr hplain ℓ
    rw [valContainsBorrowShrRes_eq] at hno; simp [hno]
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih_l ih_r =>
    simp only [List.mem_append, Val.containsBorrowShrRes, Bool.or_eq_true, ← ih_l, ← ih_r]
    constructor
    · rintro ⟨A, hl | hr, hcon⟩
      · exact Or.inl ⟨A, hl, hcon⟩
      · exact Or.inr ⟨A, hr, hcon⟩
    · rintro (⟨A, hl, hcon⟩ | ⟨A, hr, hcon⟩)
      · exact ⟨A, Or.inl hl, hcon⟩
      · exact ⟨A, Or.inr hr, hcon⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton, exists_eq_left, RegionAbs.containsBorrowShrRes,
      List.any_cons, Val.containsBorrowShrRes, Bool.false_or, ← ih]
    simp only [List.any_eq_true, List.mem_flatMap]
    constructor
    · rintro ⟨w, ⟨B, hB, hw⟩, hcon⟩
      exact ⟨B, hB, w, hw, hcon⟩
    · rintro ⟨B, hB, w, hw, hcon_w⟩
      exact ⟨w, ⟨B, hB, hw⟩, hcon_w⟩

private theorem nodup_activeLoansMutTyped_of_env {Ω : State} (hwf : PartialStateWF Ω)
    {id : Ident} {v : Val} (hget : Ω id = some v) :
    (v.activeLoansMutTyped.map Prod.fst).Nodup := by
  have hcv : ∀ w : Val, ∀ ℓ, ((w.activeLoansMutTyped).map Prod.fst).count ℓ = w.countLoanMut ℓ := by
    intro w ℓ; induction w with
    | loanMut ℓ' _ =>
      by_cases hll : ℓ' = ℓ <;> simp [Val.activeLoansMutTyped, Val.countLoanMut, hll]
      · intro h; exact hll h.symm
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.activeLoansMutTyped, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [Val.activeLoansMutTyped, Val.countLoanMut]
  refine nodup_of_count_le_one fun ℓ => ?_
  rw [hcv]
  exact (hwf.uniqueLoanMut ℓ).1 id v hget


private theorem toAbs_ownAbsList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {k k_out : HLLC.Expr} {idx : Nat}
      {ρ_cur : HLLCEnv} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_u : HLLC.Val}
      {optPt : Option LLBC.Unnamed},
      ToAbsHLLC e_u v As k idx k_out →
      v.hasOuterLoan = Bool.false →
      v.isEnvVal = Bool.true →
      (v.activeLoansMutTyped.map Prod.fst).Nodup →
      (∀ ℓ, v.countLoanShr ℓ ≤ 1) →
      (optPt = none → valHasNoBorrowMutAndLoans v = Bool.true) →
      (∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wp E prog_hllc (e_u.substMany ρ_cur) Ψ = iprop(|={E}=> Ψ (.val hv_u))) →
      (∀ j, idx ≤ j → e_u.hasVar (tmpVar j) = Bool.false) →
      LLBC.Iris.LLBCInv -∗
      optAnonPt (GF := GF) optPt v_llbc -∗
      OwnValLoanFrac L S ρ_cur fb fl v v_llbc hv_u -∗
      |={E}=> ∃ (ρ_out : HLLCEnv) (fracsReq_As fracsOut_As : AbsId → FracMap),
        ⌜ToAbsClosureEnv e_u v hv_u As idx ρ_cur ρ_out ∧
         (∀ A ∈ As, (ρ_out.lookup? (backVar A.absId)).isSome = Bool.true) ∧
         foldAbsFrac As fracsOut_As = fb ∧
         (∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq_As A.absId ℓ) (fl ℓ)) ∧
         (∀ (Φ : HLLC.Iris.Post GF),
           HLLC.Iris.wp E prog_hllc (k_out.substMany ρ_cur) Φ =
           HLLC.Iris.wp E prog_hllc (k.substMany ρ_out) Φ)⌝ ∗
        OwnAbsList E prog_hllc L S ρ_out fracsReq_As fracsOut_As As := by
  intro e_u v As k k_out idx ρ_cur fb fl v_llbc hv_u optPt htr
  induction htr generalizing ρ_cur fb fl v_llbc hv_u optPt with
  | @empty _ w _ _ hplain =>
    intro _ _ _ _ _ _ _
    iintro _ _ Hvf
    have hnb : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_noLoansOrBorrows hplain
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
      BI.persistent_and_sep_mp) $$ Hvf with ⟨_, %hf_eq⟩
    imodintro; iexists ρ_cur, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
    isplitl []
    · ipureintro
      exact ⟨.empty, fun _ hA => False.elim (List.not_mem_nil hA), hf_eq.symm,
        fun _ hA => False.elim (List.not_mem_nil hA), fun _ => rfl⟩
    · dsimp only [OwnAbsList]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | @plain _ absId regions w k' idx' hplain =>
    intro _ _ _ _ _ he_u he_no
    iintro _ _ Hvf
    obtain ⟨hno, hl_nil, hb_nil, hl2_nil, hb2_nil⟩ := isPlainVal_props hplain
    have hnb : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_plain hplain
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
      BI.persistent_and_sep_mp) $$ Hvf with ⟨_, %hf_eq⟩
    let v_back : HLLC.Val := .lam (tmpVar idx') (.val (.lit .unit))
    let ρ_out := ρ_cur.set (backVar absId) v_back
    have hwp : ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wp E prog_hllc
          ((HLLC.Expr.letIn (backVar absId) (.val v_back) k').substMany ρ_cur) Φ =
        HLLC.Iris.wp E prog_hllc (k'.substMany ρ_out) Φ := fun Φ =>
      wp_substMany_letIn_val _ _ _ _ Φ
    imodintro; iexists ρ_out, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
    isplitl []
    · ipureintro
      refine ⟨.plain, fun A hA => by
        simp only [List.mem_singleton] at hA; subst hA; simp [ρ_out, HLLCEnv.lookup?_set], ?_,
        fun _ _ _ => optQpLe_none _, hwp⟩
      rw [foldAbsFrac_cons, foldAbsFrac_nil, FracMap.empty_add, hf_eq]
    · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
      dsimp only [OwnAbsEntry, InterpAbs]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        intro z hz; simp only [List.mem_singleton] at hz; subst hz
        exact valNoNestedLoanShr_of_valHasNoLoanShr
          (valHasNoLoanShr_of_valHasNoBorrowMutAndLoans (valHasNoBorrowMutAndLoans_of_isPlainVal hplain))
      iexists v_back, []
      isplitl []
      · ipureintro; exact ⟨by simp [ρ_out, HLLCEnv.lookup?_set], fun ℓ h => by simp [FracMap.empty] at h⟩
      isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
      isplitl []
      · ipureintro; intro ℓ; simp [FracMap.empty, RegionAbs.containsBorrowShrRes]
        simpa [valContainsBorrowShrRes_eq] using hno ℓ
      iintro %loanHVs %hlen
      have hnl : loanHVs = [] := List.eq_nil_of_length_eq_zero
        (by simpa [RegionAbs.numLoansMut, RegionAbs.loansMut, hl2_nil] using hlen)
      subst hnl
      iexists []
      isplitl []
      · ipureintro; refine ⟨by simp [RegionAbs.numBorrowsMut, RegionAbs.borrowsMut, hb2_nil], fun Ψ => ?_⟩
        exact wp_app_toAbsUnitClosure _ _ Ψ
      iintro %ls_in ⟨%hls, _⟩ _ Hbag _
      imodintro; iexists ls_in; isplitl []
      · ipureintro; exact ⟨hls, fun ℓ h => by simp [FracMap.empty] at h⟩
      isplitl []
      · simp only [regionAbsBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb_nil]
        dsimp only [absMutBorrowOutputs]; ipureintro; trivial
      · iexact Hbag
  | @sharedBorrow _ absId regions ℓ τ k' idx' =>
    intro _ _ _ _ _ he_u he_no
    iintro _ _ Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Hshr, Haddr⟩
    obtain ⟨_, hS, _, hf, _⟩ := h
    let v_back : HLLC.Val := .lam (tmpVar idx') (.val (.lit .unit))
    let ρ_out := ρ_cur.set (backVar absId) v_back
    have hwp : ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wp E prog_hllc
          ((HLLC.Expr.letIn (backVar absId) (.val v_back) k').substMany ρ_cur) Φ =
        HLLC.Iris.wp E prog_hllc (k'.substMany ρ_out) Φ := fun Φ =>
      wp_substMany_letIn_val _ _ _ _ Φ
    let f_out := fun a => if a == absId then FracMap.single ℓ q.toShrFrac else FracMap.empty
    imodintro; iexists ρ_out, (fun _ => FracMap.empty), f_out
    isplitl []
    · ipureintro
      refine ⟨.sharedBorrow, fun A hA => by
        simp only [List.mem_singleton] at hA; subst hA; simp [ρ_out, HLLCEnv.lookup?_set], ?_,
        fun _ _ _ => optQpLe_none _, hwp⟩
      simp [foldAbsFrac, f_out, hf]
    · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
      dsimp only [OwnAbsEntry, InterpAbs]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        intro z hz; simp only [List.mem_singleton] at hz; subst hz; rfl
      iexists v_back, []
      isplitl []
      · ipureintro; exact ⟨by simp [ρ_out, HLLCEnv.lookup?_set], fun ℓ' h => by simp [FracMap.empty] at h⟩
      isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
      isplitl []
      · ipureintro; intro ℓ'
        simp only [f_out, beq_self_eq_true, ↓reduceIte, FracMap.single, RegionAbs.containsBorrowShrRes,
          List.any_cons, List.any_nil, Bool.or_false, Val.containsBorrowShrRes]
        by_cases he : ℓ = ℓ'
        · subst he; simp
        · simp [Ne.symm he]
      iintro %loanHVs %hlen
      have hnl : loanHVs = [] := List.eq_nil_of_length_eq_zero
        (by simpa [RegionAbs.numLoansMut, RegionAbs.loansMut, Val.activeLoansMut] using hlen)
      subst hnl; iexists []
      isplitl []
      · ipureintro
        exact ⟨by simp [RegionAbs.numBorrowsMut, RegionAbs.borrowsMut, Val.activeBorrowsMut],
          fun Ψ => wp_app_toAbsUnitClosure _ _ Ψ⟩
      iintro %ls_in ⟨%hls, _⟩ _ Hbag _
      let ls_out := if ℓ ∈ ls_in then ls_in else ℓ :: ls_in
      have hnd' : ls_out.Nodup := by
        dsimp only [ls_out]; by_cases hm : ℓ ∈ ls_in <;> simp [hm, hls]
      have hmem' : ℓ ∈ ls_out := by
        dsimp only [ls_out]; by_cases hm : ℓ ∈ ls_in <;> simp [hm]
      have hcov_emp : ∀ ℓ', (FracMap.empty ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun _ h => by
        simp [FracMap.empty] at h
      ihave Hbag' : shrTokBag L S (f_out absId) ls_out $$ [Hshr Haddr Hbag]
      · simp only [f_out, beq_self_eq_true, ↓reduceIte]
        rw [← FracMap.add_empty (FracMap.single ℓ q.toShrFrac)]
        iapply (shrTokBag_deposit_single L S ℓ q.toShrFrac hls hcov_emp)
        isplitr [Hbag]
        · dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; isplitl []; (· ipureintro; exact hS)
          iframe Hshr Haddr
        · iexact Hbag
      imodintro; iexists ls_out; isplitl []
      · ipureintro; refine ⟨hnd', fun ℓ' h' => ?_⟩
        simp only [f_out, beq_self_eq_true, ↓reduceIte, FracMap.single] at h'
        split at h' <;> simp_all
      isplitl []
      · simp only [regionAbsBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys]
        dsimp only [absMutBorrowOutputs]; ipureintro; trivial
      · iexact Hbag'
  | sharedLoan _ _ _ _ => intro hno; simp [Val.hasOuterLoan] at hno
  | mutLoan _ _ _ _ => intro hno; simp [Val.hasOuterLoan] at hno
  | @sumLeft e_u' v' τ₁ As' k' k_out' idx' hinner ih =>
    intro hno henv hnd hcnt hopt he_u he_no
    iintro #Hinv Hpt Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v'_llbc, %τ₁_llbc, %hv', %h, Hvf'⟩
    obtain ⟨hvl, _, hhv⟩ := h
    subst hvl; subst hhv
    imod optAnonPt_unwrap_left hsub $$ Hinv Hpt with ⟨%optPt', %hopt_eq, Hpt'⟩
    let ρ_next := ρ_cur.set (tmpVar idx') hv'
    ihave Hvf_next : OwnValLoanFrac L S ρ_next fb fl v' v'_llbc hv' $$ [Hvf']
    · iapply OwnValLoanFrac.congr_env_set_tmp; iexact Hvf'
    have he_next : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wp E prog_hllc ((HLLC.Expr.var (tmpVar idx')).substMany ρ_next) Ψ =
          iprop(|={E}=> Ψ (.val hv')) := fun Ψ => by
      rw [substMany_var_of_lookup?_some (hv := hv') (by simp [ρ_next, HLLCEnv.lookup?_set]), HLLC.Iris.wp_val]
    have hno_next : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false :=
      fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
    imod (ih hno henv hnd hcnt (fun h => hopt (hopt_eq h)) he_next hno_next) $$ Hinv Hpt' Hvf_next with
      ⟨%ρ_out, %req', %out', %hres, Habs⟩
    obtain ⟨hcl', hback', hf', hreq', hwp'⟩ := hres
    have hwp_full : ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wp E prog_hllc
          ((HLLC.Expr.letIn (tmpVar idx') (.matchSum e_u' (tmpVar (idx' + 1)) (.var (tmpVar (idx' + 1)))
            (tmpVar (idx' + 1)) .panic) k_out').substMany ρ_cur) Φ =
          HLLC.Iris.wp E prog_hllc (k'.substMany ρ_out) Φ := fun Φ => by
      rw [wp_substMany_letIn_bind, wp_substMany_matchSum_inl _ _ _ _ _ he_u,
        substMany_var_of_lookup?_some (hv := hv') (by simp [HLLCEnv.lookup?_set]), HLLC.Iris.wp_val,
        HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
      exact hwp' Φ
    imodintro; iexists ρ_out, req', out'
    isplitl []; · ipureintro; exact ⟨.sumLeft hcl', hback', hf', hreq', hwp_full⟩
    · iexact Habs
  | @sumRight e_u' v' τ₀ As' k' k_out' idx' hinner ih =>
    intro hno henv hnd hcnt hopt he_u he_no
    iintro #Hinv Hpt Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v'_llbc, %τ₀_llbc, %hv', %h, Hvf'⟩
    obtain ⟨hvl, _, hhv⟩ := h
    subst hvl; subst hhv
    imod optAnonPt_unwrap_right hsub $$ Hinv Hpt with ⟨%optPt', %hopt_eq, Hpt'⟩
    let ρ_next := ρ_cur.set (tmpVar idx') hv'
    ihave Hvf_next : OwnValLoanFrac L S ρ_next fb fl v' v'_llbc hv' $$ [Hvf']
    · iapply OwnValLoanFrac.congr_env_set_tmp; iexact Hvf'
    have he_next : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wp E prog_hllc ((HLLC.Expr.var (tmpVar idx')).substMany ρ_next) Ψ =
          iprop(|={E}=> Ψ (.val hv')) := fun Ψ => by
      rw [substMany_var_of_lookup?_some (hv := hv') (by simp [ρ_next, HLLCEnv.lookup?_set]), HLLC.Iris.wp_val]
    have hno_next : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false :=
      fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
    imod (ih hno henv hnd hcnt (fun h => hopt (hopt_eq h)) he_next hno_next) $$ Hinv Hpt' Hvf_next with
      ⟨%ρ_out, %req', %out', %hres, Habs⟩
    obtain ⟨hcl', hback', hf', hreq', hwp'⟩ := hres
    have hwp_full : ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wp E prog_hllc
          ((HLLC.Expr.letIn (tmpVar idx') (.matchSum e_u' (tmpVar (idx' + 1)) .panic (tmpVar (idx' + 1))
            (.var (tmpVar (idx' + 1)))) k_out').substMany ρ_cur) Φ =
          HLLC.Iris.wp E prog_hllc (k'.substMany ρ_out) Φ := fun Φ => by
      rw [wp_substMany_letIn_bind, wp_substMany_matchSum_inr _ _ _ _ _ he_u,
        substMany_var_of_lookup?_some (hv := hv') (by simp [HLLCEnv.lookup?_set]), HLLC.Iris.wp_val,
        HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
      exact hwp' Φ
    imodintro; iexists ρ_out, req', out'
    isplitl []; · ipureintro; exact ⟨.sumRight hcl', hback', hf', hreq', hwp_full⟩
    · iexact Habs
  | @pair e_u' v_l v_r As_l As_r k' k_mid k_out' idx' hl hr hdisj ihl ihr =>
    intro hno henv hnd hcnt hopt he_u he_no
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    simp only [Val.activeLoansMutTyped, List.map_append, List.nodup_append] at hnd
    have hcnt_l : ∀ ℓ, v_l.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hcnt_r : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    iintro #Hinv Hpt Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v_l_llbc, %v_r_llbc, %hv_l, %hv_r, %fb_l, %fb_r, %fl_l, %fl_r, %h, Hvf_l, Hvf_r⟩
    obtain ⟨hvl, hhv, hfb_eq, hfl_eq⟩ := h
    subst hvl; subst hhv
    imod (optAnonPt_split_pair hsub) $$ Hinv Hpt with ⟨%opt_l, %opt_r, ⟨%hopt_l, %hopt_r⟩, Hpt_l, Hpt_r⟩
    have hopt_l' : opt_l = none → valHasNoBorrowMutAndLoans v_l = Bool.true := fun h => by
      have := hopt (hopt_l h); simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at this; exact this.1
    have hopt_r' : opt_r = none → valHasNoBorrowMutAndLoans v_r = Bool.true := fun h => by
      have := hopt (hopt_r h); simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at this; exact this.2
    let ρ_01 := (ρ_cur.set (tmpVar idx') hv_l).set (tmpVar (idx' + 1)) hv_r
    ihave Hvf_l' : OwnValLoanFrac L S ρ_01 fb_l fl_l v_l v_l_llbc hv_l $$ [Hvf_l]
    · iapply OwnValLoanFrac.congr_env_set_tmp; iapply OwnValLoanFrac.congr_env_set_tmp; iexact Hvf_l
    have hne_01 : tmpVar idx' ≠ tmpVar (idx' + 1) := mt tmpVar_inj.mp (by omega)
    have he_l : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wp E prog_hllc ((HLLC.Expr.var (tmpVar idx')).substMany ρ_01) Ψ =
          iprop(|={E}=> Ψ (.val hv_l)) := fun Ψ => by
      rw [substMany_var_of_lookup?_some (hv := hv_l) (by simp [ρ_01, HLLCEnv.lookup?_set, hne_01]),
        HLLC.Iris.wp_val]
    have hno_l : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar idx')).hasVar (tmpVar j) = Bool.false :=
      fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
    imod (ihl hno.1 henv.1 hnd.1 hcnt_l hopt_l' he_l hno_l) $$ Hinv Hpt_l Hvf_l' with
      ⟨%ρ₁, %req_l, %out_l, %hres_l, Habs_l⟩
    obtain ⟨hcl_l, hback_l, hf_l, hreq_l, hwp_l⟩ := hres_l
    have hsym_ρ₁ : ∀ σ, ρ₁.lookup? (symVar σ) = ρ_cur.lookup? (symVar σ) := fun σ =>
      (toAbsClosureEnv_lookup?_of_ne_as hcl_l (fun _ _ => symVar_ne_backVar σ _)
        (fun j _ => symVar_ne_tmpVar σ j)).trans (by simp [ρ_01, HLLCEnv.lookup?_set, symVar_ne_tmpVar])
    ihave Hvf_r' : OwnValLoanFrac L S ρ₁ fb_r fl_r v_r v_r_llbc hv_r $$ [Hvf_r]
    · iapply (OwnValLoanFrac.congr_env fun σ _ => (hsym_ρ₁ σ).symm); iexact Hvf_r
    have he_r : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wp E prog_hllc ((HLLC.Expr.var (tmpVar (idx' + 1))).substMany ρ₁) Ψ =
          iprop(|={E}=> Ψ (.val hv_r)) := fun Ψ => by
      have hlk : ρ₁.lookup? (tmpVar (idx' + 1)) = some hv_r :=
        (toAbsClosureEnv_lookup?_of_ne_as hcl_l (fun _ _ => (backVar_ne_tmpVar _ _).symm)
          (fun j hj => mt tmpVar_inj.mp (by omega))).trans (by simp [ρ_01, HLLCEnv.lookup?_set])
      rw [substMany_var_of_lookup?_some (hv := hv_r) hlk, HLLC.Iris.wp_val]
    have hno_r : ∀ j, idx' + 2 ≤ j → (HLLC.Expr.var (tmpVar (idx' + 1))).hasVar (tmpVar j) = Bool.false :=
      fun j hj => beq_false_of_ne (mt tmpVar_inj.mp (by omega))
    imod (ihr hno.2 henv.2 hnd.2.1 hcnt_r hopt_r' he_r hno_r) $$ Hinv Hpt_r Hvf_r' with
      ⟨%ρ_out, %req_r, %out_r, %hres_r, Habs_r⟩
    obtain ⟨hcl_r, hback_r, hf_r, hreq_r, hwp_r⟩ := hres_r
    have hback_l_out : ∀ A ∈ As_l, ρ_out.lookup? (backVar A.absId) = ρ₁.lookup? (backVar A.absId) :=
      fun A hA => toAbsClosureEnv_lookup?_of_ne_as hcl_r
        (fun B hB heq => hdisj A.absId (List.mem_map_of_mem hA) (backVar_inj.mp heq ▸ List.mem_map_of_mem hB))
        (fun j _ => backVar_ne_tmpVar A.absId j)
    let fracsReq : AbsId → FracMap := fun a => if a ∈ As_l.map RegionAbs.absId then req_l a else req_r a
    let fracsOut : AbsId → FracMap := fun a => if a ∈ As_l.map RegionAbs.absId then out_l a else out_r a
    have hql' : ∀ A ∈ As_l, fracsReq A.absId = req_l A.absId := fun A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hqr' : ∀ A ∈ As_r, fracsReq A.absId = req_r A.absId := fun A hA =>
      ite_eq_right_iff.mpr fun hm => absurd (hdisj A.absId hm (List.mem_map_of_mem hA)) id
    have hfl' : ∀ A ∈ As_l, fracsOut A.absId = out_l A.absId := fun A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hfr' : ∀ A ∈ As_r, fracsOut A.absId = out_r A.absId := fun A hA =>
      ite_eq_right_iff.mpr fun hm => absurd (hdisj A.absId hm (List.mem_map_of_mem hA)) id
    have hwp_full : ∀ (Φ : HLLC.Iris.Post GF),
        HLLC.Iris.wp E prog_hllc
          ((HLLC.Expr.letIn (tmpVar idx') (.fst e_u') (.letIn (tmpVar (idx' + 1)) (.snd e_u') k_out')).substMany ρ_cur) Φ =
          HLLC.Iris.wp E prog_hllc (k'.substMany ρ_out) Φ := fun Φ => by
      have hfst : ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wp E prog_hllc ((HLLC.Expr.fst e_u').substMany ρ_cur) Ψ = iprop(|={E}=> Ψ (.val hv_l)) := fun Ψ => by
        simp only [substMany_fst, HLLC.Iris.wp_fst, he_u, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq]
      have hsnd : ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wp E prog_hllc ((HLLC.Expr.snd e_u').substMany (ρ_cur.set (tmpVar idx') hv_l)) Ψ =
            iprop(|={E}=> Ψ (.val hv_r)) := fun Ψ => by
        rw [substMany_snd, substMany_set_of_hasVar_false (he_no idx' (Nat.le_refl _))]
        simp only [HLLC.Iris.wp_snd, he_u, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq]
      rw [wp_substMany_letIn_bind, hfst, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
      rw [wp_substMany_letIn_bind, hsnd, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wp]
      exact (hwp_l Φ).trans (hwp_r Φ)
    imodintro; iexists ρ_out, fracsReq, fracsOut
    isplitl []
    · ipureintro; refine ⟨.pair hcl_l hcl_r, fun A hA => ?_, ?_, fun A hA ℓ => ?_, hwp_full⟩
      · rcases List.mem_append.mp hA with hl | hr
        · rw [hback_l_out A hl]; exact hback_l A hl
        · exact hback_r A hr
      · rw [foldAbsFrac_append, foldAbsFrac_congr hfl', foldAbsFrac_congr hfr', hf_l, hf_r, hfb_eq]
      · rw [hfl_eq, FracMap.add_apply]
        rcases List.mem_append.mp hA with hl | hr
        · rw [hql' A hl]; exact optQpLe_trans (hreq_l A hl ℓ) (optQpLe_add_left _ _)
        · rw [hqr' A hr]; exact optQpLe_trans (hreq_r A hr ℓ) (optQpLe_add_right _ _)
    · iapply (OwnAbsList.pushAbsList As_l As_r).2
      isplitl [Habs_l]
      · iapply (OwnAbsList.congr_fracs hql' hfl'); iapply (OwnAbsList.congr_env hback_l_out); iexact Habs_l
      · iapply (OwnAbsList.congr_fracs hqr' hfr'); iexact Habs_r
  | @mutBorrow e_u' ℓ_m w As_m absId regions τ_m k' idx' hnoBorBot hinner hnotMem hsize hty =>
    intro hno henv hnd hcnt hopt he_u he_no
    cases optPt with
    | none => simp [valHasNoBorrowMutAndLoans] at hopt
    | some u_anon =>
      iintro #Hinv Hpt Hvf
      dsimp only [OwnValLoanFrac]
      icases Hvf with ⟨%w_llbc, %hvl, Hvf_w⟩
      subst hvl
      have hnb_w : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_noBorBot hnoBorBot
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb_w)).trans
        BI.persistent_and_sep_mp) $$ Hvf_w with ⟨Hvf_w, %hfb⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hvf_w
        with ⟨Hvf_w, %hfl⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.toabs_shape).trans BI.persistent_and_sep_mp) $$ Hvf_w
        with ⟨Hvf_w, %hshape⟩
      icases OwnValLoanFrac.addrAgree $$ Hvf_w with ⟨#HagW, Hvf_w⟩
      let loansTyped := (As_m.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
      let q := loansTyped.length
      let loanVars := (List.range q).map (fun i => tmpVar (idx' + 1 + i))
      let body := letTuple loanVars (.var (tmpVar idx'))
        (reconstructBorrowedVal w e_u' (loansTyped.zip loanVars)) (idx' + 1 + q)
      let v_back : HLLC.Val := .lam (tmpVar idx') (body.substMany (ρ_cur.erase (tmpVar idx')))
      let ρ_out := ρ_cur.set (backVar absId) v_back
      have hwp : ∀ (Φ : HLLC.Iris.Post GF),
          HLLC.Iris.wp E prog_hllc ((synthesizeToAbsMutBorrow e_u' w As_m absId k' idx').substMany ρ_cur) Φ =
            HLLC.Iris.wp E prog_hllc (k'.substMany ρ_out) Φ := fun Φ =>
        wp_substMany_synthesizeToAbsMutBorrow e_u' w As_m absId k' idx' Φ
      have hlt_eq : loansTyped = w.activeLoansMutTyped := ToAbs.toabs_activeLoansMutTyped_eq hinner hnoBorBot
      have hltys_eq : (As_m.flatMap RegionAbs.vals).flatMap activeLoanMutTys = activeLoanMutTys w :=
        ToAbs.toabs_activeLoanMutTys_eq hinner hnoBorBot
      obtain ⟨hb1, hb2, hbrs, _⟩ := ToAbs.toabs_borrows_of_noBor hinner hnoBorBot
      let A : RegionAbs :=
        { absId := absId, regions := regions, vals := .borrowMut ℓ_m (.ignored τ_m) :: As_m.flatMap RegionAbs.vals }
      have hcbr : ∀ ℓ', RegionAbs.containsBorrowShrRes ℓ' A = Bool.false := fun ℓ' => by
        simp only [A, RegionAbs.containsBorrowShrRes, List.any_cons, Val.containsBorrowShrRes, Bool.false_or,
          List.any_eq_false]
        intro v' hv'; simp only [List.mem_flatMap] at hv'; rcases hv' with ⟨B, hB, hvB⟩
        rw [← valContainsBorrowShrRes_eq]; exact Bool.eq_false_iff.mp (hbrs B hB v' hvB ℓ')
      have hreqA : ∀ ℓ, (fl ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true := fun ℓ h => by
        rw [hfl ℓ] at h
        obtain ⟨B, hB, hcB⟩ := ToAbs.toabs_containsLoanShr_mem hinner ℓ h
        simp only [A, RegionAbs.containsLoanShr, List.any_eq_true] at hcB ⊢
        obtain ⟨x, hx, hcx⟩ := hcB
        exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hx⟩), hcx⟩
      imodintro; iexists ρ_out, (fun _ => fl), (fun _ => FracMap.empty)
      isplitl []
      · ipureintro
        refine ⟨.mutBorrow, fun B hB => by
          simp only [List.mem_singleton] at hB; subst hB; simp only [ρ_out, HLLCEnv.lookup?_set, ↓reduceIte]; rfl,
          ?_, fun _ _ ℓ => optQpLe_refl _, hwp⟩
        simp [foldAbsFrac, FracMap.empty_add, hfb]
      · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
        dsimp only [OwnAbsEntry, InterpAbs]
        isplitl []
        · iapply (TriplesAddrAgree.mono (R := valShrTriples w) fun ℓs p ℓ ⟨z, hz, hT⟩ => by
            rcases List.mem_cons.mp hz with rfl | hz
            · cases hT
            · obtain ⟨C, hC, hzC⟩ := List.mem_flatMap.mp hz
              exact ToAbs.triples_sub hinner C hC z hzC ℓs p ℓ hT) $$ HagW
        iexists v_back, []
        isplitl []
        · ipureintro; exact ⟨by simp only [ρ_out, HLLCEnv.lookup?_set, ↓reduceIte], hreqA⟩
        isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
        isplitl []
        · ipureintro; intro ℓ'; dsimp only [A] at hcbr
          rw [show (FracMap.empty ℓ').isSome = Bool.false from rfl, hcbr ℓ']
        iintro %loanHVs %hlen
        have hnumL : A.numLoansMut = w.activeLoansMutTyped.length := by
          simp only [A, RegionAbs.numLoansMut, RegionAbs.loansMut, List.flatMap_cons, Val.activeLoansMut,
            List.nil_append]
          rw [flatMap_activeLoansMut_length_eq, ← hlt_eq]
        have hlen_w : loanHVs.length = w.activeLoansMutTyped.length := hlen.trans hnumL
        have hlen_lt : loanHVs.length = loansTyped.length := hlen_w.trans (congrArg List.length hlt_eq).symm
        obtain ⟨hv_out, hrec_lt⟩ := toabs_reconstructVal?_of_shape (loansTyped.zip loanHVs) hshape
        iexists [hv_out]
        isplitl []
        · ipureintro; refine ⟨?_, fun Ψ => ?_⟩
          · simp [RegionAbs.numBorrowsMut, RegionAbs.borrowsMut, Val.activeBorrowsMut, hb1]
          · exact wp_app_toAbsMutBorrowClosure e_u' w As_m idx' he_u he_no hlen_lt hrec_lt Ψ
        iintro %ls_in ⟨%hls, %hcov⟩ Hmut Hbag _
        ihave Hmut' : absMutLoanInputs (GF := GF) L (activeLoanMutTys w) loanHVs $$ [Hmut]
        · simp only [regionAbsLoanMutTys, List.flatMap_cons, activeLoanMutTys, List.nil_append, hltys_eq]
          iexact Hmut
        ihave Hpt_an : (u_anon ↦anon (.borrowMut (L ℓ_m) w_llbc)) $$ [Hpt]
        · dsimp only [optAnonPt]; iexact Hpt
        imod (toabs_resolve hsub hls (F := fl) (fl := fl) (v_outer := .borrowMut (L ℓ_m) w_llbc)
          (vh := .step .here .borrowMut) hnoBorBot henv hnd hcnt (fun _ _ => rfl) hcov rfl rfl hlen_w) $$
          Hinv Hmut' Hbag Hvf_w Hpt_an with ⟨%v_outer', %w_out_llbc, %hv_out', %hres, Hbag', Hpt'⟩
        obtain ⟨hrec', hupd', hp'⟩ := hres
        have houter : v_outer' = .borrowMut (L ℓ_m) w_out_llbc := by
          simp [LLBC.Val.update, LLBC.Val.lookup] at hupd'; exact hupd'.symm
        subst houter
        have heq_hv : hv_out' = hv_out := Option.some.inj (by rw [← hrec_lt, ← hrec', hlt_eq])
        subst heq_hv
        rw [hty] at hp'
        have hFe : (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else fl ℓ) = FracMap.empty := by
          funext ℓ; split
          · rfl
          · rename_i h
            have := hfl ℓ; rw [Bool.not_eq_true] at h; rw [h] at this
            simpa [FracMap.empty] using this
        have hbag_eq : shrTokBag (GF := GF) L S (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else fl ℓ)
            ls_in ⊢ shrTokBag L S FracMap.empty ls_in := by rw [hFe]
        imodintro; iexists ls_in
        isplitl []; · ipureintro; exact ⟨hls, fun ℓ' h' => by simp [FracMap.empty] at h'⟩
        isplitl [Hpt']
        · simp only [regionAbsBorrowMutTys, List.flatMap_cons, activeBorrowMutTys, hb2, List.append_nil,
            absMutBorrowOutputs]
          isplitr []
          · iexists u_anon, w_out_llbc; isplitr []; (· iexact Hpt'); ipureintro; exact hp'
          · ipureintro; trivial
        · iapply hbag_eq; iexact Hbag'

private theorem toabs_optAnon_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {optPt : Option LLBC.Unnamed} {v : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hopt : optPt = none → valHasNoBorrowMutAndLoans v = Bool.true) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ optAnonPt optPt v_llbc -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv ={E}=∗
      ⌜v.hasOuterLoan = Bool.false⌝ ∗ optAnonPt optPt v_llbc ∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv := by
  cases optPt with
  | none =>
    iintro _ Hpt Hv; imodintro
    isplitl []; · ipureintro; exact toabs_hasOuterLoan_of_noBorrowMutAndLoans (hopt rfl)
    iframe Hpt Hv
  | some u_pl =>
    iintro #Hinv Hpt Hv
    ihave Hpt' : (u_pl ↦anon v_llbc) $$ [Hpt]
    · dsimp only [optAnonPt]; iexact Hpt
    imod (toabs_anon_noOuterLoan hsub) $$ Hinv Hpt' Hv with ⟨%hno, Hpt'', Hv⟩
    imodintro; isplitl []; · ipureintro; exact hno
    isplitl [Hpt'']; · dsimp only [optAnonPt]; iexact Hpt''
    iexact Hv

private theorem toabs_containsLoanShr_unique {Ω : State} (hu : Ω.UniqueLoanShr) {id₁ id₂ : Ident}
    {v₁ v₂ : Val} {ℓ : Loan} (hne : id₁ ≠ id₂) (h₁ : Ω id₁ = some v₁) (h₂ : Ω id₂ = some v₂)
    (hc : v₁.containsLoanShr ℓ = Bool.true) : v₂.containsLoanShr ℓ = Bool.false := by
  have h0 := (hu ℓ).2.1 id₁ id₂ v₁ v₂ hne h₁ h₂ (Val.containsLoanShr_iff_countLoanShr_pos.mp hc)
  cases hc₂ : v₂.containsLoanShr ℓ
  · rfl
  · have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc₂; omega

theorem stateRel_toAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω_l : State} {ρ : HLLCEnv} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {k_r k_l : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ)
    (hk_r : ∀ j, k_r.hasVar (tmpVar j) = Bool.false)
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbsHLLC (.var (anonVar u)) v As k_r 0 k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc (k_l.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    ⟨⟨%hnoTmp, %hnd_abs, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
      %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩⟩ Hwp
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hlook).1 $$ Henv with ⟨Hid, Henv_rest⟩
  have herase_imp : ∀ {id' w}, (Ω_l.erase (.unnamed u)) id' = some w → Ω_l id' = some w := fun {id' w} hg => by
    rw [State.erase_apply] at hg; split at hg
    · cases hg
    · exact hg
  have herase_of : ∀ {id' w}, Ω_l id' = some w → id' ≠ .unnamed u → (Ω_l.erase (.unnamed u)) id' = some w :=
    fun {id' w} hg hne => by simp only [State.erase_apply, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hg
  have herase_ne : ∀ {id' w}, (Ω_l.erase (.unnamed u)) id' = some w → id' ≠ .unnamed u := fun {id' w} hg heq => by
    subst heq; simp [State.erase_apply] at hg
  have hnd_lm := nodup_activeLoansMutTyped_of_env hwf.wf hlook
  have henv := hwf.wf.envIsEnvVal (.unnamed u) v hlook
  have hcnt : ∀ ℓ, v.countLoanShr ℓ ≤ 1 := fun ℓ => (hwf.uniqueLoanShr ℓ).1 _ _ hlook
  ihave Hpt_vf : (∃ (optPt : Option LLBC.Unnamed) (v_llbc : LLBC.Val) (hv_u : HLLC.Val),
      ⌜(v.isBot = Bool.false → ρ.lookup? (anonVar u) = some hv_u) ∧
        (optPt = none → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
      optAnonPt (GF := GF) optPt v_llbc ∗
      OwnValLoanFrac L S ρ (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) v v_llbc hv_u) $$ [Hid]
  · dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
    | none =>
      icases Hid with ⟨%v_llbc, %hv_u, %h, Hvf⟩
      iexists none, v_llbc, hv_u
      isplitl []; · ipureintro; exact ⟨h.2, fun _ => h.1⟩
      isplitl []; · dsimp only [optAnonPt]; ipureintro; trivial
      · iexact Hvf
    | some u_anon =>
      icases Hid with ⟨%v_llbc, %hv_u, %hlk, Hpt, Hvf⟩
      iexists (some u_anon), v_llbc, hv_u
      isplitl []; · ipureintro; exact ⟨hlk, fun h => nomatch h⟩
      isplitl [Hpt]; · dsimp only [optAnonPt]; iexact Hpt
      · iexact Hvf
  icases Hpt_vf with ⟨%optPt, %v_llbc, %hv_u, ⟨%hlk_anon, %hopt_pt⟩, Hpt, Hvf⟩
  imod (toabs_optAnon_noOuterLoan hsub hopt_pt) $$ Hinv Hpt Hvf with ⟨%hno_outer, Hpt, Hvf⟩
  have hnn_as := ToAbs.toabs_noNestedRef htoAbs.toToAbs hno_outer
  icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hvf
    with ⟨Hvf, %hfl_iff⟩
  have hloan_u_none : ∀ ℓ, v.containsLoanShr ℓ = Bool.false → loanFracsEnv (.unnamed u) ℓ = none := fun ℓ h => by
    have := hfl_iff ℓ; rw [h] at this; exact Option.not_isSome_iff_eq_none.mp (by simp [this])
  have hfoldL := foldEnvFrac_delete loanFracsEnv hlook
  have hfoldE := foldEnvFrac_delete fracsEnv hlook
  -- shared-loan ownership facts on `Ω_l` restricted to the erased environment
  have hshr_e' : ∀ ℓ, (∃ id w, (Ω_l.erase (.unnamed u)) id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ =
        foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) loanFracsEnv ℓ := by
    rintro ℓ ⟨id', w', hg, hc⟩
    rw [hshr_e ℓ ⟨id', w', herase_imp hg, hc⟩, hfoldL, FracMap.add_apply,
      hloan_u_none ℓ (toabs_containsLoanShr_unique hwf.uniqueLoanShr (herase_ne hg) (herase_imp hg) hlook hc),
      optQpAdd_none_left]
  have hle_fl : ∀ ℓ, v.containsLoanShr ℓ = Bool.true →
      optQpLe (loanFracsEnv (.unnamed u) ℓ)
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ) := by
    intro ℓ hc
    rw [hshr_e ℓ ⟨_, _, hlook, hc⟩, hfoldL, FracMap.add_apply]
    exact optQpLe_add_left _ _
  cases hv_bot : v.isBot with
  | true =>
    have hbot : ∃ τ, v = .bot τ := by cases v <;> simp_all [Val.isBot]
    rcases hbot with ⟨τ, rfl⟩
    cases htoAbs with
    | plain _ _ hpl => cases hpl
    | empty _ =>
      ihave Hfrac_u : ⌜fracsEnv (.unnamed u) = FracMap.empty⌝ $$ [Hvf]
      · dsimp only [OwnValLoanFrac]; icases Hvf with ⟨%_, %h⟩; ipureintro; exact h.2.2.1
      icases Hfrac_u with %hf_emp
      have hfold_eq : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) fracsEnv =
          foldEnvFrac Ω_l.env fracsEnv := by
        rw [hfoldE, hf_emp, FracMap.empty_add]
      have hfind_eq : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList []).findSharedLoanVal? ℓ =
          Ω_l.findSharedLoanVal? ℓ :=
        fun ℓ => findSharedLoanVal?_toAbs hwf.uniqueLoanShr hlook (.empty (by rfl)) ℓ
      have hpush_nil : (Ω_l.erase (.unnamed u)).pushAbsList [] = Ω_l.erase (.unnamed u) := by
        cases h_e : Ω_l.erase (.unnamed u); simp [State.pushAbsList]
      have hwf' := ReorgWF.preserves_toAbs (k_r := k_r) (k_l := k_r) hwf hlook
        (ToAbsHLLC.empty (e_u := .var (anonVar u)) (k := k_r) (idx := 0) (by rfl)) hnodup hfresh hnn_as (fun _ => rfl)
      rw [hpush_nil] at hwf' hfind_eq ⊢
      have hagree' : ShrCtxLocalEvalAgree qTargets (Ω_l.erase (.unnamed u)) ρ S :=
        ShrCtxLocalEvalAgree.congr_state hagree (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
      have hcl_imp : ∀ ℓ, (Ω_l.erase (.unnamed u)).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · exact .inl ⟨id', u', herase_imp hg, hc⟩
        · exact .inr hA
      have hcm_imp : ∀ ℓ, (Ω_l.erase (.unnamed u)).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · exact .inl ⟨id', u', herase_imp hg, hc⟩
        · exact .inr hA
      have hc_imp : ∀ ℓ, Ω_l.containsLoan ℓ → (Ω_l.erase (.unnamed u)).containsLoan ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hlook] at hg; cases hg; simp [Val.containsLoan] at hc
          · exact .inl ⟨id', u', herase_of hg heq, hc⟩
        · exact .inr hA
      have hcb_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.erase (.unnamed u)).containsBorrowShrRes ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hlook] at hg; cases hg; simp [Val.containsBorrowShrRes] at hc
          · exact .inl ⟨id', u', herase_of hg heq, hc⟩
        · exact .inr hA
      imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
      isplitr [Hwp]
      · iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
        isplitl []
        · ipureintro
          dsimp only [State.erase]
          simp only [hfold_eq]
          refine ⟨hnoTmp, hnd_abs, hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
            fun ℓ h => ?_, hshr_a, fun ℓ q hq => ?_, hS,
            fun ℓ v_shr hf => hval ℓ v_shr ((hfind_eq ℓ).symm.trans hf), hagree',
            fun ℓ ℓ_pl he => ?_, hS_ext⟩
          · exact hshr_e' ℓ h
          · obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
            exact ⟨hcb_imp ℓ hb, fun hc => hn (hcl_imp ℓ hc), hf⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl he
            exact ⟨hc_imp ℓ h1, fun hc => h2 (hcl_imp ℓ hc), fun hc => h3 (hcm_imp ℓ hc), h4⟩
        dsimp only [State.erase]
        iframe Hinv Henv_rest Habs Hpool
      · iexact Hwp
  | false =>
    have he_u : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wp E prog_hllc ((HLLC.Expr.var (anonVar u)).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_u)) :=
      fun Ψ => by rw [substMany_var_of_lookup?_some (hv := hv_u) (hlk_anon hv_bot), HLLC.Iris.wp_val]
    have he_no : ∀ j, 0 ≤ j → (HLLC.Expr.var (anonVar u)).hasVar (tmpVar j) = Bool.false :=
      fun j _ => by simp [HLLC.Expr.hasVar, anonVar_ne_tmpVar]
    imod (toAbs_ownAbsList hsub htoAbs hno_outer henv hnd_lm hcnt hopt_pt he_u he_no) $$ Hinv Hpt Hvf with
      ⟨%ρ_out, %fracsReq_As, %fracsOut_As, %hres, Habs_new⟩
    obtain ⟨hcl, hback_out, hfold_As, hreq_As, hwp_out⟩ := hres
    let ρ' := copyBackVars As ρ_out ρ
    have hk_eq : k_r.substMany ρ_out = k_r.substMany ρ' := substMany_congr_lookup fun x hx => by
      by_cases hm : ∃ A ∈ As, x = backVar A.absId
      · rcases hm with ⟨A, hA, rfl⟩; exact (lookup?_copyBackVars_mem hA (hback_out A hA)).symm
      · have hnb : ∀ A ∈ As, x ≠ backVar A.absId := fun A hA h => hm ⟨A, hA, h⟩
        refine (toAbsClosureEnv_lookup?_of_ne_as hcl hnb fun j _ heq => ?_).trans (lookup?_copyBackVars_ne hnb).symm
        subst heq; simp [hk_r j] at hx
    have hsym' : ∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ =>
      lookup?_copyBackVars_ne fun A _ => symVar_ne_backVar σ A.absId
    have hwf_res := ReorgWF.preserves_toAbs hwf hlook htoAbs hnodup hfresh hnn_as hsym'
    have hnoTmp' : ρ'.NoTmpVars := copyBackVars_noTmpVars hnoTmp
    have hdisj_id : ∀ B ∈ Ω_l.abs, ∀ A ∈ As, B.absId ≠ A.absId := fun B hB A hA heq =>
      hfresh A hA (by simp only [State.containsAbsId]; exact ⟨B, hB, by simp [heq]⟩)
    have hnd_abs' : (((Ω_l.erase (.unnamed u)).pushAbsList As).abs.map RegionAbs.absId).Nodup := by
      simp only [State.pushAbsList, State.erase, List.map_append]
      exact List.nodup_append.mpr ⟨hnd_abs, hnodup, fun a hm₁ b hm₂ heq => by
        rcases List.mem_map.mp hm₁ with ⟨B, hB, rfl⟩; rcases List.mem_map.mp hm₂ with ⟨A, hA, rfl⟩
        exact hdisj_id B hB A hA heq⟩
    let fracsReq' : AbsId → FracMap := fun a => if a ∈ As.map RegionAbs.absId then fracsReq_As a else fracsReq a
    let fracsOut' : AbsId → FracMap := fun a => if a ∈ As.map RegionAbs.absId then fracsOut_As a else fracsOut a
    have hold : ∀ (f₁ f₂ : AbsId → FracMap), ∀ B ∈ Ω_l.abs,
        (if B.absId ∈ As.map RegionAbs.absId then f₁ B.absId else f₂ B.absId) = f₂ B.absId := fun f₁ f₂ B hB =>
      ite_eq_right_iff.mpr fun hm => by
        rcases List.mem_map.mp hm with ⟨A, hA, hAB⟩; exact absurd hAB.symm (hdisj_id B hB A hA)
    have hnew : ∀ (f₁ f₂ : AbsId → FracMap), ∀ A ∈ As,
        (if A.absId ∈ As.map RegionAbs.absId then f₁ A.absId else f₂ A.absId) = f₁ A.absId := fun f₁ f₂ A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hfl_o : ∀ B ∈ Ω_l.abs, fracsOut' B.absId = fracsOut B.absId := hold _ _
    have hfl_n : ∀ A ∈ As, fracsOut' A.absId = fracsOut_As A.absId := hnew _ _
    have hrq_o : ∀ B ∈ Ω_l.abs, fracsReq' B.absId = fracsReq B.absId := hold _ _
    have hrq_n : ∀ A ∈ As, fracsReq' A.absId = fracsReq_As A.absId := hnew _ _
    have hfo_split : foldAbsFrac (Ω_l.abs ++ As) fracsOut' =
        FracMap.add (foldAbsFrac Ω_l.abs fracsOut) (fracsEnv (.unnamed u)) := by
      rw [foldAbsFrac_append, foldAbsFrac_congr hfl_o, foldAbsFrac_congr hfl_n, hfold_As]
    have hfold_tot : FracMap.add f_pool
          (FracMap.add (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) fracsEnv)
            (foldAbsFrac (Ω_l.abs ++ As) fracsOut')) =
        FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) := by
      rw [hfo_split, hfoldE]; funext ℓ
      simp only [FracMap.add_apply]; apply srQv_inj; intro p; simp only [srQv_add]; grind
    have hfind_eq : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
      fun ℓ => findSharedLoanVal?_toAbs hwf.uniqueLoanShr hlook htoAbs.toToAbs ℓ
    have hagree' : ShrCtxLocalEvalAgree qTargets ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' S :=
      ShrCtxLocalEvalAgree.congr_state
        (ShrCtxLocalEvalAgree.congr_env hagree (fun σ _ => (hsym' σ).symm))
        (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
    have hmemΩ' : ∀ {B}, B ∈ ((Ω_l.erase (.unnamed u)).pushAbsList As).abs ↔ B ∈ Ω_l.abs ∨ B ∈ As := by
      intro B; simp [State.pushAbsList]
    have hcl_imp : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', u', herase_imp hg, hc⟩
      · rcases hmemΩ'.mp hB with hB₀ | hBA
        · exact .inr ⟨B, hB₀, hc⟩
        · exact .inl ⟨_, _, hlook, ToAbs.containsLoanShr_imp htoAbs.toToAbs B hBA hc⟩
    have hcm_imp : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', u', herase_imp hg, hc⟩
      · rcases hmemΩ'.mp hB with hB₀ | hBA
        · exact .inr ⟨B, hB₀, hc⟩
        · exact .inl ⟨_, _, hlook, ToAbs.containsLoanMut_imp htoAbs.toToAbs B hBA hc⟩
    have hc_imp : ∀ ℓ, Ω_l.containsLoan ℓ → ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoan ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hg; cases hg
          obtain ⟨A, hA, hcA⟩ := ToAbs.toabs_exists_containsLoan htoAbs.toToAbs hc
          exact .inr ⟨A, hmemΩ'.mpr (.inr hA), hcA⟩
        · exact .inl ⟨id', u', herase_of hg heq, hc⟩
      · exact .inr ⟨B, hmemΩ'.mpr (.inl hB), hc⟩
    have hcb_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ((Ω_l.erase (.unnamed u)).pushAbsList As).containsBorrowShrRes ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hg; cases hg
          obtain ⟨A, hA, hcA⟩ := (ToAbs.containsBorrowShrRes_iff' htoAbs.toToAbs ℓ).mpr hc
          exact .inr ⟨A, hmemΩ'.mpr (.inr hA), hcA⟩
        · exact .inl ⟨id', u', herase_of hg heq, hc⟩
      · exact .inr ⟨B, hmemΩ'.mpr (.inl hB), hc⟩
    imodintro; iexists ρ'; isplitl []; · ipureintro; exact hwf_res
    isplitr [Hwp]
    · iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
      isplitl []
      · ipureintro; dsimp only [State.pushAbsList, State.erase]; rw [hfold_tot]
        refine ⟨hnoTmp', hnd_abs', hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
          fun ℓ h => hshr_e' ℓ h, fun ℓ B hB hc => ?_, fun ℓ q hq => ?_, hS,
          fun ℓ v_shr hf => ?_, hagree', fun ℓ ℓ_pl he => ?_, hS_ext⟩
        · simp only [List.mem_append] at hB
          rcases hB with hB₀ | hBA
          · rw [hrq_o B hB₀]; exact hshr_a ℓ B hB₀ hc
          · rw [hrq_n B hBA]
            exact optQpLe_trans (hreq_As B hBA ℓ) (hle_fl ℓ (ToAbs.containsLoanShr_imp htoAbs.toToAbs B hBA hc))
        · obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
          exact ⟨hcb_imp ℓ hb, fun hc => hn (hcl_imp ℓ hc), hf⟩
        · obtain ⟨u_pl, hv_s, hSℓ, hnl, hmv⟩ := hval ℓ v_shr ((hfind_eq ℓ).symm.trans hf)
          exact ⟨u_pl, hv_s, hSℓ, hnl, hmv.congr_env fun σ _ => (hsym' σ).symm⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl he
          exact ⟨hc_imp ℓ h1, fun hc => h2 (hcl_imp ℓ hc), fun hc => h3 (hcm_imp ℓ hc), h4⟩
      isplitr [Henv_rest Habs Habs_new Hpool]; · iexact Hinv
      isplitr [Habs Habs_new Hpool]
      · dsimp only [State.pushAbsList, State.erase]
        iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id' w} _ => OwnIdEntry.congr_env (fun _ =>
          lookup?_copyBackVars_ne fun A _ => identToHLLC_ne_backVar id' A.absId) fun σ _ => (hsym' σ).symm)
        iexact Henv_rest
      isplitr [Hpool]
      · dsimp only [State.pushAbsList, State.erase]
        iapply (OwnAbsList.pushAbsList Ω_l.abs As).2
        isplitl [Habs]
        · have hbo : ∀ B ∈ Ω_l.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B hB =>
            lookup?_copyBackVars_ne fun A hA heq => hdisj_id B hB A hA (backVar_inj.mp heq)
          iapply (OwnAbsList.congr_fracs hrq_o hfl_o); iapply (OwnAbsList.congr_env hbo); iexact Habs
        · have hbn : ∀ A ∈ As, ρ'.lookup? (backVar A.absId) = ρ_out.lookup? (backVar A.absId) := fun A hA =>
            lookup?_copyBackVars_mem hA (hback_out A hA)
          iapply (OwnAbsList.congr_fracs hrq_n hfl_n)
          iapply (OwnAbsList.congr_env hbn); iexact Habs_new
      · iexact Hpool
    · rw [hwp_out Φ, hk_eq]; iexact Hwp
-- @@REGION sr-toabs END

-- @@REGION sr-absend BEGIN
-- @@REGION sr-absend END

-- @@REGION sr-reborrow BEGIN

/-! ### Shared reborrow (core: `v.allLoansShr = []`) -/

/-- Renaming a single `borrow^{s,r} ℓ₀` node to `ℓ₁` inside an environment entry, when `ℓ₁` is
    interpreted exactly like `ℓ₀` (`L ℓ₁ = L ℓ₀`, `S ℓ₁ = S ℓ₀`): the node keeps its token and its
    fraction moves from `ℓ₀` to `ℓ₁` in the entry's fraction map. -/
theorem rb_entry_rename {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v v' w w' : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hlook : v.lookup vh = some w) (hupd : v.update vh w' = some v') :
    OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id v ⊢
      ∃ q fb_ctx, ⌜FE id = FracMap.add (FracMap.single ℓ₀ q) fb_ctx⌝ ∗
        OwnIdEntry L S ρ uMap bMap
          (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) fb_ctx else FE id') LE id v' := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  have hbot : v'.isBot = v.isBot :=
    val_isBot_eq_of_update hlook hupd (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  have hno' : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v' = Bool.true := fun hn => by
    have hv0 := hno hn
    rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact valHasNoBorrowMutAndLoans_of_update hv0 rfl hupd
    · have := valHasNoBorrowMutAndLoans_of_lookup hv0 hlook
      simp [valHasNoBorrowMutAndLoans] at this
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    ihave Hw : ∃ q, ⌜fb_u = FracMap.single ℓ₀ q⌝ ∗
        OwnValLoanFrac (GF := GF) L S ρ (FracMap.single ℓ₁ q) fl_u w' u_llbc hu $$ [Hu]
    · rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
    icases Hw with ⟨%q, %hfbu, Hw⟩
    icases Hclose $$ %L %S %ρ %w' %u_llbc %hu %(FracMap.single ℓ₁ q) %fl_u %v'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    have hhe : hv' = hv := by
      rw [hllcValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hve; subst hhe
    iexists q, fb_ctx; isplitl []; · ipureintro; rw [hfb, hfbu]
    iapply (OwnIdEntry_equiv id v').mpr
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfl]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    ihave Hw : ∃ q, ⌜fb_u = FracMap.single ℓ₀ q⌝ ∗
        OwnShrPayload (GF := GF) L S ρ q_u a_u (FracMap.single ℓ₁ q) fl_u w' u_llbc hu $$ [Hu]
    · rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [OwnShrPayload]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr, Hcells⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr Hcells; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
      · dsimp only [OwnShrPayload]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr, Hcells⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr Hcells; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
    icases Hw with ⟨%q, %hfbu, Hw⟩
    icases Hclose $$ %L %S %ρ %w' %u_llbc %(FracMap.single ℓ₁ q) %fl_u %v'
      %⟨hupd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', _, _⟩ := h'
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    subst hve
    iexists q, fb_ctx; isplitl []; · ipureintro; rw [hfb, hfbu]
    iapply (OwnIdEntry_equiv id v').mpr
    iexists v_llbc', hv
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfl]; iexact Hv'

/-- Post-composition of an abstraction's outgoing shared-borrow bag. -/
theorem rb_interpAbs_post {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {A A' : RegionAbs} {v_back : HLLC.Val} {q_req f_out f_out' : FracMap}
    {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hfout' : ∀ ℓ, (f_out' ℓ).isSome = A'.containsBorrowShrRes ℓ)
    (hpost : ∀ ls, ls.Nodup → (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls) →
      shrTokBag (GF := GF) L S f_out ls ⊢
        ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (f_out' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗ shrTokBag L S f_out' ls') :
    InterpAbs (GF := GF) E prog_hllc L S A v_back q_req rawHeld f_out ⊢
      InterpAbs E prog_hllc L S A' v_back q_req rawHeld f_out' := by
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len]
  iintro ⟨%hfout, Hfun⟩
  isplitl []; · ipureintro; exact hfout'
  iintro %loanHVs %hlen
  icases Hfun $$ %loanHVs %hlen with ⟨%retHVs, %hret, Hvs⟩
  iexists retHVs
  isplitl []; · ipureintro; exact hret
  iintro %ls_in %hcov Hmut Hshr Hraw
  imod Hvs $$ %ls_in %hcov Hmut Hshr Hraw with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hout, Hshr_out⟩
  icases (hpost ls_out hnd_out hcov_out) $$ Hshr_out with ⟨%ls', %hls', Hshr'⟩
  imodintro; iexists ls'
  isplitl []; · ipureintro; exact hls'
  iframe Hout Hshr'

/-- Depositing a token at `ℓ₁` into a bag (generic list bookkeeping). -/
theorem rb_bag_deposit {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap} {ls : List Loan} (ℓ : Loan) (q : ShrFrac)
    (hls : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    optShrTok (GF := GF) L S ℓ (some q) ∗ shrTokBag L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ', ((FracMap.add (FracMap.single ℓ q) f) ℓ').isSome = Bool.true → ℓ' ∈ ls'⌝ ∗
        shrTokBag L S (FracMap.add (FracMap.single ℓ q) f) ls' := by
  iintro H
  ihave H' := (shrTokBag_deposit_single L S ℓ q hls hcov) $$ H
  iexists (if ℓ ∈ ls then ls else ℓ :: ls); iframe H'; ipureintro
  refine ⟨by by_cases hm : ℓ ∈ ls <;> simp [hm, hls], fun ℓ' h => ?_⟩
  rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
  rcases h with h | h
  · have : ℓ' = ℓ := by by_cases he : ℓ' = ℓ; exact he; simp [FracMap.single, he] at h
    subst this; by_cases hm : ℓ' ∈ ls <;> simp [hm]
  · have := hcov ℓ' h; by_cases hm : ℓ ∈ ls <;> simp [hm, this]

/-- Moving (part of) the `ℓ₀`-token of a bag onto `ℓ₁` when `ℓ₁` is interpreted like `ℓ₀`. -/
theorem rb_bag_move {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) (keep : Bool) {f : FracMap} {ls : List Loan}
    (hls : ls.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls) (hf₀ : (f ℓ₀).isSome = Bool.true) :
    shrTokBag (GF := GF) L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, ((fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ℓ).isSome =
          Bool.true → ℓ ∈ ls'⌝ ∗
        shrTokBag L S (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ls' := by
  obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hf₀
  have hmem : ℓ₀ ∈ ls := hcov ℓ₀ hf₀
  have hren : ∀ q, optShrTok (GF := GF) L S ℓ₀ (some q) ⊢ optShrTok L S ℓ₁ (some q) := fun q => by
    dsimp only [optShrTok]; rw [hLℓ, hSℓ]
  let fm : FracMap := fun ℓ' => if ℓ' == ℓ₀ then none else f ℓ'
  have hcovm : ∀ ℓ, (fm ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ h => by
    simp only [fm] at h; split at h
    · simp at h
    · exact hcov ℓ h
  iintro Hbag
  icases (shrTokBag_extract_single L S hq₀ hmem hls).1 $$ Hbag with ⟨Htok, Hrest⟩
  ihave Hmid : (∃ (qm : ShrFrac) (g : FracMap) (lsg : List Loan),
      ⌜lsg.Nodup ∧ (∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ lsg) ∧
        (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) = some qm ∧
        g = fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none) else f ℓ⌝ ∗
      optShrTok (GF := GF) L S ℓ₁ (some qm) ∗ shrTokBag L S g lsg) $$ [Htok Hrest]
  · cases keep with
    | true =>
      ihave Hsplit : optShrTok (GF := GF) L S ℓ₀ (some q₀.half) ∗ optShrTok L S ℓ₀ (some q₀.half) $$ [Htok]
      · iapply (optShrTok_split L S ℓ₀ (some q₀.half) (some q₀.half)).1
        have : optQpAdd (some q₀.half) (some q₀.half) = some q₀ := optQpAdd_half_self (some q₀)
        rw [this]; iexact Htok
      icases Hsplit with ⟨Hk, Hm⟩
      icases (rb_bag_deposit ℓ₀ q₀.half hls hcovm) $$ [Hk Hrest] with ⟨%lsg, ⟨%hlsg, %hcovg⟩, Hg⟩
      · iframe Hk Hrest
      iexists q₀.half, _, lsg
      isplitl []
      · ipureintro
        refine ⟨hlsg, hcovg, by simp [hq₀], ?_⟩
        funext ℓ; simp only [FracMap.add_apply, FracMap.single, fm, hq₀, Option.map_some, ↓reduceIte]
        by_cases h0 : ℓ = ℓ₀
        · subst h0; simp [optQpAdd]
        · simp [h0, optQpAdd]
      iframe Hg; iapply (hren q₀.half) $$ Hm
    | false =>
      iexists q₀, fm, ls
      isplitl []
      · ipureintro; refine ⟨hls, hcovm, by simp [hq₀], ?_⟩
        funext ℓ; simp only [fm]; by_cases h0 : ℓ = ℓ₀ <;> simp [h0]
      iframe Hrest; iapply (hren q₀) $$ Htok
  icases Hmid with ⟨%qm, %g, %lsg, ⟨%hlsg, %hcovg, %hqm, %hg⟩, Hm, Hg⟩
  icases (rb_bag_deposit ℓ₁ qm hlsg hcovg) $$ [Hm Hg] with ⟨%ls', ⟨%hls', %hcov'⟩, Hres⟩
  · iframe Hm Hg
  have hfeq : FracMap.add (FracMap.single ℓ₁ qm) g =
      (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) := by
    funext ℓ; rw [hg, hqm]; simp only [FracMap.add_apply, FracMap.single]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hne.symm, optQpAdd]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte, h0, beq_iff_eq]
        exact optQpAdd_comm (some qm) (f ℓ)
      · simp [h0, h1, optQpAdd]
  rw [hfeq] at hcov'
  iexists ls'; isplitl []; · ipureintro; exact ⟨hls', hcov'⟩
  have hent : shrTokBag (GF := GF) L S (FracMap.add (FracMap.single ℓ₁ qm) g) ls' ⊢
      shrTokBag L S (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ls' := by
    rw [hfeq]
  iapply hent; iexact Hres

/-- Renaming one `borrow^{s,r} ℓ₀` node of an abstraction to `ℓ₁` (with `ℓ₁` interpreted like
    `ℓ₀`): the outgoing bag splits/moves its `ℓ₀`-token onto `ℓ₁`. -/
theorem rb_abs_rename {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} {B B' : RegionAbs} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hid : B'.absId = B.absId)
    (hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B)
    (hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B)
    (hb₀ : B.containsBorrowShrRes ℓ₀ = Bool.true) (hb₁ : B'.containsBorrowShrRes ℓ₁ = Bool.true)
    (hbo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, B'.containsLoanShr ℓ = B.containsLoanShr ℓ)
    (htrip : ∀ ℓs p ℓ, NestedShrTriple B'.vals ℓs p ℓ → NestedShrTriple B.vals ℓs p ℓ) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out B ⊢
      OwnAbsEntry E prog_hllc L S ρ q_req
        (fun ℓ => if ℓ == ℓ₀ then (if B'.containsBorrowShrRes ℓ₀ then (f_out ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f_out ℓ₁)
            (if B'.containsBorrowShrRes ℓ₀ then (f_out ℓ₀).map ShrFrac.half else f_out ℓ₀) else f_out ℓ) B' := by
  iintro HB
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %hdom⟩
  have hf₀ : (f_out ℓ₀).isSome = Bool.true := by rw [hdom.2 ℓ₀]; exact hb₀
  dsimp only [OwnAbsEntry]
  icases HB with ⟨#HagB, %v_back, %rawHeld, ⟨%hlook, %hq⟩, Hraw, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ HagB
  iexists v_back, rawHeld
  isplitl []; · ipureintro; rw [hid]; exact ⟨hlook, fun ℓ h => by rw [hlshr]; exact hq ℓ h⟩
  isplitl [Hraw]; · iexact Hraw
  iapply (rb_interpAbs_post hmut hbor ?_ (fun ls hls hcov =>
    rb_bag_move hne hLℓ hSℓ (B'.containsBorrowShrRes ℓ₀) hls hcov hf₀)) $$ Hinterp
  intro ℓ
  by_cases h0 : ℓ = ℓ₀
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    cases hc : B'.containsBorrowShrRes ℓ <;> simp [hf₀]
  · by_cases h1 : ℓ = ℓ₁
    · subst h1
      simp only [beq_iff_eq, h0, ↓reduceIte, beq_self_eq_true, hb₁, mrg_optQpAdd_isSome]
      cases B'.containsBorrowShrRes ℓ₀ <;> simp [hf₀]
    · simp only [beq_iff_eq, h0, h1, ↓reduceIte]; rw [hdom.2 ℓ, hbo ℓ h0 h1]

theorem rb_val_activeLoanMutTys_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : activeLoanMutTys w = activeLoanMutTys u) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeLoanMutTys] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeLoanMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeLoanMutTys, ih₁ hvl hup]

theorem rb_val_activeBorrowMutTys_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : activeBorrowMutTys w = activeBorrowMutTys u) (hty : w.ty = u.ty) :
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeBorrowMutTys] using ih hvl hup
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simp [activeBorrowMutTys, val_ty_update hvl hup hty]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeBorrowMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeBorrowMutTys, ih₁ hvl hup]

theorem rb_val_containsLoanShr_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanShr] using ih hvl hup
  | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoanShr, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanShr, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanShr, ih₁ hvl hup]

theorem rb_val_containsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      all_goals simp [Val.containsBorrowShrRes, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hvl]
      · simp [Val.containsBorrowShrRes, ih₁ hvl]

/-- Accounting relation for moving fractions between `ℓ₀` and `ℓ₁`. -/
def rbAcct (ℓ₀ ℓ₁ : Loan) (T T' : FracMap) : Prop :=
  (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → T' ℓ = T ℓ) ∧ optQpAdd (T' ℓ₀) (T' ℓ₁) = optQpAdd (T ℓ₀) (T ℓ₁)

theorem rbAcct.refl (ℓ₀ ℓ₁ : Loan) (T : FracMap) : rbAcct ℓ₀ ℓ₁ T T := ⟨fun _ _ _ => rfl, rfl⟩

theorem rbAcct.trans {ℓ₀ ℓ₁ : Loan} {T T' T'' : FracMap} (h₁ : rbAcct ℓ₀ ℓ₁ T T')
    (h₂ : rbAcct ℓ₀ ℓ₁ T' T'') : rbAcct ℓ₀ ℓ₁ T T'' :=
  ⟨fun ℓ h0 h1 => (h₂.1 ℓ h0 h1).trans (h₁.1 ℓ h0 h1), h₂.2.trans h₁.2⟩

theorem rbAcct.add_right {ℓ₀ ℓ₁ : Loan} {T T' : FracMap} (h : rbAcct ℓ₀ ℓ₁ T T') (R : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add T R) (FracMap.add T' R) := by
  refine ⟨fun ℓ h0 h1 => by simp only [FracMap.add_apply, h.1 ℓ h0 h1], ?_⟩
  simp only [FracMap.add_apply]
  apply srQv_inj; intro p; have := congrArg (fun x => srQv x p) h.2; simp only [srQv_add] at this ⊢; grind

theorem rbAcct.add_left {ℓ₀ ℓ₁ : Loan} {T T' : FracMap} (h : rbAcct ℓ₀ ℓ₁ T T') (R : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add R T) (FracMap.add R T') := by
  refine ⟨fun ℓ h0 h1 => by simp only [FracMap.add_apply, h.1 ℓ h0 h1], ?_⟩
  simp only [FracMap.add_apply]
  apply srQv_inj; intro p; have := congrArg (fun x => srQv x p) h.2; simp only [srQv_add] at this ⊢; grind

theorem rbAcct.single_move {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (q : ShrFrac) (c : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add (FracMap.single ℓ₀ q) c) (FracMap.add (FracMap.single ℓ₁ q) c) := by
  refine ⟨fun ℓ h0 h1 => by simp [FracMap.add_apply, FracMap.single, h0, h1], ?_⟩
  simp only [FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, Ne.symm hne]
  apply srQv_inj; intro p; simp only [srQv_add, srQv_none]; grind

theorem rb_acct_keep (x y : Option ShrFrac) :
    optQpAdd (x.map ShrFrac.half) (optQpAdd y (x.map ShrFrac.half)) = optQpAdd x y := by
  apply srQv_inj; intro p; have hh := congrArg (fun z => srQv z p) (optQpAdd_half_self x)
  simp only [srQv_add] at hh ⊢; grind

theorem rb_step_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {LE : Ident → FracMap}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' : State} {h : Hole} {w w' : Val} {τ : Ty}
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (FE : Ident → FracMap) :
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id v) ⊢
      ∃ FE', ⌜Ω'.abs = Ω.abs ∧ rbAcct ℓ₀ ℓ₁ (foldEnvFrac Ω.env FE) (foldEnvFrac Ω'.env FE')⌝ ∗
        ([∗map] id ↦ v ∈ Ω'.env, OwnIdEntry L S ρ uMap bMap FE' LE id v) := by
  obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  subst hΩ'
  iintro Henv
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (rb_entry_rename hLℓ hSℓ hnode hvl hvu) $$ Hid with ⟨%q, %fb_ctx, %hFE, Hid'⟩
  iexists (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) fb_ctx else FE id')
  isplitl []
  · ipureintro; refine ⟨rfl, ?_⟩
    have hset := foldEnvFrac_set_of_some FE (FracMap.add (FracMap.single ℓ₁ q) fb_ctx) (w := v_root') hget
    simp only at hset
    dsimp only [State.set]
    rw [hset, foldEnvFrac_delete FE hget, hFE]
    exact (rbAcct.single_move hne q fb_ctx).add_right _
  · dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
    isplitl [Hid']; · iexact Hid'
    iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
    · cases hdel
    · rename_i hne_id
      have hne' : id' ≠ id := fun he => hne_id (by subst he; rfl)
      exact OwnIdEntry.congr_frac (by simp [beq_false_of_ne hne'])

theorem rb_step_abs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {FR : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' : State} {h : Hole} {w w' : Val} {τ : Ty}
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (FO : AbsId → FracMap) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO Ω.abs ⊢
      ∃ FO', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          rbAcct ℓ₀ ℓ₁ (foldAbsFrac Ω.abs FO) (foldAbsFrac Ω'.abs FO')⌝ ∗
        OwnAbsList E prog_hllc L S ρ FR FO' Ω'.abs := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl w'
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hb₀ : B.containsBorrowShrRes ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rb_val_containsBorrowShrRes_of_lookup hvl
      (by rcases hnode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.containsBorrowShrRes])⟩
  have hb₁ : B'.containsBorrowShrRes ℓ₁ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rb_val_containsBorrowShrRes_of_lookup hlk''
      (by rcases hnode with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsBorrowShrRes])⟩
  have hbo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun ℓ h0 h1 =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu (by
      rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Val.containsBorrowShrRes, beq_false_of_ne h0, beq_false_of_ne h1]))
  have hlshr : ∀ ℓ, B'.containsLoanShr ℓ = B.containsLoanShr ℓ := fun ℓ =>
    list_set_any_eq _ hidx (rb_val_containsLoanShr_of_update hvl hvu
      (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  iintro Habs
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  ihave HB' := (rb_abs_rename (B := B) (B' := B') hne hLℓ hSℓ rfl hmut hbor hb₀ hb₁ hbo hlshr
    (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
      (ShrSkelLe.of_noLoanShr (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))))) $$ HB
  iexists (fun a => if a == B.absId then
    (fun ℓ => if ℓ == ℓ₀ then (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else none)
      else if ℓ == ℓ₁ then optQpAdd (FO B.absId ℓ₁)
        (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else FO B.absId ℓ₀)
      else FO B.absId ℓ) else FO a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC]
    · simp only [State.updateAbsVals]
      rw [foldAbsFrac_updateAbsVals, foldAbsFrac_removeAbs FO hB hnd, foldAbsFrac_removeAbs _ hB hnd]
      have hcongr : foldAbsFrac (Ω.abs.filter fun C => C.absId != B.absId)
          (fun a => if a == B.absId then
            (fun ℓ => if ℓ == ℓ₀ then (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else none)
              else if ℓ == ℓ₁ then optQpAdd (FO B.absId ℓ₁)
                (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else FO B.absId ℓ₀)
              else FO B.absId ℓ) else FO a) =
          foldAbsFrac (Ω.abs.filter fun C => C.absId != B.absId) FO := by
        refine foldAbsFrac_congr fun C hC => ?_
        have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
        simp [hne_C]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hcongr]
      refine rbAcct.add_right ⟨fun ℓ h0 h1 => by simp [beq_false_of_ne h0, beq_false_of_ne h1], ?_⟩ _
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne]
      cases B'.containsBorrowShrRes ℓ₀
      · simp only [Bool.false_eq_true, ↓reduceIte, optQpAdd_none_left]; exact optQpAdd_comm _ _
      · simp only [↓reduceIte]; exact rb_acct_keep _ _
  · simp only [State.updateAbsVals]
    iapply (OwnAbsList.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
    isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
    iapply (OwnAbsList.congr_fracs (fun _ _ => rfl) fun C hC => ?_) $$ Hrest
    have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
    simp [hne_C]

/-- Multi-step borrow renaming `ℓ₀ → ℓ₁` (`RewriteBorrowShrRes`) on raw environment/abstraction
    ownership, tracking the aggregated fraction accounting. -/
theorem rb_rewrite_steps {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {LE : Ident → FracMap} {FR : AbsId → FracMap}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {Ωa Ωb : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb) :
    ∀ (FE : Ident → FracMap) (FO : AbsId → FracMap), (Ωa.abs.map RegionAbs.absId).Nodup →
      ([∗map] id ↦ v ∈ Ωa.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id v) ∗
        OwnAbsList E prog_hllc L S ρ FR FO Ωa.abs ⊢
      ∃ FE' FO', ⌜Ωb.abs.map RegionAbs.absId = Ωa.abs.map RegionAbs.absId ∧
          rbAcct ℓ₀ ℓ₁ (FracMap.add (foldEnvFrac Ωa.env FE) (foldAbsFrac Ωa.abs FO))
            (FracMap.add (foldEnvFrac Ωb.env FE') (foldAbsFrac Ωb.abs FO'))⌝ ∗
        ([∗map] id ↦ v ∈ Ωb.env, OwnIdEntry L S ρ uMap bMap FE' LE id v) ∗
        OwnAbsList E prog_hllc L S ρ FR FO' Ωb.abs := by
  induction hrew with
  | refl =>
    intro FE FO _
    iintro ⟨Henv, Habs⟩; iexists FE, FO; isplitl []; · ipureintro; exact ⟨rfl, rbAcct.refl _ _ _⟩
    iframe Henv Habs
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    intro FE FO hnd
    iintro H
    icases (ih FE FO hnd) $$ H with ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    cases hia : h.insideAbs
    · icases (rb_step_env (τ := τ) hne hLℓ hSℓ (Or.inl ⟨rfl, rfl⟩) hia hlook hupd FE₁) $$ Henv₁ with
        ⟨%FE₂, ⟨%habs_eq, %hacc₂⟩, Henv₂⟩
      iexists FE₂, FO₁
      isplitl []
      · ipureintro; refine ⟨by rw [habs_eq, hid₁], hacc₁.trans ?_⟩
        rw [habs_eq]; exact hacc₂.add_right _
      iframe Henv₂; rw [habs_eq]; iexact Habs₁
    · icases (rb_step_abs (τ := τ) hne hLℓ hSℓ (Or.inl ⟨rfl, rfl⟩) hia hlook hupd hnd₁ FO₁) $$ Habs₁ with
        ⟨%FO₂, ⟨%henv_eq, %hid₂, %hacc₂⟩, Habs₂⟩
      iexists FE₁, FO₂
      isplitl []
      · ipureintro; refine ⟨by rw [hid₂, hid₁], hacc₁.trans ?_⟩
        rw [henv_eq]; exact hacc₂.add_left _
      iframe Habs₂; rw [henv_eq]; iexact Henv₁
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    intro FE FO hnd
    iintro H
    icases (ih FE FO hnd) $$ H with ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    cases hia : h.insideAbs
    · icases (rb_step_env (τ := τ) hne hLℓ hSℓ (Or.inr ⟨rfl, rfl⟩) hia hlook hupd FE₁) $$ Henv₁ with
        ⟨%FE₂, ⟨%habs_eq, %hacc₂⟩, Henv₂⟩
      iexists FE₂, FO₁
      isplitl []
      · ipureintro; refine ⟨by rw [habs_eq, hid₁], hacc₁.trans ?_⟩
        rw [habs_eq]; exact hacc₂.add_right _
      iframe Henv₂; rw [habs_eq]; iexact Habs₁
    · icases (rb_step_abs (τ := τ) hne hLℓ hSℓ (Or.inr ⟨rfl, rfl⟩) hia hlook hupd hnd₁ FO₁) $$ Habs₁ with
        ⟨%FO₂, ⟨%henv_eq, %hid₂, %hacc₂⟩, Habs₂⟩
      iexists FE₁, FO₂
      isplitl []
      · ipureintro; refine ⟨by rw [hid₂, hid₁], hacc₁.trans ?_⟩
        rw [henv_eq]; exact hacc₂.add_left _
      iframe Habs₂; rw [henv_eq]; iexact Henv₁

/-- `w'` is `w` with some `borrow^{s,r} ℓ₀` nodes renamed to `ℓ₁`. -/
inductive RbRen (ℓ₀ ℓ₁ : Loan) : Val → Val → Prop where
  | refl (w : Val) : RbRen ℓ₀ ℓ₁ w w
  | shr (τ : Ty) : RbRen ℓ₀ ℓ₁ (.borrowShr ℓ₀ τ) (.borrowShr ℓ₁ τ)
  | res (τ : Ty) : RbRen ℓ₀ ℓ₁ (.borrowRes ℓ₀ τ) (.borrowRes ℓ₁ τ)
  | pair {a a' b b' : Val} : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ b b' → RbRen ℓ₀ ℓ₁ (.pair a b) (.pair a' b')
  | left {a a' : Val} (τ : Ty) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.left a τ) (.left a' τ)
  | right {a a' : Val} (τ : Ty) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.right a τ) (.right a' τ)
  | borrowMut {a a' : Val} (ℓ : Loan) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.borrowMut ℓ a) (.borrowMut ℓ a')
  | loanShr {a a' : Val} (ℓ : Loan) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.loanShr ℓ a) (.loanShr ℓ a')

theorem RbRen.trans {ℓ₀ ℓ₁ : Loan} {a b c : Val} (h₁ : RbRen ℓ₀ ℓ₁ a b) (h₂ : RbRen ℓ₀ ℓ₁ b c) :
    RbRen ℓ₀ ℓ₁ a c := by
  induction h₁ generalizing c with
  | refl => exact h₂
  | shr τ => cases h₂ with
    | refl => exact .shr τ
    | shr => exact .shr τ
  | res τ => cases h₂ with
    | refl => exact .res τ
    | res => exact .res τ
  | pair _ _ ih₀ ih₁ => cases h₂ with
    | refl => exact .pair (ih₀ (.refl _)) (ih₁ (.refl _))
    | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | left τ _ ih => cases h₂ with
    | refl => exact .left τ (ih (.refl _))
    | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases h₂ with
    | refl => exact .right τ (ih (.refl _))
    | right _ h => exact .right τ (ih h)
  | borrowMut ℓ _ ih => cases h₂ with
    | refl => exact .borrowMut ℓ (ih (.refl _))
    | borrowMut _ h => exact .borrowMut ℓ (ih h)
  | loanShr ℓ _ ih => cases h₂ with
    | refl => exact .loanShr ℓ (ih (.refl _))
    | loanShr _ h => exact .loanShr ℓ (ih h)

/-- A single-node rename at a hole is an `RbRen`. -/
theorem RbRen.of_update {ℓ₀ ℓ₁ : Loan} {v v' w w' : Val} {vh : ValHole}
    (hw : RbRen ℓ₀ ℓ₁ w w') (hvl : v.lookup vh = some w) (hvu : v.update vh w' = some v') :
    RbRen ℓ₀ ℓ₁ v v' := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .left τ (ih hvl hup)
  | right z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .right τ (ih hvl hup)
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .borrowMut ℓ (ih hvl hup)
  | loanShr ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .loanShr ℓ (ih hvl hup)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact .pair (ih₀ hvl hup) (.refl _)
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact .pair (.refl _) (ih₁ hvl hup)

/-- Facts preserved by `RbRen`. -/
theorem RbRen.props {ℓ₀ ℓ₁ : Loan} {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w') :
    (∀ ℓ, w'.containsLoanShr ℓ = w.containsLoanShr ℓ) ∧
    (∀ ℓ, w'.containsLoanMut ℓ = w.containsLoanMut ℓ) ∧
    (∀ ℓ, w'.containsBorrowMut ℓ = w.containsBorrowMut ℓ) ∧
    (∀ σ, w'.containsSym σ = w.containsSym σ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w'.containsBorrowShrRes ℓ = w.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w'.containsLoan ℓ = w.containsLoan ℓ) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true →
      w'.containsBorrowShrRes ℓ = Bool.true ∨ (ℓ = ℓ₀ ∧ w'.containsBorrowShrRes ℓ₁ = Bool.true)) ∧
    (∀ ℓ, w'.containsBorrowShrRes ℓ = Bool.true →
      w.containsBorrowShrRes ℓ = Bool.true ∨ (ℓ = ℓ₁ ∧ w.containsBorrowShrRes ℓ₀ = Bool.true)) ∧
    w'.ty = w.ty ∧ activeLoanMutTys w' = activeLoanMutTys w ∧ activeBorrowMutTys w' = activeBorrowMutTys w := by
  induction h with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ h => .inl h, fun _ h => .inl h, rfl, rfl, rfl⟩
  | shr τ | res τ =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun ℓ h0 h1 => ?_, fun ℓ h0 h1 => ?_,
      fun ℓ h => ?_, fun ℓ h => ?_, rfl, rfl, rfl⟩
    · simp [Val.containsBorrowShrRes, beq_false_of_ne h0, beq_false_of_ne h1]
    · simp [Val.containsLoan, beq_false_of_ne h0, beq_false_of_ne h1]
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at h ⊢; subst h; exact .inr ⟨rfl, by simp⟩
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at h ⊢; subst h; exact .inr ⟨rfl, by simp⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih₀
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := ih₁
    refine ⟨fun ℓ => by simp [Val.containsLoanShr, a1, b1], fun ℓ => by simp [Val.containsLoanMut, a2, b2],
      fun ℓ => by simp [Val.containsBorrowMut, a3, b3], fun σ => by simp [Val.containsSym, a4, b4],
      fun ℓ h0 h1 => by simp [Val.containsBorrowShrRes, a5 ℓ h0 h1, b5 ℓ h0 h1],
      fun ℓ h0 h1 => by simp [Val.containsLoan, a6 ℓ h0 h1, b6 ℓ h0 h1], fun ℓ h => ?_, fun ℓ h => ?_,
      by simp [Val.ty, a9, b9], by simp [activeLoanMutTys, a10, b10], by simp [activeBorrowMutTys, a11, b11]⟩
    · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · rcases a7 ℓ h with h' | ⟨he, h'⟩
        · exact .inl (.inl h')
        · exact .inr ⟨he, .inl h'⟩
      · rcases b7 ℓ h with h' | ⟨he, h'⟩
        · exact .inl (.inr h')
        · exact .inr ⟨he, .inr h'⟩
    · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · rcases a8 ℓ h with h' | ⟨he, h'⟩
        · exact .inl (.inl h')
        · exact .inr ⟨he, .inl h'⟩
      · rcases b8 ℓ h with h' | ⟨he, h'⟩
        · exact .inl (.inr h')
        · exact .inr ⟨he, .inr h'⟩
  | left τ _ ih | right τ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih
    exact ⟨fun ℓ => by simpa [Val.containsLoanShr] using a1 ℓ, fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ => by simpa [Val.containsBorrowMut] using a3 ℓ, fun σ => by simpa [Val.containsSym] using a4 σ,
      fun ℓ h0 h1 => by simpa [Val.containsBorrowShrRes] using a5 ℓ h0 h1,
      fun ℓ h0 h1 => by simpa [Val.containsLoan] using a6 ℓ h0 h1,
      fun ℓ h => by simpa [Val.containsBorrowShrRes] using a7 ℓ (by simpa [Val.containsBorrowShrRes] using h),
      fun ℓ h => by simpa [Val.containsBorrowShrRes] using a8 ℓ (by simpa [Val.containsBorrowShrRes] using h),
      by simp [Val.ty, a9], by simpa [activeLoanMutTys] using a10, by simpa [activeBorrowMutTys] using a11⟩
  | borrowMut ℓ' _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := ih
    exact ⟨fun ℓ => by simpa [Val.containsLoanShr] using a1 ℓ, fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ => by simp [Val.containsBorrowMut, a3 ℓ], fun σ => by simpa [Val.containsSym] using a4 σ,
      fun ℓ h0 h1 => by simpa [Val.containsBorrowShrRes] using a5 ℓ h0 h1,
      fun ℓ h0 h1 => by simp [Val.containsLoan, a6 ℓ h0 h1],
      fun ℓ h => by simpa [Val.containsBorrowShrRes] using a7 ℓ (by simpa [Val.containsBorrowShrRes] using h),
      fun ℓ h => by simpa [Val.containsBorrowShrRes] using a8 ℓ (by simpa [Val.containsBorrowShrRes] using h),
      by simp [Val.ty, a9], by simpa [activeLoanMutTys] using a10, by simp [activeBorrowMutTys, a9]⟩
  | loanShr ℓ' _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih
    exact ⟨fun ℓ => by simp [Val.containsLoanShr, a1 ℓ], fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ => by simpa [Val.containsBorrowMut] using a3 ℓ, fun σ => by simpa [Val.containsSym] using a4 σ,
      fun ℓ h0 h1 => by simpa [Val.containsBorrowShrRes] using a5 ℓ h0 h1,
      fun ℓ h0 h1 => by simp [Val.containsLoan, a6 ℓ h0 h1],
      fun ℓ h => by simpa [Val.containsBorrowShrRes] using a7 ℓ (by simpa [Val.containsBorrowShrRes] using h),
      fun ℓ h => by simpa [Val.containsBorrowShrRes] using a8 ℓ (by simpa [Val.containsBorrowShrRes] using h),
      by simp [Val.ty, a9], by simpa [activeLoanMutTys] using a10, by simpa [activeBorrowMutTys] using a11⟩

/-- `ValMatchesLLBC` is invariant under renaming borrows `ℓ₀ → ℓ₁` when `ℓ₁` is interpreted like `ℓ₀`. -/
theorem RbRen.valMatchesLLBC {ℓ₀ ℓ₁ : Loan} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w') :
    ∀ {u : LLBC.Val} {hv : HLLC.Val}, ValMatchesLLBC L S ρ w u hv → ValMatchesLLBC L S ρ w' u hv := by
  induction h with
  | refl => exact id
  | shr τ | res τ => intro u hv hm; obtain ⟨u_s, hu, hs⟩ := hm; exact ⟨u_s, by rw [hLℓ]; exact hu, by rw [hSℓ]; exact hs⟩
  | pair _ _ ih₀ ih₁ =>
    intro u hv hm; obtain ⟨u₀, u₁, hv₀, hv₁, hu, hhv, h₀, h₁⟩ := hm
    exact ⟨u₀, u₁, hv₀, hv₁, hu, hhv, ih₀ h₀, ih₁ h₁⟩
  | left τ _ ih | right τ _ ih =>
    intro u hv hm; obtain ⟨u₀, τ', hv₀, hu, hsz, hhv, h₀⟩ := hm
    exact ⟨u₀, τ', hv₀, hu, hsz, hhv, ih h₀⟩
  | borrowMut ℓ _ ih =>
    intro u hv hm; obtain ⟨u₀, hu, h₀⟩ := hm; exact ⟨u₀, hu, ih h₀⟩
  | loanShr ℓ _ ih =>
    intro u hv hm; obtain ⟨hs, h₀⟩ := hm; exact ⟨hs, ih h₀⟩

def rbOptRel (ℓ₀ ℓ₁ : Loan) : Option Val → Option Val → Prop
  | none, none => True
  | some x, some x' => RbRen ℓ₀ ℓ₁ x x'
  | _, _ => False

theorem rbOptRel_refl (ℓ₀ ℓ₁ : Loan) : ∀ o : Option Val, rbOptRel ℓ₀ ℓ₁ o o
  | none => trivial
  | some x => RbRen.refl x

theorem RbRen.countLoanShr {ℓ₀ ℓ₁ : Loan} {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w') (ℓ : Loan) :
    w'.countLoanShr ℓ = w.countLoanShr ℓ := by
  induction h with
  | refl | shr | res => rfl
  | pair _ _ ih₀ ih₁ => simp [Val.countLoanShr, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.countLoanShr, ih]

theorem RbRen.findSharedLoan? {ℓ₀ ℓ₁ : Loan} {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w') (ℓ : Loan) :
    rbOptRel ℓ₀ ℓ₁ (w.findSharedLoan? ℓ) (w'.findSharedLoan? ℓ) := by
  induction h with
  | refl w => exact rbOptRel_refl _ _ _
  | shr _ | res _ => trivial
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?]
    revert ih₀ ih₁
    cases (Val.findSharedLoan? ℓ _) <;> cases (Val.findSharedLoan? ℓ _) <;>
      cases (Val.findSharedLoan? ℓ _) <;> cases (Val.findSharedLoan? ℓ _) <;>
      simp [rbOptRel, Option.orElse] <;> intros <;> assumption
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | @loanShr a a' ℓ' hren ih =>
    simp only [Val.findSharedLoan?]
    split
    · exact hren
    · exact ih

/-- State-level partial renaming of `borrow^{s,r} ℓ₀` nodes to `ℓ₁`. -/
structure RbStRen (ℓ₀ ℓ₁ : Loan) (Ωa Ωb : State) : Prop where
  env : ∀ id, rbOptRel ℓ₀ ℓ₁ (Ωa id) (Ωb id)
  abs : List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ωa.abs Ωb.abs

theorem rbOptRel_trans {ℓ₀ ℓ₁ : Loan} : ∀ {a b c : Option Val},
    rbOptRel ℓ₀ ℓ₁ a b → rbOptRel ℓ₀ ℓ₁ b c → rbOptRel ℓ₀ ℓ₁ a c
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h₁, h₂ => RbRen.trans h₁ h₂
  | none, some _, _, h, _ => h.elim
  | some _, none, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, some _, none, _, h => h.elim

theorem forall₂_rbRen_trans {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys zs : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → List.Forall₂ (RbRen ℓ₀ ℓ₁) ys zs → List.Forall₂ (RbRen ℓ₀ ℓ₁) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (RbRen.trans h₁ h₂) (forall₂_rbRen_trans t₁ t₂)

theorem forall₂_rbRen_refl {ℓ₀ ℓ₁ : Loan} : ∀ (xs : List Val), List.Forall₂ (RbRen ℓ₀ ℓ₁) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (forall₂_rbRen_refl xs)

theorem rb_forall₂_map {α : Type} {R : α → α → Prop} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x (f x)) → List.Forall₂ R xs (xs.map f)
  | [], _ => .nil
  | x :: _, h => .cons (h x (List.mem_cons_self ..)) (rb_forall₂_map fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem rb_forall₂_abs_refl {ℓ₀ ℓ₁ : Loan} : ∀ (As₀ : List RegionAbs),
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) As₀ As₀
  | [] => .nil
  | _ :: As => .cons ⟨rfl, forall₂_rbRen_refl _⟩ (rb_forall₂_abs_refl As)

theorem RbStRen.refl (ℓ₀ ℓ₁ : Loan) (Ω : State) : RbStRen ℓ₀ ℓ₁ Ω Ω :=
  ⟨fun _ => rbOptRel_refl _ _ _, rb_forall₂_abs_refl _⟩

theorem RbStRen.trans {ℓ₀ ℓ₁ : Loan} {Ωa Ωb Ωc : State} (h₁ : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    (h₂ : RbStRen ℓ₀ ℓ₁ Ωb Ωc) : RbStRen ℓ₀ ℓ₁ Ωa Ωc := by
  refine ⟨fun id => rbOptRel_trans (h₁.env id) (h₂.env id), ?_⟩
  have key : ∀ {Aa Ab Ac : List RegionAbs},
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Aa Ab →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ab Ac →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Aa Ac := by
    intro Aa Ab Ac h h'
    induction h generalizing Ac with
    | nil => cases h'; exact .nil
    | cons hab _ ih =>
      cases h' with
      | cons hbc t => exact .cons ⟨hab.1.trans hbc.1, forall₂_rbRen_trans hab.2 hbc.2⟩ (ih t)
  exact key h₁.abs h₂.abs

theorem forall₂_set_rbRen {ℓ₀ ℓ₁ : Loan} : ∀ {xs : List Val} {i : Nat} {a b : Val},
    xs[i]? = some a → RbRen ℓ₀ ℓ₁ a b → List.Forall₂ (RbRen ℓ₀ ℓ₁) xs (xs.set i b)
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, a, b, h, hr => by simp at h; subst h; exact .cons hr (forall₂_rbRen_refl xs)
  | x :: xs, i + 1, a, b, h, hr => .cons (.refl x) (forall₂_set_rbRen (by simpa using h) hr)

/-- One renaming step yields an `RbStRen`. -/
theorem RbStRen.of_step {ℓ₀ ℓ₁ : Loan} {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hw : RbRen ℓ₀ ℓ₁ w w') (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) :
    RbStRen ℓ₀ ℓ₁ Ω Ω' := by
  cases hia : h.insideAbs
  · obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => ?_, ?_⟩
    · simp only [State.set_apply]; split
      · rename_i he; have : id' = id := by simpa using he
        subst this; rw [hget]; exact RbRen.of_update hw hvl hvu
      · exact rbOptRel_refl _ _ _
    · exact rb_forall₂_abs_refl _
  · obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => rbOptRel_refl _ _ _, ?_⟩
    simp only [State.updateAbsVals]
    have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have hBid : B.absId = absId := by simpa using List.find?_some hfind
    refine rb_forall₂_map fun C hC => ?_
    by_cases hCid : C.absId = absId
    · have hCB : C = B := abs_eq_of_nodup_absId hnd hC hB (hCid.trans hBid.symm)
      subst hCB
      simp only [hCid, beq_self_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_set_rbRen hidx (RbRen.of_update hw hvl hvu)⟩
    · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_rbRen_refl _⟩

theorem rb_absIds_eq {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) xs ys →
    ys.map RegionAbs.absId = xs.map RegionAbs.absId
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [h.1, rb_absIds_eq t]

theorem RbStRen.of_rewrite {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb)
    (hnd : (Ωa.abs.map RegionAbs.absId).Nodup) : RbStRen ℓ₀ ℓ₁ Ωa Ωb := by
  induction hrew with
  | refl => exact RbStRen.refl _ _ _
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    have h₁ := ih
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := (rb_absIds_eq h₁.abs) ▸ hnd
    exact h₁.trans (RbStRen.of_step (.shr τ) hlook hupd hnd₁)
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    have h₁ := ih
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := (rb_absIds_eq h₁.abs) ▸ hnd
    exact h₁.trans (RbStRen.of_step (.res τ) hlook hupd hnd₁)

theorem rb_rewriteBorrowShr_toRes {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂ := by
  induction h with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq

theorem rb_forall₂_any_eq {ℓ₀ ℓ₁ : Loan} {P : Val → Bool}
    (hP : ∀ x y, RbRen ℓ₀ ℓ₁ x y → P y = P x) : ∀ {xs ys : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → ys.any P = xs.any P
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [hP _ _ h, rb_forall₂_any_eq hP t]

theorem rb_forall₂_listSumCnt {ℓ₀ ℓ₁ : Loan} {cnt : Val → Nat}
    (hc : ∀ x y, RbRen ℓ₀ ℓ₁ x y → cnt y = cnt x) : ∀ {xs ys : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → listSumCnt cnt ys = listSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    simp only [listSumCnt, List.map_cons, List.sum_cons] at *
    rw [hc _ _ h]; have := rb_forall₂_listSumCnt hc t; simp only [listSumCnt] at this; omega

theorem rb_absSumCnt_eq {ℓ₀ ℓ₁ : Loan} {cnt : Val → Nat}
    (hc : ∀ x y, RbRen ℓ₀ ℓ₁ x y → cnt y = cnt x) : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) xs ys →
    absSumCnt cnt ys = absSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [absSumCnt_cons, absSumCnt_cons, rb_forall₂_listSumCnt hc h.2, rb_absSumCnt_eq hc t]

theorem rb_forall₂_mem_left {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) xs ys →
    ∀ B ∈ ys, ∃ A ∈ xs, A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals
  | [], [], .nil => fun _ h => nomatch h
  | A :: _, _ :: _, .cons h t => fun B hB => by
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact ⟨A, List.mem_cons_self .., h⟩
    · obtain ⟨A', hA', h'⟩ := rb_forall₂_mem_left t B hB'; exact ⟨A', List.mem_cons_of_mem _ hA', h'⟩

theorem rb_forall₂_mem_right {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) xs ys →
    ∀ A ∈ xs, ∃ B ∈ ys, A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, B :: _, .cons h t => fun A hA => by
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ⟨B, List.mem_cons_self .., h⟩
    · obtain ⟨B', hB', h'⟩ := rb_forall₂_mem_right t A hA'; exact ⟨B', List.mem_cons_of_mem _ hB', h'⟩

theorem rb_forall₂_val_mem_left {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → ∀ y ∈ ys, ∃ x ∈ xs, RbRen ℓ₀ ℓ₁ x y
  | [], [], .nil => fun _ h => nomatch h
  | x :: _, _ :: _, .cons h t => fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨x', hx', h'⟩ := rb_forall₂_val_mem_left t y hy'; exact ⟨x', List.mem_cons_of_mem _ hx', h'⟩

theorem rb_forall₂_val_mem_right {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → ∀ x ∈ xs, ∃ y ∈ ys, RbRen ℓ₀ ℓ₁ x y
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, y :: _, .cons h t => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y, List.mem_cons_self .., h⟩
    · obtain ⟨y', hy', h'⟩ := rb_forall₂_val_mem_right t x hx'; exact ⟨y', List.mem_cons_of_mem _ hy', h'⟩

theorem RbStRen.env_fwd {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (h : RbStRen ℓ₀ ℓ₁ Ωa Ωb) {id : Ident}
    {v : Val} (hg : Ωa id = some v) : ∃ v', Ωb id = some v' ∧ RbRen ℓ₀ ℓ₁ v v' := by
  have := h.env id; rw [hg] at this
  cases hb : Ωb id with
  | none => rw [hb] at this; exact this.elim
  | some v' => rw [hb] at this; exact ⟨v', rfl, this⟩

theorem RbStRen.env_bwd {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (h : RbStRen ℓ₀ ℓ₁ Ωa Ωb) {id : Ident}
    {v' : Val} (hg : Ωb id = some v') : ∃ v, Ωa id = some v ∧ RbRen ℓ₀ ℓ₁ v v' := by
  have := h.env id; rw [hg] at this
  cases ha : Ωa id with
  | none => rw [ha] at this; exact this.elim
  | some v => rw [ha] at this; exact ⟨v, rfl, this⟩

/-- Generic transfer of a state-level "contains" predicate through `RbStRen`. -/
theorem RbStRen.contains_iff {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (h : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    {P : Val → Bool} (hP : ∀ x y, RbRen ℓ₀ ℓ₁ x y → P y = P x) :
    ((∃ id v, Ωb id = some v ∧ P v = Bool.true) ∨ (∃ A ∈ Ωb.abs, A.vals.any P = Bool.true)) ↔
    ((∃ id v, Ωa id = some v ∧ P v = Bool.true) ∨ (∃ A ∈ Ωa.abs, A.vals.any P = Bool.true)) := by
  constructor
  · rintro (⟨id, v', hg, hp⟩ | ⟨B, hB, hp⟩)
    · obtain ⟨v, hga, hr⟩ := h.env_bwd hg; exact .inl ⟨id, v, hga, by rw [← hP _ _ hr]; exact hp⟩
    · obtain ⟨A, hA, _, hr⟩ := rb_forall₂_mem_left h.abs B hB
      exact .inr ⟨A, hA, by rw [← rb_forall₂_any_eq hP hr]; exact hp⟩
  · rintro (⟨id, v, hg, hp⟩ | ⟨A, hA, hp⟩)
    · obtain ⟨v', hgb, hr⟩ := h.env_fwd hg; exact .inl ⟨id, v', hgb, by rw [hP _ _ hr]; exact hp⟩
    · obtain ⟨B, hB, _, hr⟩ := rb_forall₂_mem_right h.abs A hA
      exact .inr ⟨B, hB, by rw [rb_forall₂_any_eq hP hr]; exact hp⟩

theorem RbStRen.atMostOne {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (h : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    {cnt : Val → Nat} (hc : ∀ x y, RbRen ℓ₀ ℓ₁ x y → cnt y = cnt x) (ha : AtMostOneOf cnt Ωa) :
    AtMostOneOf cnt Ωb := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hpos => ?_, ?_, ?_⟩
  · obtain ⟨v₀, hga, hr⟩ := h.env_bwd hg; rw [hc _ _ hr]; exact h1 id v₀ hga
  · obtain ⟨u₁, hga₁, hr₁⟩ := h.env_bwd hg₁; obtain ⟨u₂, hga₂, hr₂⟩ := h.env_bwd hg₂
    rw [hc _ _ hr₂]; exact h2 id₁ id₂ u₁ u₂ hne hga₁ hga₂ (by rw [← hc _ _ hr₁]; exact hpos)
  · rw [rb_absSumCnt_eq hc h.abs]; exact h3
  · rintro ⟨⟨id, v, hg, hpos⟩, habs⟩
    obtain ⟨v₀, hga, hr⟩ := h.env_bwd hg
    exact h4 ⟨⟨id, v₀, hga, by rw [← hc _ _ hr]; exact hpos⟩, by rw [← rb_absSumCnt_eq hc h.abs]; exact habs⟩

theorem RbStRen.findSharedLoanVal? {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (h : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    {ℓ : Loan} (hua : AtMostOneOf (Val.countLoanShr ℓ) Ωa) :
    rbOptRel ℓ₀ ℓ₁ (Ωa.findSharedLoanVal? ℓ) (Ωb.findSharedLoanVal? ℓ) := by
  have hub := h.atMostOne (fun x y hr => RbRen.countLoanShr hr ℓ) hua
  have fwd : ∀ w, Ωa.findSharedLoanVal? ℓ = some w →
      ∃ w', Ωb.findSharedLoanVal? ℓ = some w' ∧ RbRen ℓ₀ ℓ₁ w w' := fun w hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hua).mp hf with ⟨id, z, hg, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
    · obtain ⟨z', hgb, hr⟩ := h.env_fwd hg
      have hrel := RbRen.findSharedLoan? hr ℓ; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inl ⟨id, z', hgb, hz'⟩), hrel⟩
    · obtain ⟨B, hB, _, hvals⟩ := rb_forall₂_mem_right h.abs A hA
      obtain ⟨z', hz'_mem, hr⟩ := rb_forall₂_val_mem_right hvals z hz_mem
      have hrel := RbRen.findSharedLoan? hr ℓ; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inr ⟨B, hB, z', hz'_mem, hz'⟩), hrel⟩
  have bwd : ∀ w', Ωb.findSharedLoanVal? ℓ = some w' →
      ∃ w, Ωa.findSharedLoanVal? ℓ = some w := fun w' hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hub).mp hf with ⟨id, z', hg, hz⟩ | ⟨B, hB, z', hz_mem, hz⟩
    · obtain ⟨z, hga, hr⟩ := h.env_bwd hg
      have hrel := RbRen.findSharedLoan? hr ℓ; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inl ⟨id, z, hga, hzz⟩)⟩
    · obtain ⟨A, hA, _, hvals⟩ := rb_forall₂_mem_left h.abs B hB
      obtain ⟨z, hz_mem', hr⟩ := rb_forall₂_val_mem_left hvals z' hz_mem
      have hrel := RbRen.findSharedLoan? hr ℓ; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inr ⟨A, hA, z, hz_mem', hzz⟩)⟩
  cases hfa : Ωa.findSharedLoanVal? ℓ with
  | none =>
    cases hfb : Ωb.findSharedLoanVal? ℓ with
    | none => trivial
    | some w' => obtain ⟨w, hw⟩ := bwd w' hfb; rw [hfa] at hw; cases hw
  | some w =>
    obtain ⟨w', hfb, hr⟩ := fwd w hfa
    rw [hfb]; exact hr

/-! #### Reborrow core (`v.allLoansShr = []`): pure value facts -/

theorem rb_srv_core {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    v_k = v ∧ splits = [] := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym _ _ _ _ => exact ⟨rfl, rfl⟩
  | left τ _ ih =>
    obtain ⟨h1, h2⟩ := ih (by simpa [Val.allLoansShr] using hc); exact ⟨by rw [h1], h2⟩
  | right τ _ ih =>
    obtain ⟨h1, h2⟩ := ih (by simpa [Val.allLoansShr] using hc); exact ⟨by rw [h1], h2⟩
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    obtain ⟨h1, h2⟩ := iha hc.1; obtain ⟨h3, h4⟩ := ihb hc.2
    exact ⟨by rw [h1, h3], by rw [h2, h4]; rfl⟩
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

theorem rb_srv_fresh_syms {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∀ σ, v_f.containsSym σ = Bool.true → Ω.FreshSym σ := by
  induction h with
  | lit _ | borrowShr _ _ => intro σ hc; simp [Val.containsSym] at hc
  | @sym _ σ' _ _ hfresh _ _ =>
    intro σ hc; simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hfresh
  | left _ _ ih | right _ _ ih => intro σ hc; exact ih σ (by simpa [Val.containsSym] using hc)
  | pair _ _ _ iha ihb =>
    intro σ hc; simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact iha σ hc
    · exact ihb σ hc
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    intro σ hc; exact ih σ (by simpa [Val.containsSym] using hc)

theorem rb_plain_props {v : Val} (hp : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoan ℓ = Bool.false) := by
  induction v with
  | lit _ | sym _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h1, h2⟩ := ih hp; exact ⟨fun ℓ => h1 ℓ, fun ℓ => h2 ℓ⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨a1, a2⟩ := ih₀ hp.1; obtain ⟨b1, b2⟩ := ih₁ hp.2
    exact ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ],
      fun ℓ => by simp [Val.containsLoan, a2 ℓ, b2 ℓ]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

/-- Shape facts of the core reborrow value `v` and its coarsening `v_f`. -/
theorem rb_srv_core_props {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    (∀ ℓ, v_f.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v_f.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_f.containsLoanMut ℓ = Bool.false) ∧ (∀ ℓ, v_f.containsBorrowMut ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoan ℓ = v.containsBorrowShrRes ℓ) ∧
    absValNoNestedRef v_f = Bool.true ∧ activeLoanMutTys v_f = [] ∧ activeBorrowMutTys v_f = [] := by
  induction h with
  | lit _ => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl⟩
  | borrowShr _ _ => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, rfl, rfl, rfl⟩
  | @sym w _ _ hplain _ _ _ =>
    obtain ⟨hp1, hp2⟩ := rb_plain_props hplain
    refine ⟨fun _ => rfl, fun ℓ => ?_, fun ℓ => (hp1 ℓ).symm, fun _ => rfl, fun _ => rfl,
      fun ℓ => by rw [hp1 ℓ, hp2 ℓ], rfl, rfl, rfl⟩
    cases hcs : w.containsLoanShr ℓ
    · rfl
    · have := Val.containsLoan_of_containsLoanShr hcs; rw [hp2 ℓ] at this; cases this
  | left τ _ ih | right τ _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih (by simpa [Val.allLoansShr] using hc)
    exact ⟨fun ℓ => h1 ℓ, fun ℓ => h2 ℓ, fun ℓ => h3 ℓ, fun ℓ => h4 ℓ, fun ℓ => h5 ℓ, fun ℓ => h6 ℓ,
      h7, h8, h9⟩
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := iha hc.1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ihb hc.2
    refine ⟨fun ℓ => by simp [Val.containsLoanShr, a1 ℓ, b1 ℓ], fun ℓ => by simp [Val.containsLoanShr, a2 ℓ, b2 ℓ],
      fun ℓ => by simp [Val.containsBorrowShrRes, a3 ℓ, b3 ℓ], fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ],
      fun ℓ => by simp [Val.containsBorrowMut, a5 ℓ, b5 ℓ],
      fun ℓ => by simp [Val.containsLoan, Val.containsBorrowShrRes, a6 ℓ, b6 ℓ],
      by simp [absValNoNestedRef, a7, b7], by simp [activeLoanMutTys, a8, b8],
      by simp [activeBorrowMutTys, a9, b9]⟩
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

/-- A loan whose shared value mentions a borrow of itself makes every value mentioning that borrow
    non-evaluable (derivations are finite). -/
theorem rb_evalVal_noSelf {Ω : State} {ρ : HLLCEnv} {ℓ : Loan} {w : Val}
    (hfind : Ω.findSharedLoanVal? ℓ = some w) (hw : w.containsBorrowShrRes ℓ = Bool.true) :
    ∀ {z : Val} {hv? : Option HLLC.Val}, EvalVal Ω ρ z hv? → z.containsBorrowShrRes ℓ = Bool.true → False := by
  intro z hv? hev
  induction hev with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => intro h; simp [Val.containsBorrowShrRes] at h
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih₀ h
    · exact ih₁ h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; exact ih (by simpa [Val.containsBorrowShrRes] using h)
  | @borrowShr ℓ' _ w' _ hf _ ih =>
    intro h
    have he : ℓ = ℓ' := by simpa [Val.containsBorrowShrRes] using h
    subst he; rw [hfind] at hf; cases hf; exact ih hw
  | @borrowRes ℓ' _ w' _ hf _ ih =>
    intro h
    have he : ℓ = ℓ' := by simpa [Val.containsBorrowShrRes] using h
    subst he; rw [hfind] at hf; cases hf; exact ih hw

theorem rb_evalVal_left_inv {Ω : State} {ρ : HLLCEnv} {v : Val} {τ : Ty} {hv : HLLC.Val}
    (h : EvalVal Ω ρ (.left v τ) (some hv)) : ∃ hv', hv = .inl hv' ∧ EvalVal Ω ρ v (some hv') := by
  generalize hx : (some hv : Option HLLC.Val) = x at h
  cases h with
  | left _ h₀ =>
    rename_i hv?
    cases hv? with
    | none => cases hx
    | some a => simp only [Option.map_some, Option.some.injEq] at hx; exact ⟨a, hx, h₀⟩

theorem rb_evalVal_right_inv {Ω : State} {ρ : HLLCEnv} {v : Val} {τ : Ty} {hv : HLLC.Val}
    (h : EvalVal Ω ρ (.right v τ) (some hv)) : ∃ hv', hv = .inr hv' ∧ EvalVal Ω ρ v (some hv') := by
  generalize hx : (some hv : Option HLLC.Val) = x at h
  cases h with
  | right _ h₀ =>
    rename_i hv?
    cases hv? with
    | none => cases hx
    | some a => simp only [Option.map_some, Option.some.injEq] at hx; exact ⟨a, hx, h₀⟩

theorem rb_evalVal_pair_inv {Ω : State} {ρ : HLLCEnv} {a b : Val} {hv : HLLC.Val}
    (h : EvalVal Ω ρ (.pair a b) (some hv)) :
    ∃ ha hb, hv = .pair ha hb ∧ EvalVal Ω ρ a (some ha) ∧ EvalVal Ω ρ b (some hb) := by
  generalize hx : (some hv : Option HLLC.Val) = x at h
  cases h with
  | pair h₀ h₁ =>
    rename_i hv₀? hv₁?
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hx
    | some a' =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hx
      | some b' => simp only [pairHLLCOpt, Option.some.injEq] at hx; exact ⟨a', b', hx, h₀, h₁⟩

/-- `ρ` binds every symbol of the coarsened value at the matching component of `hv`. -/
inductive RbBound (ρ : HLLCEnv) : Val → HLLC.Val → Prop where
  | sym {σ : SymId} {τ : Ty} {hv : HLLC.Val} (h : ρ.lookup? (symVar σ) = some hv) :
      RbBound ρ (.sym σ τ) hv
  | lit (l : Lit) (hv : HLLC.Val) : RbBound ρ (.lit l) hv
  | borrowShr (ℓ : Loan) (τ : Ty) (hv : HLLC.Val) : RbBound ρ (.borrowShr ℓ τ) hv
  | pair {a b : Val} {ha hb : HLLC.Val} : RbBound ρ a ha → RbBound ρ b hb → RbBound ρ (.pair a b) (.pair ha hb)
  | left {a : Val} (τ : Ty) {ha : HLLC.Val} : RbBound ρ a ha → RbBound ρ (.left a τ) (.inl ha)
  | right {a : Val} (τ : Ty) {ha : HLLC.Val} : RbBound ρ a ha → RbBound ρ (.right a τ) (.inr ha)

theorem RbBound.mono {ρ ρ' : HLLCEnv} {a : Val} {ha : HLLC.Val} (h : RbBound ρ a ha)
    (hρ : ∀ σ, a.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    RbBound ρ' a ha := by
  induction h with
  | sym h => exact .sym (by rw [hρ _ (by simp [Val.containsSym])]; exact h)
  | lit l hv => exact .lit l hv
  | borrowShr ℓ τ hv => exact .borrowShr ℓ τ hv
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
      (ih₁ fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
  | left τ _ ih => exact .left τ (ih fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
  | right τ _ ih => exact .right τ (ih fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))

theorem rb_mem_allSyms_iff {v : Val} {σ : SymId} : σ ∈ v.allSyms ↔ v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' _ => simp [Val.allSyms, Val.containsSym]
  | pair _ _ ih₀ ih₁ => simp [Val.allSyms, Val.containsSym, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.allSyms, Val.containsSym, ih]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.allSyms, Val.containsSym]

theorem rb_bound_bind {Ω : State} {ρ : HLLCEnv} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    ∀ {hv : HLLC.Val}, EvalVal Ω ρ v (some hv) → ∀ ρ₀, RbBound (bindValSymsEnv v_f hv ρ₀) v_f hv := by
  induction h with
  | lit l => intro hv _ ρ₀; exact .lit l hv
  | borrowShr ℓ τ => intro hv _ ρ₀; exact .borrowShr ℓ τ hv
  | sym _ _ _ _ => intro hv _ ρ₀; exact .sym (by simp [bindValSymsEnv])
  | left τ _ ih =>
    intro hv hev ρ₀
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_left_inv hev
    exact .left τ (ih (by simpa [Val.allLoansShr] using hc) hev' ρ₀)
  | right τ _ ih =>
    intro hv hev ρ₀
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_right_inv hev
    exact .right τ (ih (by simpa [Val.allLoansShr] using hc) hev' ρ₀)
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    intro hv hev ρ₀
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    obtain ⟨ha, hb, rfl, heva, hevb⟩ := rb_evalVal_pair_inv hev
    have h₀ := iha hc.1 heva ρ₀
    have h₁ := ihb hc.2 hevb (bindValSymsEnv a_f ha ρ₀)
    refine .pair (h₀.mono fun σ hcs => ?_) h₁
    refine lookup?_bindValSymsEnv_of_not_mem_allSyms b_f hb _ fun σ' hσ' heq => ?_
    rw [← symVar_inj.mp heq] at hσ'
    rcases hdisj σ with hd | hd
    · rw [hd] at hcs; cases hcs
    · rw [rb_mem_allSyms_iff, hd] at hσ'; cases hσ'
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

/-- Transport of `EvalVal` from `Ω_l` to the reborrowed state `Ω_o`: borrows of `ℓ₀` may be renamed
    to `ℓ₁`, and `ℓ₁` carries the coarsening `v_f` of the shared value `v` of `ℓ₀`. -/
theorem rb_evalVal_transport {Ω_l Ω_o : State} {ρ ρ' : HLLCEnv} {ℓ₀ ℓ₁ : Loan}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {hv_s : HLLC.Val}
    (hfind : ∀ ℓ w, Ω_l.findSharedLoanVal? ℓ = some w →
      ∃ w', RbRen ℓ₀ ℓ₁ w w' ∧ Ω_o.findSharedLoanVal? ℓ = some w')
    (hfind₀ : Ω_l.findSharedLoanVal? ℓ₀ = some v) (hfind₁ : Ω_o.findSharedLoanVal? ℓ₁ = some v_f)
    (hsrv : SharedReborrowVal Ω_l v v_k v_f splits) (hcore : v.allLoansShr = [])
    (hbound : RbBound ρ' v_f hv_s) (hev_v : EvalVal Ω_l ρ v (some hv_s))
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ∀ {z : Val} {hv? : Option HLLC.Val}, (∀ σ, z.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ) →
      EvalVal Ω_l ρ z hv? →
      (∀ z', RbRen ℓ₀ ℓ₁ z z' → EvalVal Ω_o ρ' z' hv?) ∧
      (∀ z_k z_f sp, SharedReborrowVal Ω_l z z_k z_f sp → z.allLoansShr = [] →
        ∀ hv, hv? = some hv → RbBound ρ' z_f hv → EvalVal Ω_o ρ' z_f (some hv)) := by
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ hv hhv hb => ?_⟩
    · cases hr; exact .lit l
    · cases hs with
      | lit => cases hhv; exact .lit l
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | sym σ' τ' =>
    have hnf : ¬ Ω_l.FreshSym σ' := hns σ' (by simp [Val.containsSym])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ hv hhv hb => ?_⟩
    · cases hr; rw [← hρ σ' hnf]; exact .sym σ' τ'
    · cases hs with
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | bot τ | loanMut _ τ | ignored τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ hv hhv hb => ?_⟩
    · cases hr; constructor
    · cases hhv
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    obtain ⟨ih0a, ih0b⟩ := ih₀ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    obtain ⟨ih1a, ih1b⟩ := ih₁ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs hc hv hhv hb => ?_⟩
    · cases hr with
      | refl => exact .pair (ih0a _ (.refl _)) (ih1a _ (.refl _))
      | pair r₀ r₁ => exact .pair (ih0a _ r₀) (ih1a _ r₁)
    · cases hs with
      | pair hs₀ hs₁ _ =>
        simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
        cases hb with
        | pair hb₀ hb₁ =>
          cases hv₀? with
          | none => simp [pairHLLCOpt] at hhv
          | some a =>
            cases hv₁? with
            | none => simp [pairHLLCOpt] at hhv
            | some b =>
              simp only [pairHLLCOpt, Option.some.injEq, HLLC.Val.pair.injEq] at hhv
              obtain ⟨rfl, rfl⟩ := hhv
              exact .pair (ih0b _ _ _ hs₀ hc.1 _ rfl hb₀) (ih1b _ _ _ hs₁ hc.2 _ rfl hb₁)
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | @left w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs hc hv hhv hb => ?_⟩
    · cases hr with
      | refl => exact .left τ (iha _ (.refl _))
      | left _ r => exact .left τ (iha _ r)
    · cases hs with
      | left _ hs₀ =>
        cases hb with
        | left _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq, HLLC.Val.inl.injEq] at hhv
            subst hhv
            exact .left τ (ihb _ _ _ hs₀ (by simpa [Val.allLoansShr] using hc) _ rfl hb₀)
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | @right w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs hc hv hhv hb => ?_⟩
    · cases hr with
      | refl => exact .right τ (iha _ (.refl _))
      | right _ r => exact .right τ (iha _ r)
    · cases hs with
      | right _ hs₀ =>
        cases hb with
        | right _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq, HLLC.Val.inr.injEq] at hhv
            subst hhv
            exact .right τ (ihb _ _ _ hs₀ (by simpa [Val.allLoansShr] using hc) _ rfl hb₀)
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | @borrowMut ℓ' w hv? _ ih =>
    obtain ⟨iha, _⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ _ _ _ => ?_⟩
    · cases hr with
      | refl => exact .borrowMut ℓ' (iha _ (.refl _))
      | borrowMut _ r => exact .borrowMut ℓ' (iha _ r)
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @loanShr ℓ' w hv? _ ih =>
    obtain ⟨iha, _⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp _ hc _ _ _ => ?_⟩
    · cases hr with
      | refl => exact .loanShr ℓ' (iha _ (.refl _))
      | loanShr _ r => exact .loanShr ℓ' (iha _ r)
    · simp [Val.allLoansShr] at hc
  | @borrowShr ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', RbRen ℓ₀ ℓ₁ (.borrowShr ℓ' τ') z' → EvalVal Ω_o ρ' z' hv? := by
      intro z' hr
      cases hr with
      | refl =>
        obtain ⟨w', hr', hf'⟩ := hfind ℓ' w hf
        exact .borrowShr τ' hf' (iha _ hr')
      | shr _ =>
        rw [hfind₀] at hf; cases hf
        have hdet := EvalVal.det hew hev_v
        subst hdet
        exact .borrowShr τ' hfind₁ (ihb _ _ _ hsrv hcore _ rfl hbound)
    refine ⟨part1, fun z_k z_f sp hs _ hv hhv _ => ?_⟩
    cases hs with
    | borrowShr _ _ => rw [← hhv]; exact part1 _ (.refl _)
    | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @borrowRes ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ _ _ _ => ?_⟩
    · cases hr with
      | refl =>
        obtain ⟨w', hr', hf'⟩ := hfind ℓ' w hf
        exact .borrowRes τ' hf' (iha _ hr')
      | res _ =>
        rw [hfind₀] at hf; cases hf
        have hdet := EvalVal.det hew hev_v
        subst hdet
        exact .borrowRes τ' hfind₁ (ihb _ _ _ hsrv hcore _ rfl hbound)
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain

theorem rb_plain_ownPlainValTy {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {z : Val} {u : LLBC.Val} {hv : HLLC.Val}, z.isPlainVal = Bool.true →
      ValMatchesLLBC L S ρ z u hv → OwnPlainValTy z.ty u hv
  | .lit (.bool b), _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .bool b
  | .lit (.int n), _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .int n
  | .lit .unit, _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .unit
  | .sym _ _, _, _, _, hm => hm.2.1
  | .pair _ _, _, _, hp, hm => by
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, h₀, h₁⟩
    exact .pair (rb_plain_ownPlainValTy hp.1 h₀) (rb_plain_ownPlainValTy hp.2 h₁)
  | .left _ _, _, _, hp, hm => by
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, h₀⟩
    exact .left (rb_plain_ownPlainValTy hp h₀) hsz
  | .right _ _, _, _, hp, hm => by
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, h₀⟩
    exact .right (rb_plain_ownPlainValTy hp h₀) hsz
  | .bot _, _, _, hp, _ | .loanMut _ _, _, _, hp, _ | .borrowMut _ _, _, _, hp, _
  | .loanShr _ _, _, _, hp, _ | .borrowShr _ _, _, _, hp, _ | .borrowRes _ _, _, _, hp, _
  | .ignored _, _, _, hp, _ => by simp [Val.isPlainVal] at hp

/-- `ValMatchesLLBC` of the coarsened shared value `v_f`. -/
theorem rb_valMatches_coarse {Ω : State} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {ρ ρ' : HLLCEnv} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = [])
    (hLS : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ ∧ S' ℓ = S ℓ) :
    ∀ {u : LLBC.Val} {hv : HLLC.Val}, ValMatchesLLBC L S ρ v u hv → RbBound ρ' v_f hv →
      ValMatchesLLBC L' S' ρ' v_f u hv := by
  induction h with
  | lit l => intro u hv hm _; exact hm
  | borrowShr ℓ τ =>
    intro u hv hm _
    obtain ⟨hL, hS⟩ := hLS ℓ (by simp [Val.containsBorrowShrRes])
    obtain ⟨u_s, hu, hs⟩ := hm
    exact ⟨u_s, by rw [hL]; exact hu, by rw [hS]; exact hs⟩
  | @sym w σ τ hplain _ hsize hty =>
    intro u hv hm hb
    cases hb with
    | sym hl =>
      refine ⟨hl, ?_, ?_⟩
      · rw [← hty]; exact rb_plain_ownPlainValTy hplain hm
      · rw [ValMatchesLLBC.sizeof_eq hm, hsize]
  | left τ _ ih =>
    intro u hv hm hb
    obtain ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, h₀⟩ := hm
    cases hb with
    | left _ hb₀ =>
      exact ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, ih (by simpa [Val.allLoansShr] using hc)
        (fun ℓ hcb => hLS ℓ (by simpa [Val.containsBorrowShrRes] using hcb)) h₀ hb₀⟩
  | right τ _ ih =>
    intro u hv hm hb
    obtain ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, h₀⟩ := hm
    cases hb with
    | right _ hb₀ =>
      exact ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, ih (by simpa [Val.allLoansShr] using hc)
        (fun ℓ hcb => hLS ℓ (by simpa [Val.containsBorrowShrRes] using hcb)) h₀ hb₀⟩
  | pair _ _ _ iha ihb =>
    intro u hv hm hb
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    obtain ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, h₀, h₁⟩ := hm
    cases hb with
    | pair hb₀ hb₁ =>
      exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl,
        iha hc.1 (fun ℓ hcb => hLS ℓ (by simp [Val.containsBorrowShrRes, hcb])) h₀ hb₀,
        ihb hc.2 (fun ℓ hcb => hLS ℓ (by simp [Val.containsBorrowShrRes, hcb])) h₁ hb₁⟩
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

/-- Well-typedness of the fresh symbols bound for the coarsened shared value `v_f`. -/
theorem rb_symWT_fresh {Ω : State} {ρ ρ' : HLLCEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = [])
    (hsym : ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
      ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)) :
    ∀ {hv : HLLC.Val}, EvalVal Ω ρ v (some hv) → RbBound ρ' v_f hv →
      ∀ σ τ, valContainsSymWithTy v_f σ τ = Bool.true →
        ∃ hv', ρ'.lookup? (symVar σ) = some hv' ∧ HLLC.ValHasType [] hv' (eraseTySharp τ) := by
  induction h with
  | lit _ | borrowShr _ _ => intro hv _ _ σ τ hcs; simp [valContainsSymWithTy] at hcs
  | @sym w σ₀ τ₀ hplain _ _ hty =>
    intro hv hev hb σ τ hcs
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    cases hb with
    | sym hl =>
      obtain ⟨hv₁, hev₁, hty₁⟩ := evalVal_of_isPlainVal (Ω := Ω) hplain hsym
      have hd : hv₁ = hv := Option.some.inj (EvalVal.det hev₁ hev)
      exact ⟨hv, hl, by rw [← hty, ← hd]; exact hty₁⟩
  | left τ _ ih =>
    intro hv hev hb σ τ' hcs
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_left_inv hev
    cases hb with
    | left _ hb₀ =>
      exact ih (by simpa [Val.allLoansShr] using hc)
        (fun σ τ hcs => hsym σ τ (by simpa [valContainsSymWithTy] using hcs)) hev' hb₀ σ τ'
        (by simpa [valContainsSymWithTy] using hcs)
  | right τ _ ih =>
    intro hv hev hb σ τ' hcs
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_right_inv hev
    cases hb with
    | right _ hb₀ =>
      exact ih (by simpa [Val.allLoansShr] using hc)
        (fun σ τ hcs => hsym σ τ (by simpa [valContainsSymWithTy] using hcs)) hev' hb₀ σ τ'
        (by simpa [valContainsSymWithTy] using hcs)
  | pair _ _ _ iha ihb =>
    intro hv hev hb σ τ hcs
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    obtain ⟨ha, hb', rfl, heva, hevb⟩ := rb_evalVal_pair_inv hev
    cases hb with
    | pair hb₀ hb₁ =>
      simp only [valContainsSymWithTy, Bool.or_eq_true] at hcs
      rcases hcs with hcs | hcs
      · exact iha hc.1 (fun σ τ h => hsym σ τ (by simp [valContainsSymWithTy, h])) heva hb₀ σ τ hcs
      · exact ihb hc.2 (fun σ τ h => hsym σ τ (by simp [valContainsSymWithTy, h])) hevb hb₁ σ τ hcs
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

theorem rb_ren_valContainsSymWithTy {ℓ₀ ℓ₁ : Loan} {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w')
    (σ : SymId) (τ : Ty) : valContainsSymWithTy w' σ τ = valContainsSymWithTy w σ τ := by
  induction h with
  | refl => rfl
  | shr _ | res _ => rfl
  | pair _ _ ih₀ ih₁ => simp [valContainsSymWithTy, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [valContainsSymWithTy] using ih

theorem rb_ren_absValNoNestedRef {ℓ₀ ℓ₁ : Loan} {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w') :
    absValNoNestedRef w' = absValNoNestedRef w ∧ absBorrowMutPayloadOK w' = absBorrowMutPayloadOK w := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | shr _ | res _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    exact ⟨by simp [absValNoNestedRef, ih₀.1, ih₁.1], by simp [absBorrowMutPayloadOK, ih₀.2, ih₁.2]⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    exact ⟨by simp [absValNoNestedRef, ih.1], by simp [absBorrowMutPayloadOK, ih.2]⟩
  | borrowMut _ _ ih => exact ⟨by simp [absValNoNestedRef, ih.2], rfl⟩

theorem rb_find_pushAbs_none {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hA : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = none) :
    (Ω.pushAbs A).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  unfold State.findSharedLoanVal?
  simp only [State.pushAbs, List.findSome?_append, List.findSome?_cons, List.findSome?_nil, hA]
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> rfl

theorem rb_find_pushAbs_some {Ω : State} {A : RegionAbs} {ℓ : Loan} {w : Val}
    (hΩ : Ω.findSharedLoanVal? ℓ = none)
    (hA : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = some w) :
    (Ω.pushAbs A).findSharedLoanVal? ℓ = some w := by
  unfold State.findSharedLoanVal? at hΩ ⊢
  simp only [State.pushAbs, List.findSome?_append, List.findSome?_cons, hA]
  revert hΩ
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> simp

theorem rb_bag_congr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f g : FracMap} {ls : List Loan} (h : ∀ ℓ, f ℓ = g ℓ) :
    shrTokBag (GF := GF) L S f ls ⊢ shrTokBag L S g ls := by
  have hfg : f = g := funext h
  subst hfg; exact .rfl

/-- Moving half of the `ℓ₀`-token of a bag onto the (empty) entry `ℓ₁` interpreted like `ℓ₀`. -/
theorem rb_bag_move_half {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {f g : FracMap} {ls : List Loan}
    (hls : ls.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls) {p : ShrFrac}
    (hf₀ : f ℓ₀ = some p) (hf₁ : f ℓ₁ = none)
    (hg : ∀ ℓ, g ℓ = if ℓ = ℓ₀ then some p.half else if ℓ = ℓ₁ then some p.half else f ℓ) :
    shrTokBag (GF := GF) L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗ shrTokBag L S g ls' := by
  have hF : (fun ℓ => if ℓ == ℓ₀ then (if Bool.true = Bool.true then (f ℓ₀).map ShrFrac.half else none)
      else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if Bool.true = Bool.true then (f ℓ₀).map ShrFrac.half else f ℓ₀)
      else f ℓ) = g := by
    funext ℓ; rw [hg ℓ]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hf₀]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1; simp [h0, hf₀, hf₁, optQpAdd]
      · simp [h0, h1]
  have h := rb_bag_move (GF := GF) (L := L) (S := S) (f := f) (ls := ls) hne hLℓ hSℓ Bool.true hls hcov
    (by rw [hf₀]; rfl)
  rw [hF] at h
  exact h

/-- Pool preparation for the core shared reborrow: clear the junk at the fresh `ℓ₁`, switch to
    `(L', S')`, carve half of the pool fractions of the borrows `c` of the reborrowed value into a
    separate bag `fA`, and move half of the `ℓ₀`-pool fraction onto `ℓ₁`. -/
theorem rb_pool_prep {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {f_pool fA pool₃ : FracMap} {ls_pool : List Loan}
    {ℓ₀ ℓ₁ : Loan} {p₀ : ShrFrac} {c : Loan → Bool}
    (hne : ℓ₁ ≠ ℓ₀) (hls : ls_pool.Nodup) (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hp₀ : f_pool ℓ₀ = some p₀) (hc₀ : c ℓ₀ = Bool.false) (hc₁ : c ℓ₁ = Bool.false)
    (hL' : ∀ ℓ, ℓ ≠ ℓ₁ → L' ℓ = L ℓ) (hL₁ : L' ℓ₁ = L' ℓ₀)
    (hS' : ∀ ℓ, ℓ ≠ ℓ₁ → S' ℓ = S ℓ) (hS₁ : S' ℓ₁ = S' ℓ₀)
    (hfA : ∀ ℓ, fA ℓ = if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none)
    (hpool₃ : ∀ ℓ, pool₃ ℓ = if ℓ = ℓ₀ then some p₀.half else if ℓ = ℓ₁ then some p₀.half
      else if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) :
    shrTokBag (GF := GF) L S f_pool ls_pool ⊢
      (∃ ls₃, ⌜ls₃.Nodup ∧ ∀ ℓ, (pool₃ ℓ).isSome = Bool.true → ℓ ∈ ls₃⌝ ∗ shrTokBag L' S' pool₃ ls₃) ∗
        shrTokBag L' S' fA ls_pool := by
  let pool₁ : FracMap := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then none else f_pool ℓ'
  let pool₂ : FracMap := fun ℓ => if c ℓ = Bool.true then (pool₁ ℓ).map ShrFrac.half else pool₁ ℓ
  have hp1_ne : ∀ ℓ, ℓ ≠ ℓ₁ → pool₁ ℓ = f_pool ℓ := fun ℓ h => by simp [pool₁, h]
  have hadd : ∀ ℓ, pool₁ ℓ = FracMap.add pool₂ fA ℓ := fun ℓ => by
    rw [FracMap.add_apply, hfA]
    by_cases hcℓ : c ℓ = Bool.true
    · have hℓ : ℓ ≠ ℓ₁ := by rintro rfl; rw [hc₁] at hcℓ; cases hcℓ
      simp only [pool₂, hcℓ, ↓reduceIte, hp1_ne ℓ hℓ]
      exact (optQpAdd_half_self _).symm
    · simp only [pool₂, hcℓ, Bool.false_eq_true, ↓reduceIte]; cases pool₁ ℓ <;> rfl
  have hcov₂ : ∀ ℓ, (pool₂ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    refine hcov ℓ ?_
    by_cases he : ℓ = ℓ₁
    · subst he; simp [pool₂, pool₁, hc₁] at h
    · simp only [pool₂] at h; rw [hp1_ne ℓ he] at h
      split at h
      · simpa using h
      · exact h
  have h₂₀ : pool₂ ℓ₀ = some p₀ := by simp [pool₂, hc₀, hp1_ne ℓ₀ (Ne.symm hne), hp₀]
  have h₂₁ : pool₂ ℓ₁ = none := by simp [pool₂, pool₁, hc₁]
  have hg : ∀ ℓ, pool₃ ℓ = if ℓ = ℓ₀ then some p₀.half else if ℓ = ℓ₁ then some p₀.half else pool₂ ℓ :=
    fun ℓ => by
      rw [hpool₃ ℓ]
      by_cases h0 : ℓ = ℓ₀
      · simp [h0]
      · by_cases h1 : ℓ = ℓ₁
        · simp [h1]
        · simp only [h0, h1, ↓reduceIte, pool₂, hp1_ne ℓ h1]
  iintro Hpool
  ihave H1 := (shrTokBag_clear_single_congr_loanMap ℓ₁ hls hcov hL') $$ Hpool
  ihave H2 : shrTokBag (GF := GF) L' S' pool₁ ls_pool $$ [H1]
  · iapply (shrTokBag_congr_shrCtx fun ℓ _ his => by
      have hne' : ℓ ≠ ℓ₁ := by rintro rfl; simp at his
      exact (hS' ℓ hne').symm) $$ H1
  ihave H3 := (rb_bag_congr (GF := GF) (L := L') (S := S') (ls := ls_pool) hadd) $$ H2
  icases (shrTokBag_add L' S' pool₂ fA ls_pool).mp $$ H3 with ⟨H₂, HA⟩
  iframe HA
  iapply (rb_bag_move_half (GF := GF) hne hL₁ hS₁ hls hcov₂ h₂₀ h₂₁ hg) $$ H₂

/-- The fresh abstraction `{borrow^s ℓ₀, loan^s ℓ₁ _}` of a core shared reborrow: its backward
    function is the unit closure, it requires the `ℓ₁`-token (interpreted like `ℓ₀`), and returns
    it as an `ℓ₀`-token together with the captured bag `fA` for the borrows inside the value. -/
theorem rb_newAbs_entry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fA : FracMap} {lsA : List Loan} {ℓ₀ ℓ₁ : Loan} {r : ShrFrac} {A : RegionAbs}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hback : ρ.lookup? (backVar A.absId) = some (.lam (tmpVar 0) (.val (.lit .unit))))
    (hlsA : lsA.Nodup) (hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ lsA)
    (hloan : A.containsLoanShr ℓ₁ = Bool.true)
    (hcbr : ∀ ℓ, (FracMap.add (FracMap.single ℓ₀ r) fA ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hmut : regionAbsLoanMutTys A = []) (hbor : regionAbsBorrowMutTys A = [])
    (hnn : ∀ z ∈ A.vals, valNoNestedLoanShr z = Bool.true) :
    shrTokBag (GF := GF) L S fA lsA ⊢
      OwnAbsEntry E prog_hllc L S ρ (FracMap.single ℓ₁ r) (FracMap.add (FracMap.single ℓ₀ r) fA) A := by
  have hnl : A.numLoansMut = 0 := by rw [← regionAbsLoanMutTys_length A, hmut]; rfl
  have hnb : A.numBorrowsMut = 0 := by rw [← regionAbsBorrowMutTys_length A, hbor]; rfl
  iintro HA
  dsimp only [OwnAbsEntry, InterpAbs]
  isplitl []; · iapply (TriplesAddrAgree.of_noNested hnn)
  iexists (.lam (tmpVar 0) (.val (.lit .unit))), []
  isplitl []
  · ipureintro; refine ⟨hback, fun ℓ h => ?_⟩
    have : ℓ = ℓ₁ := by
      by_cases he : ℓ = ℓ₁
      · exact he
      · simp [FracMap.single, he] at h
    subst this; exact hloan
  isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; exact hcbr
  iintro %loanHVs %hlen
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnl])
  subst hnil
  iexists []
  isplitl []
  · ipureintro; exact ⟨by rw [hnb]; rfl, fun Ψ => wp_app_toAbsUnitClosure _ _ Ψ⟩
  iintro %ls_in ⟨%hls_in, %hcov_in⟩ _ Hbag _
  have hmem : ℓ₁ ∈ ls_in := hcov_in ℓ₁ (by simp [FracMap.single])
  ihave Htok := (shrTokBag_single (GF := GF) hmem hls_in).mp $$ Hbag
  ihave Htok' : optShrTok (GF := GF) L S ℓ₀ (some r) $$ [Htok]
  · dsimp only [optShrTok]; rw [← hLℓ, ← hSℓ]; iexact Htok
  icases (rb_bag_deposit ℓ₀ r hlsA hcovA) $$ [Htok' HA] with ⟨%ls', ⟨%h1, %h2⟩, Hout⟩
  · iframe Htok' HA
  imodintro; iexists ls'
  isplitl []; · ipureintro; exact ⟨h1, h2⟩
  isplitl []
  · rw [hbor]; dsimp only [absMutBorrowOutputs]; ipureintro; trivial
  · iexact Hout

/-- Fraction accounting of the core shared reborrow (pool half-moves, carved bag `fA`, the new
    abstraction's outgoing `ℓ₀`-fraction `r`, and renamed borrows `T ↦ T'`). -/
theorem rb_core_total {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) {f_pool pool₃ fA T T' : FracMap}
    {p₀ r : ShrFrac} {c : Loan → Bool}
    (hp₀ : f_pool ℓ₀ = some p₀) (hc₀ : c ℓ₀ = Bool.false) (hc₁ : c ℓ₁ = Bool.false)
    (hfA : ∀ ℓ, fA ℓ = if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none)
    (hpool₃ : ∀ ℓ, pool₃ ℓ = if ℓ = ℓ₀ then some p₀.half else if ℓ = ℓ₁ then some p₀.half
      else if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ)
    (hacct : rbAcct ℓ₀ ℓ₁ T T') (hT₁ : T ℓ₁ = none)
    (hr : optQpAdd (some p₀.half) (T' ℓ₁) = some r) :
    (∀ ℓ, ℓ ≠ ℓ₁ → optQpAdd (pool₃ ℓ) (optQpAdd (T' ℓ) (optQpAdd (FracMap.single ℓ₀ r ℓ) (fA ℓ))) =
      optQpAdd (f_pool ℓ) (T ℓ)) ∧
    optQpAdd (pool₃ ℓ₁) (optQpAdd (T' ℓ₁) (optQpAdd (FracMap.single ℓ₀ r ℓ₁) (fA ℓ₁))) = some r := by
  refine ⟨fun ℓ h1 => ?_, ?_⟩
  · by_cases h0 : ℓ = ℓ₀
    · subst h0
      rw [hpool₃, hfA, hc₀, hp₀]
      simp only [↓reduceIte, Bool.false_eq_true, FracMap.single_apply, beq_self_eq_true, optQpAdd_none_right]
      apply srQv_inj; intro p
      have hh := congrArg (fun x => srQv x p) (optQpAdd_half_self (some p₀))
      have h2 := congrArg (fun x => srQv x p) hacct.2
      have h3 := congrArg (fun x => srQv x p) hr
      rw [hT₁] at h2
      simp only [Option.map_some, srQv_add] at hh h2 h3 ⊢
      simp only [srQv_none] at h2 ⊢
      grind
    · rw [hpool₃, hfA, hacct.1 ℓ h0 h1]
      simp only [h0, h1, ↓reduceIte, FracMap.single_apply, beq_iff_eq, optQpAdd_none_left]
      by_cases hcℓ : c ℓ = Bool.true
      · simp only [hcℓ, ↓reduceIte]
        apply srQv_inj; intro p
        have hh' := congrArg (fun x => srQv x p) (optQpAdd_half_self (f_pool ℓ))
        simp only [srQv_add] at hh' ⊢
        grind
      · simp only [hcℓ, Bool.false_eq_true, ↓reduceIte, optQpAdd_none_right]
  · rw [hpool₃, hfA, hc₁]
    simp only [hne, ↓reduceIte, Bool.false_eq_true, FracMap.single_apply, beq_iff_eq,
      optQpAdd_none_right]
    exact hr

theorem rb_update_foldEnv {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω') (F : Ident → FracMap) :
    foldEnvFrac Ω'.env F = foldEnvFrac Ω.env F := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id, v_root, v_root', _, hget, _, _, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    have hset := foldEnvFrac_set_of_some F (F id) (w := v_root') hget
    have hF : (fun id' => if id' == id then F id else F id') = F := funext fun id' => by
      by_cases he : id' = id
      · subst he; simp
      · simp [beq_false_of_ne he]
    simp only [hF] at hset
    dsimp only [State.set]
    rw [hset, foldEnvFrac_delete F hget]
  | true =>
    obtain ⟨absId, idx, B, v_r, v_r', _, _, _, _, _, _, hΩ'⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'; rfl

theorem rb_rewrite_foldEnv {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb)
    (F : Ident → FracMap) : foldEnvFrac Ωb.env F = foldEnvFrac Ωa.env F := by
  induction hrew with
  | refl => rfl
  | stepShr _ hlook hupd _ ih => rw [rb_update_foldEnv hlook hupd F, ih]
  | stepRes _ hlook hupd _ ih => rw [rb_update_foldEnv hlook hupd F, ih]

theorem rb_pushAbs_contains {Ω : State} {A : RegionAbs} {P : Val → Bool} :
    ((∃ id v, (Ω.pushAbs A) id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ (Ω.pushAbs A).abs, B.vals.any P = Bool.true)) ↔
    (((∃ id v, Ω id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω.abs, B.vals.any P = Bool.true)) ∨
      A.vals.any P = Bool.true) := by
  constructor
  · rintro (⟨id, v, hg, hp⟩ | ⟨B, hB, hp⟩)
    · exact .inl (.inl ⟨id, v, hg, hp⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inl (.inr ⟨B, hB, hp⟩)
      · exact .inr hp
  · rintro ((⟨id, v, hg, hp⟩ | ⟨B, hB, hp⟩) | hp)
    · exact .inl ⟨id, v, hg, hp⟩
    · exact .inr ⟨B, by simp [State.pushAbs, hB], hp⟩
    · exact .inr ⟨A, by simp [State.pushAbs], hp⟩

/-- Containment facts of the core shared-reborrow target state `Ω₂.pushAbs A`. -/
theorem rb_core_contains {Ω_l Ω₂ : State} {ℓ₀ ℓ₁ : Loan} {v v_fresh : Val} {absId : AbsId}
    {regions : List RegionVar} (hst : RbStRen ℓ₀ ℓ₁ Ω_l Ω₂)
    (hvf_ls : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.false)
    (hvf_lm : ∀ ℓ, v_fresh.containsLoanMut ℓ = Bool.false) :
    let Ω_o := Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }
    (∀ ℓ, Ω_o.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ ∨ ℓ = ℓ₁) ∧
    (∀ ℓ, Ω_o.containsLoanMut ℓ → Ω_l.containsLoanMut ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → Ω_l.containsBorrowShrRes ℓ → Ω_o.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → Ω_l.containsLoan ℓ → Ω_o.containsLoan ℓ) ∧
    (∀ ℓ, (∃ id w, Ω_o id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) := by
  intro Ω_o
  have hA_ls : ∀ ℓ, [Val.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh].any (fun w => w.containsLoanShr ℓ) =
      (ℓ == ℓ₁) := fun ℓ => by simp [Val.containsLoanShr, hvf_ls ℓ]
  refine ⟨fun ℓ => ?_, fun ℓ h => ?_, fun ℓ h0 h1 h => ?_, fun ℓ h0 h1 h => ?_, fun ℓ ⟨id, w, hg, hc⟩ => ?_⟩
  · have e1 := rb_pushAbs_contains (Ω := Ω₂)
      (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] })
      (P := fun w => w.containsLoanShr ℓ)
    have e2 := hst.contains_iff (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (RbRen.props hr).1 ℓ)
    have e3 : ([Val.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh].any (fun w => w.containsLoanShr ℓ) = Bool.true) ↔
        ℓ = ℓ₁ := by rw [hA_ls ℓ]; simp
    exact e1.trans (or_congr e2 e3)
  · have e1 := rb_pushAbs_contains (Ω := Ω₂)
      (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] })
      (P := fun w => w.containsLoanMut ℓ)
    have e2 := hst.contains_iff (P := fun w => w.containsLoanMut ℓ) (fun x y hr => (RbRen.props hr).2.1 ℓ)
    rcases e1.mp h with h' | h'
    · exact e2.mp h'
    · simp [Val.containsLoanMut, hvf_lm ℓ] at h'
  · have e1 := rb_pushAbs_contains (Ω := Ω₂)
      (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] })
      (P := fun w => w.containsBorrowShrRes ℓ)
    have e2 := hst.contains_iff (P := fun w => w.containsBorrowShrRes ℓ)
      (fun x y hr => (RbRen.props hr).2.2.2.2.1 ℓ h0 h1)
    exact e1.mpr (.inl (e2.mpr h))
  · have e1 := rb_pushAbs_contains (Ω := Ω₂)
      (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] })
      (P := fun w => w.containsLoan ℓ)
    have e2 := hst.contains_iff (P := fun w => w.containsLoan ℓ)
      (fun x y hr => (RbRen.props hr).2.2.2.2.2.1 ℓ h0 h1)
    exact e1.mpr (.inl (e2.mpr h))
  · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
    exact ⟨id, w₀, hg₀, by rw [← (RbRen.props hr).1 ℓ]; exact hc⟩

/-- Shared-loan lookups in the core shared-reborrow target state. -/
theorem rb_core_find {Ω_l Ω₂ : State} {ℓ₀ ℓ₁ : Loan} {v v_fresh : Val} {absId : AbsId}
    {regions : List RegionVar} (hst : RbStRen ℓ₀ ℓ₁ Ω_l Ω₂) (hu : Ω_l.UniqueLoanShr)
    (hfresh₁ : ¬ Ω_l.containsLoanShr ℓ₁) (hvf_ls : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.false) :
    let Ω_o := Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }
    Ω_o.findSharedLoanVal? ℓ₁ = some v_fresh ∧
    ∀ ℓ, ℓ ≠ ℓ₁ → rbOptRel ℓ₀ ℓ₁ (Ω_l.findSharedLoanVal? ℓ) (Ω_o.findSharedLoanVal? ℓ) := by
  intro Ω_o
  have hnone : ∀ {w : Val} {ℓ : Loan}, w.containsLoanShr ℓ = Bool.false → w.findSharedLoan? ℓ = none :=
    fun {w ℓ} h => by
      cases hf : w.findSharedLoan? ℓ with
      | none => rfl
      | some _ => rw [val_containsLoanShr_of_findSharedLoan? hf] at h; cases h
  refine ⟨?_, fun ℓ hne => ?_⟩
  · have h2 : Ω₂.findSharedLoanVal? ℓ₁ = none := by
      have hrel := hst.findSharedLoanVal? (hu ℓ₁)
      cases hf : Ω_l.findSharedLoanVal? ℓ₁ with
      | some w =>
        exfalso; apply hfresh₁
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ₁)).mp hf with ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
        · exact .inl ⟨id', z', hg', val_containsLoanShr_of_findSharedLoan? hz'⟩
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hz_mem, val_containsLoanShr_of_findSharedLoan? hz'⟩⟩
      | none =>
        rw [hf] at hrel
        cases hf2 : Ω₂.findSharedLoanVal? ℓ₁ with
        | none => rfl
        | some _ => rw [hf2] at hrel; exact hrel.elim
    refine rb_find_pushAbs_some h2 ?_
    simp only [List.findSome?_cons, Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte]
  · have hA : [Val.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh].findSome? (fun w => w.findSharedLoan? ℓ) = none := by
      simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne), hnone (hvf_ls ℓ)]
    have hrel := hst.findSharedLoanVal? (hu ℓ)
    change rbOptRel ℓ₀ ℓ₁ _ ((Ω₂.pushAbs _).findSharedLoanVal? ℓ)
    rw [rb_find_pushAbs_none hA]; exact hrel

theorem rb_core_fold {Ω₂ : State} {A : RegionAbs} {FE' : Ident → FracMap}
    {FO' FO'' : AbsId → FracMap} {pool₃ fNew : FracMap}
    (hFO : ∀ B ∈ Ω₂.abs, FO'' B.absId = FO' B.absId) (hA : FO'' A.absId = fNew) (ℓ : Loan) :
    FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs A).env FE') (foldAbsFrac (Ω₂.pushAbs A).abs FO'')) ℓ =
      optQpAdd (pool₃ ℓ) (optQpAdd (FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ) (fNew ℓ)) := by
  simp only [State.pushAbs, foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty, hA,
    foldAbsFrac_congr hFO, FracMap.add_apply, optQpAdd_assoc]

/-- `ReorgWF` of the core shared-reborrow target state. -/
theorem rb_core_wf {Ω_l Ω₂ : State} {ρ ρ' : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_fresh : Val} {absId : AbsId} {regions : List RegionVar} {k_r k_l : HLLC.Expr} {hv_s : HLLC.Val}
    (hwf : ReorgWF Ω_l ρ)
    (hrel : StateRelHLLC Ω_l (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }) k_r k_l)
    (hst : RbStRen ℓ₀ ℓ₁ Ω_l Ω₂)
    (hpart : SharedReborrowVal Ω_l v v v_fresh []) (hcore : v.allLoansShr = [])
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalVal Ω_l ρ v (some hv_s)) (hbound : RbBound ρ' v_fresh hv_s)
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }) ρ' := by
  refine reorgWF_of_stateRel hwf hrel (fun σ τ hc => ?_) ⟨fun _ _ _ => rfl, fun B hB w hw => ?_⟩
  · rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, w, hw, hws⟩
    · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
      have hw₀ : valContainsSymWithTy w₀ σ τ = Bool.true := by rw [← rb_ren_valContainsSymWithTy hr]; exact hw
      have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (.inl ⟨id, w₀, hg₀, containsSym_of_valContainsSymWithTy hw₀⟩)
      rw [hρ σ hnf]; exact hwf.symWT σ τ (.inl ⟨id, w₀, hg₀, hw₀⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | hB
      · obtain ⟨B₀, hB₀, _, hvals⟩ := rb_forall₂_mem_left hst.abs B hB
        obtain ⟨w₀, hw₀, hr⟩ := rb_forall₂_val_mem_left hvals w hw
        have hws₀ : valContainsSymWithTy w₀ σ τ = Bool.true := by
          rw [← rb_ren_valContainsSymWithTy hr]; exact hws
        have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
          hf (.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨w₀, hw₀, containsSym_of_valContainsSymWithTy hws₀⟩⟩)
        rw [hρ σ hnf]; exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w₀, hw₀, hws₀⟩)
      · subst B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp [valContainsSymWithTy] at hws
        · exact rb_symWT_fresh hpart hcore (fun σ' τ' h => hwf.symWT σ' τ'
            (stateContainsSymWithTy_of_lookup hloan (by simpa [valContainsSymWithTy] using h)))
            hev_v hbound σ τ (by simpa [valContainsSymWithTy] using hws)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | hB
    · obtain ⟨B₀, hB₀, _, hvals⟩ := rb_forall₂_mem_left hst.abs B hB
      obtain ⟨w₀, hw₀, hr⟩ := rb_forall₂_val_mem_left hvals w hw
      rw [(rb_ren_absValNoNestedRef hr).1]; exact hwf.noNestedRef.2 B₀ hB₀ w₀ hw₀
    · subst B
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (rb_srv_core_props hpart hcore).2.2.2.2.2.2.1

theorem rb_containsLoan_of_cbr {v : Val} {ℓ : Loan} (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, ih₀ h]
    · simp [Val.containsLoan, ih₁ h]

theorem rb_holeToExprHLLC_hasVar_symVar {h : Hole} {e : HLLC.Expr} (he : holeToExprHLLC h = some e)
    (σ : SymId) : e.hasVar (symVar σ) = Bool.false := by
  induction h generalizing e with
  | id x =>
    simp only [holeToExprHLLC, Option.some.injEq] at he; subst he
    exact beq_false_of_ne (identToHLLC_ne_symVar x σ)
  | abs _ _ => cases he
  | step h' δ ih =>
    cases δ <;> simp only [holeToExprHLLC, Option.map_eq_some_iff] at he
    · obtain ⟨e', he', rfl⟩ := he; simpa [HLLC.Expr.hasVar] using ih he'
    · obtain ⟨e', he', rfl⟩ := he; simpa [HLLC.Expr.hasVar] using ih he'
    · obtain ⟨e', he', rfl⟩ := he
      simp [HLLC.Expr.hasVar, ih he', bne, beq_false_of_ne (symVar_ne_tmpVar σ 0).symm]
    · obtain ⟨e', he', rfl⟩ := he
      simp [HLLC.Expr.hasVar, ih he', bne, beq_false_of_ne (symVar_ne_tmpVar σ 0).symm]
    · exact ih he
    · exact ih he

theorem rb_translateValHLLC_hasVar_freshSym {Ω : State} {u : Val} {e : HLLC.Expr} {σ : SymId}
    (htr : TranslateValHLLC Ω u e) (hfresh : Ω.FreshSym σ)
    (hsym : ∀ σ', u.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    e.hasVar (symVar σ) = Bool.false := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ' _ =>
    have hne : σ' ≠ σ := fun h => by subst h; exact hsym σ' (by simp [Val.containsSym]) hfresh
    exact beq_false_of_ne (mt symVar_inj.mp hne)
  | pair _ _ ih₀ ih₁ =>
    simp [HLLC.Expr.hasVar, ih₀ (fun s h => hsym s (by simp [Val.containsSym, h])),
      ih₁ (fun s h => hsym s (by simp [Val.containsSym, h]))]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [HLLC.Expr.hasVar] using ih (fun s h => hsym s (by simpa [Val.containsSym] using h))
  | borrowShr _ hf _ ih | borrowRes _ hf _ ih =>
    exact ih (fun s h hfs => hfs (EnvState.containsSym_of_findSharedLoanVal? hf h))

theorem rb_containsSym_of_stripLoans {w : Val} {σ : SymId} {τ : Ty}
    (h : w.stripLoans = .sym σ τ ∨ ∃ ℓ, w.stripLoans = .borrowMut ℓ (.sym σ τ)) :
    w.containsSym σ = Bool.true := by
  induction w with
  | sym σ' _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp only [Val.stripLoans, Val.sym.injEq] at hs; simp [Val.containsSym, hs.1]
    · simp [Val.stripLoans] at hs
  | borrowMut _ u _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp [Val.stripLoans] at hs
    · simp only [Val.stripLoans, Val.borrowMut.injEq] at hs; simp [Val.containsSym, hs.2]
  | loanShr _ u ih => simpa [Val.containsSym] using ih (by simpa [Val.stripLoans] using h)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
    rcases h with hs | ⟨_, hs⟩ <;> simp [Val.stripLoans] at hs

theorem rb_holeOrVal_hasVar_freshSym {Ω : State} {h : Hole} {w v : Val} {e : HLLC.Expr} {σ : SymId}
    (hlook : Ω.lookup h = some w) (htr : HoleOrValToExprHLLC Ω h v e) (hfresh : Ω.FreshSym σ)
    (hsym : ∀ σ', v.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    e.hasVar (symVar σ) = Bool.false := by
  cases htr with
  | noneHole _ htr_v => exact rb_translateValHLLC_hasVar_freshSym htr_v hfresh hsym
  | someHole hsome =>
    dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some] at hsome
    generalize hst : w.stripLoans = u at hsome
    cases u with
    | sym σ' τ' =>
      injection hsome with he; subst he
      have hne : σ' ≠ σ := fun hc => by
        subst hc; exact hfresh (EnvState.containsSym_of_lookup hlook (rb_containsSym_of_stripLoans (.inl hst)))
      exact beq_false_of_ne (mt symVar_inj.mp hne)
    | borrowMut ℓ' z =>
      cases z with
      | sym σ' τ' =>
        injection hsome with he; subst he
        have hne : σ' ≠ σ := fun hc => by
          subst hc
          exact hfresh (EnvState.containsSym_of_lookup hlook (rb_containsSym_of_stripLoans (.inr ⟨ℓ', hst⟩)))
        exact beq_false_of_ne (mt symVar_inj.mp hne)
      | _ => exact rb_holeToExprHLLC_hasVar_symVar hsome σ
    | bot _ | loanMut _ _ => cases hsome
    | _ => exact rb_holeToExprHLLC_hasVar_symVar hsome σ

theorem rb_srv_valLiveAgree_fresh {Ω : State} {ρ : HLLCEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {hv : HLLC.Val}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hev : EvalVal Ω ρ v (some hv)) :
    ValLiveAgree v_f hv hv := by
  induction hpart generalizing hv with
  | lit l => cases hev; exact .lit l _
  | borrowShr ℓ τ => exact .borrowShr ℓ τ hv
  | sym _ _ _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? g₀ g₁ =>
    cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .pair (ih₀ g₀) (ih₁ g₁)
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .left τ (ih g₀)
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .right τ (ih g₀)
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ g₀ => exact ih g₀
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ g₀ => exact .loanShr _ (ih g₀)

/-- Core case (`v.allLoansShr = []`) of `Le-Reborrow-SharedBorrow` under Option A: the shared loan
    `ℓ₀` keeps its value, a fresh abstraction `{borrow^s ℓ₀, loan^s ℓ₁ v_fresh}` is created whose
    loan `ℓ₁` is interpreted like `ℓ₀` (same LLBC loan and shared context), and some borrows of `ℓ₀`
    are renamed to `ℓ₁`. -/
theorem stateRel_reborrowSharedBorrow_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ Ω₂ Ω_r : State} {ρ : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {k_r e_v : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (he : HoleOrValToExprHLLC Ω_l h_loan v e_v) (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r) (hcore : v.allLoansShr = []) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  have hrel := StateRelHLLC.reborrowSharedBorrow (k_r := .val (.lit .unit)) (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits
    hnodupSplits hrewSplits
  obtain ⟨hk, hs⟩ := rb_srv_core hpart hcore
  subst v_keep; subst splits
  have hΩ₁ : Ω₁ = Ω_l :=
    Option.some.inj (hupd.symm.trans (State.update_self_of_lookup_uniqueAbsIn huniq hloan))
  subst Ω₁
  have hΩr : Ω₂ = Ω_r := by cases hrewSplits; rfl
  subst Ω_r
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ₀) hloan
    (hwf.wf.allUniqueAbs.uniqueAbsIn h_loan)
  have hcs₀ : Ω_l.containsLoanShr ℓ₀ := by
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ₀)).mp hfind_v with
      ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
    · exact .inl ⟨id', z', hg', val_containsLoanShr_of_findSharedLoan? hz'⟩
    · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hz_mem, val_containsLoanShr_of_findSharedLoan? hz'⟩⟩
  have hfr : ∀ ℓ, Ω_l.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfreshLoan (he ▸ h)
  have hne : ℓ₁ ≠ ℓ₀ := fun he => hfr ℓ₀ (State.containsLoan_of_containsLoanShr hcs₀) he.symm
  have hno₁ : v.containsBorrowShrRes ℓ₁ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (containsLoan_of_findSharedLoanVal? hfind_v
        (.inr (rb_containsLoan_of_cbr hc))))
  have hns_v : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
    hf (EnvState.containsSym_of_findSharedLoanVal? hfind_v hc)
  have hrew' := rb_rewriteBorrowShr_toRes hrew
  obtain ⟨hpf1, -, hpf3, hpf4, -, -, -, hpf8, hpf9⟩ := rb_srv_core_props hpart hcore
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
    %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  obtain ⟨p₀, hp₀⟩ := optFracIsPos_iff.mp (hpool_res ℓ₀ hcs₀)
  have htot₀ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ₀).isSome = Bool.true := by
    rw [FracMap.add_apply, hp₀]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₀ <;> rfl
  obtain ⟨⟨u_pl, hv_s⟩, hS₀⟩ := Option.isSome_iff_exists.mp (hS ℓ₀ htot₀)
  have hqt₀ : qTargets ℓ₀ = none := by
    cases hq : qTargets ℓ₀ with
    | none => rfl
    | some q => exact absurd hcs₀ (hqt ℓ₀ q hq).2.1
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ₀ u_pl hv_s hqt₀ hS₀
  have hev_v : EvalVal Ω_l ρ v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  obtain ⟨u₁, hv₁, hS₁, hns_u, hm_v⟩ := hval ℓ₀ v hfind_v
  have hS₁' := hS₁.symm.trans hS₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hS₁'
  obtain ⟨e1, e2⟩ := hS₁'
  subst u₁; subst hv₁
  have hnoself : v.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₀
    · rfl
    · exact (rb_evalVal_noSelf hfind_v hc hev_v hc).elim
  icases (freshSharedBorrow_wp_prep (E := E) (prog := prog_hllc) hloan he hev_v hS₀) $$ Henv with
    ⟨Henv, %Hwp_ev⟩
  let clo : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
  let ρ' : HLLCEnv := (bindValSymsEnv v_fresh hv_s ρ).set (backVar absId) clo
  have hfresh_vf := rb_srv_fresh_syms hpart
  have hρ_sym : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ hnf => by
    simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
    refine lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ' hσ' heq => hnf ?_
    rw [symVar_inj.mp heq]; exact hfresh_vf σ' (rb_mem_allSyms_iff.mp hσ')
  have hbound : RbBound ρ' v_fresh hv_s :=
    (rb_bound_bind hpart hcore hev_v ρ).mono fun σ _ => by
      simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
  have hnoTmp' : ρ'.NoTmpVars :=
    HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsEnv _ _ hnoTmp) (backVar_ne_tmpVar absId) clo
  have hwp_eq : HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
      (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ =
      HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
    rw [wp_substMany_bindValSyms Hwp_ev (rb_srv_valLiveAgree_fresh hpart hev_v)
      (fun σ hσ => rb_holeOrVal_hasVar_freshSym hloan he (hfresh_vf σ (rb_mem_allSyms_iff.mp hσ)) hns_v) Φ]
    exact wp_substMany_letIn_val _ _ _ _ Φ
  ihave Hwp' : HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ $$ [Hwp]
  · rw [← hwp_eq]; iexact Hwp
  have hnb_env : ∀ id w, Iris.Std.PartialMap.get? (M := StateF) Ω_l.env id = some w →
      w.containsBorrowShrRes ℓ₁ = Bool.false := fun id w hg => by
    cases hc : w.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (.inl ⟨id, w, hg, rb_containsLoan_of_cbr hc⟩))
  have hnb_abs : ∀ B ∈ Ω_l.abs, B.containsBorrowShrRes ℓ₁ = Bool.false := fun B hB => by
    cases hc : B.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (.inr ⟨B, hB, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩))
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ₁) hnb_env) $$ Henv with ⟨Henv, %hTe⟩
  icases (bigSepL_OwnAbsEntry_frac_none (ℓ := ℓ₁) hnb_abs) $$ Habs with ⟨Habs, %hTa⟩
  have hT₁ : FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₁ = none := by
    rw [FracMap.add_apply, hTe, hTa]; rfl
  let L' : Loan → LLBC.Loan := fun ℓ => if ℓ = ℓ₁ then L ℓ₀ else L ℓ
  let S' : ShrCtx := S.put ℓ₁ (S ℓ₀)
  have hL'_ne : ∀ ℓ, ℓ ≠ ℓ₁ → L' ℓ = L ℓ := fun ℓ h => by simp [L', h]
  have hL'₁ : L' ℓ₁ = L' ℓ₀ := by simp [L']
  have hS'_ne : ∀ ℓ, ℓ ≠ ℓ₁ → S' ℓ = S ℓ := fun ℓ h => ShrCtx.put_ne S (S ℓ₀) h
  have hS'₁ : S' ℓ₁ = S' ℓ₀ := by rw [hS'_ne ℓ₀ hne.symm]; exact ShrCtx.put_self S ℓ₁ (S ℓ₀)
  have hidρ : ∀ id, ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := fun id => by
    simp only [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar id absId, ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ _ => identToHLLC_ne_symVar id σ
  have hback : ∀ B ∈ Ω_l.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B hB => by
    have hne' : backVar B.absId ≠ backVar absId := fun h => hfreshAbs ⟨B, hB, backVar_inj.mp h⟩
    simp only [ρ', HLLCEnv.lookup?_set, hne', ↓reduceIte]
    exact HLLCEnv.lookup?_bindValSymsEnv_backVar _ _ _ _
  ihave Henv' : ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) L' S' ρ' uMap bMap fracsEnv loanFracsEnv id w)
    $$ [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_l.env) fun {id w} hget =>
      (OwnIdEntry.congr_env (fun _ => hidρ id)
        fun σ hc => (hρ_sym σ fun hf => hf (.inl ⟨id, w, hget, hc⟩)).symm).trans
      ((OwnIdEntry.congr_loanMap fun ℓ hc => hL'_ne ℓ (hfr ℓ (.inl ⟨id, w, hget, hc⟩))).trans
      (OwnIdEntry.congr_shrCtx fun ℓ hc => hS'_ne ℓ (hfr ℓ (.inl ⟨id, w, hget, hc⟩))))) $$ Henv
  ihave Habs' : OwnAbsList (GF := GF) E prog_hllc L' S' ρ' fracsReq fracsOut Ω_l.abs $$ [Habs]
  · iapply ((OwnAbsList.congr_env hback).trans ((OwnAbsList.congr_loanMap fun B hB ℓ hc =>
      hL'_ne ℓ (hfr ℓ (.inr ⟨B, hB, hc⟩))).trans (OwnAbsList.congr_shrCtx fun B hB ℓ hc =>
      hS'_ne ℓ (hfr ℓ (.inr ⟨B, hB, hc⟩))))) $$ Habs
  icases (rb_rewrite_steps (GF := GF) (E := E) (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (LE := loanFracsEnv) (FR := fracsReq) hne hL'₁ hS'₁ hrew' fracsEnv fracsOut hnd) $$ [Henv' Habs'] with
    ⟨%FE', %FO', ⟨%hids, %hacct⟩, Henv₂, Habs₂⟩
  · isplitl [Henv']
    · iexact Henv'
    · iexact Habs'
  have hp₀_half : p₀.toShrFrac.half = p₀.half.toShrFrac := Subtype.ext rfl
  let fA : FracMap := fun ℓ => if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none
  let pool₃ : FracMap := fun ℓ => if ℓ = ℓ₀ then some p₀.toShrFrac.half else if ℓ = ℓ₁ then some p₀.toShrFrac.half
    else if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ
  icases (rb_pool_prep (GF := GF) (L' := L') (S' := S') (fA := fA) (pool₃ := pool₃)
      (c := fun ℓ => v.containsBorrowShrRes ℓ) hne hls hcov hp₀ hnoself hno₁ hL'_ne hL'₁ hS'_ne hS'₁
      (fun _ => rfl) (fun _ => rfl)) $$ Hpool with ⟨⟨%ls₃, ⟨%hls₃, %hcov₃⟩, Hpool₃⟩, HfA⟩
  obtain ⟨r, hr⟩ : ∃ r, optQpAdd (some p₀.toShrFrac.half)
      (FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ₁) = some r := by
    cases FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ₁ with
    | none => exact ⟨_, rfl⟩
    | some _ => exact ⟨_, rfl⟩
  have hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    refine hcov ℓ ?_
    simp only [fA] at h; split at h
    · simpa using h
    · cases h
  have hpool_b : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → (f_pool ℓ).isSome = Bool.true :=
    fun ℓ h => (hpool_res ℓ (hwf.sharedLoansBorrowsHaveLoan ℓ₀ v ℓ hfind_v h)).isSome
  have hcbrA : ∀ ℓ, (FracMap.add (FracMap.single ℓ₀ r) fA ℓ).isSome =
      RegionAbs.containsBorrowShrRes ℓ { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] } := fun ℓ => by
    rw [FracMap.isSome_add]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
    · have hb : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne h0
      cases hc : v.containsBorrowShrRes ℓ
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, hpf3 ℓ, fA, hb, hc]
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, hpf3 ℓ, fA, hb, hc, hpool_b ℓ hc]
  have hmutA : regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] } = [] := by
    simp [regionAbsLoanMutTys, activeLoanMutTys, hpf8]
  have hborA : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] } = [] := by
    simp [regionAbsBorrowMutTys, activeBorrowMutTys, hpf9]
  ihave HA := (rb_newAbs_entry (E := E) (prog_hllc := prog_hllc) (ρ := ρ')
      (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] })
      (r := r) hL'₁ hS'₁ (by simp [ρ', clo, HLLCEnv.lookup?_set]) hls hcovA
      (by simp [RegionAbs.containsLoanShr, Val.containsLoanShr]) hcbrA hmutA hborA
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact valHasNoLoanShr_of_forall_not_containsLoanShr hpf1)) $$ HfA
  have hst : RbStRen ℓ₀ ℓ₁ Ω_l Ω₂ := RbStRen.of_rewrite hrew' hnd
  obtain ⟨c1, c2, c3, c4, c5⟩ := rb_core_contains (absId := absId) (regions := regions) (v := v) hst hpf1 hpf4
  obtain ⟨f1, f2⟩ := rb_core_find (absId := absId) (regions := regions) (v := v) hst hwf.uniqueLoanShr
    (State.not_containsLoanShr_of_freshLoan hfreshLoan) hpf1
  have hne_abs : ∀ B ∈ Ω₂.abs, B.absId ≠ absId := fun B hB he => by
    have hm : B.absId ∈ Ω_l.abs.map RegionAbs.absId := by rw [← hids]; exact List.mem_map_of_mem hB
    obtain ⟨B₀, hB₀, hB₀id⟩ := List.mem_map.mp hm
    exact hfreshAbs ⟨B₀, hB₀, hB₀id.trans he⟩
  let FR'' : AbsId → FracMap := fun a => if a == absId then FracMap.single ℓ₁ r else fracsReq a
  let FO'' : AbsId → FracMap := fun a => if a == absId then FracMap.add (FracMap.single ℓ₀ r) fA else FO' a
  have hfold := rb_core_fold (Ω₂ := Ω₂)
    (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] })
    (FE' := FE') (FO' := FO') (FO'' := FO'') (pool₃ := pool₃) (fNew := FracMap.add (FracMap.single ℓ₀ r) fA)
    (fun B hB => by simp [FO'', hne_abs B hB]) (by simp [FO''])
  obtain ⟨htot, htot₁⟩ := rb_core_total (f_pool := f_pool) (pool₃ := pool₃) (fA := fA)
    (c := fun ℓ => v.containsBorrowShrRes ℓ) hne hp₀ hnoself hno₁ (fun _ => rfl) (fun _ => rfl) hacct hT₁ hr
  have htot' : ∀ ℓ, ℓ ≠ ℓ₁ →
      FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }).env FE')
        (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }).abs FO'')) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ :=
    fun ℓ h => by rw [hfold ℓ]; exact htot ℓ h
  have htot₁' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }).env FE')
        (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }).abs FO'')) ℓ₁ = some r := by
    rw [hfold ℓ₁]; exact htot₁
  have hfind_tr : ∀ ℓ w, Ω_l.findSharedLoanVal? ℓ = some w → ∃ w', RbRen ℓ₀ ℓ₁ w w' ∧
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }).findSharedLoanVal? ℓ = some w' := fun ℓ w hf => by
    have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_findSharedLoanVal? hf (.inl rfl))
    have hrelf := f2 ℓ hℓ1
    rw [hf] at hrelf
    cases hfo : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v.ty, .loanShr ℓ₁ v_fresh] }).findSharedLoanVal? ℓ with
    | none => rw [hfo] at hrelf; exact hrelf.elim
    | some w' => rw [hfo] at hrelf; exact ⟨w', hrelf, rfl⟩
  have hwf' := rb_core_wf (regions := regions) hwf hrel hst hpart hcore hloan hev_v hbound hρ_sym
  imodintro
  iexists ρ'
  isplitl []
  · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L', S', uMap, FE', loanFracsEnv, FR'', FO'', pool₃, ls₃
    isplitl []
    · ipureintro
      refine ⟨hnoTmp', ?_, hls₃, hcov₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [State.pushAbs]
        rw [List.map_append, List.map_singleton, List.nodup_append, hids]
        refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
        exact hfreshAbs ⟨B, hB, heq⟩
      · intro ℓ h
        rcases (c1 ℓ).mp h with h | h
        · have hs := hpool_res ℓ h
          by_cases h0 : ℓ = ℓ₀
          · simp only [pool₃, h0, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
          · by_cases h1 : ℓ = ℓ₁
            · subst h1; simp only [pool₃, hne, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
            · simp only [pool₃, h0, h1, ↓reduceIte]
              split
              · exact optFracIsPos_map_half hs
              · exact hs
        · simp only [pool₃, h, hne, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
      · intro ℓ hex
        obtain ⟨id, w, hg, hc⟩ := c5 ℓ hex
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩)
        rw [htot' ℓ hℓ1, hshr_e ℓ ⟨id, w, hg, hc⟩]
        dsimp only [State.pushAbs]
        rw [rb_rewrite_foldEnv hrew' loanFracsEnv]
      · intro ℓ B hB hc
        dsimp only [State.pushAbs] at hB
        rcases List.mem_append.mp hB with hB | hB
        · obtain ⟨B₀, hB₀, hid₀, hvals⟩ := rb_forall₂_mem_left hst.abs B hB
          have hc₀ : B₀.containsLoanShr ℓ = Bool.true :=
            (rb_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (RbRen.props hr).1 ℓ) hvals).symm.trans hc
          have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr hc₀⟩)
          simp only [FR'', beq_false_of_ne (hne_abs B hB), Bool.false_eq_true, ↓reduceIte]
          rw [htot' ℓ hℓ1, ← hid₀]
          exact hshr_a ℓ B₀ hB₀ hc₀
        · rw [List.mem_singleton] at hB; subst B
          have hℓ : ℓ = ℓ₁ := by simpa [RegionAbs.containsLoanShr, Val.containsLoanShr, hpf1] using hc
          subst ℓ
          simp only [FR'', beq_self_eq_true, ↓reduceIte, FracMap.single_apply]
          rw [htot₁']; exact optQpLe_refl _
      · intro ℓ q hq
        obtain ⟨hcb, hncs, hft⟩ := hqt ℓ q hq
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_containsBorrowShrRes_state hcb)
        refine ⟨c3 ℓ hℓ0 hℓ1 hcb, fun h => ?_, by rw [htot' ℓ hℓ1]; exact hft⟩
        rcases (c1 ℓ).mp h with h | h
        · exact hncs h
        · exact hℓ1 h
      · intro ℓ hs
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ; rw [hS'₁, hS'_ne ℓ₀ hne.symm, hS₀]; rfl
        · rw [hS'_ne ℓ hℓ1]; exact hS ℓ (by rw [← htot' ℓ hℓ1]; exact hs)
      · intro ℓ v_shr hf
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [f1] at hf; cases hf
          refine ⟨u_pl, hv_s, by rw [hS'₁, hS'_ne ℓ₀ hne.symm, hS₀], hns_u, ?_⟩
          refine rb_valMatches_coarse hpart hcore (fun ℓ' hc => ?_) hm_v hbound
          have hℓ' : ℓ' ≠ ℓ₁ := fun he => by rw [he, hno₁] at hc; cases hc
          exact ⟨hL'_ne ℓ' hℓ', hS'_ne ℓ' hℓ'⟩
        · have hrelf := f2 ℓ hℓ1
          rw [hf] at hrelf
          cases hfl : Ω_l.findSharedLoanVal? ℓ with
          | none => rw [hfl] at hrelf; exact hrelf.elim
          | some w =>
            rw [hfl] at hrelf
            obtain ⟨u, hv, hSℓ, hnsu, hmw⟩ := hval ℓ w hfl
            refine ⟨u, hv, by rw [hS'_ne ℓ hℓ1]; exact hSℓ, hnsu, ?_⟩
            have hm1 : ValMatchesLLBC L' S' ρ' w u hv :=
              ValMatchesLLBC.congr_env (fun σ hc => (hρ_sym σ (not_freshSym_of_findSharedLoanVal? hfl hc)).symm)
                (ValMatchesLLBC.congr_shrCtx (fun ℓ' hc =>
                  (hS'_ne ℓ' (hfr ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc)))).symm)
                (ValMatchesLLBC.congr_loanMap (fun ℓ' hc =>
                  (hL'_ne ℓ' (hfr ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc)))).symm) hmw))
            exact RbRen.valMatchesLLBC hL'₁ hS'₁ hrelf hm1
      · intro ℓ u hv hq hSℓ
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [hS'₁, hS'_ne ℓ₀ hne.symm, hS₀] at hSℓ
          simp only [Option.some.injEq, Prod.mk.injEq] at hSℓ
          obtain ⟨-, rfl⟩ := hSℓ
          exact ⟨v_fresh, f1, (rb_evalVal_transport hfind_tr hfind_v f1 hpart hcore hbound hev_v hρ_sym hns_v hev_v).2 v v_fresh [] hpart
            hcore hv_s rfl hbound⟩
        · rw [hS'_ne ℓ hℓ1] at hSℓ
          obtain ⟨w, hfw', hew⟩ := hagree ℓ u hv hq hSℓ
          obtain ⟨w', hr', hfo⟩ := hfind_tr ℓ w hfw'
          exact ⟨w', hfo, (rb_evalVal_transport hfind_tr hfind_v f1 hpart hcore hbound hev_v hρ_sym
            (fun σ hc hf => hf (EnvState.containsSym_of_findSharedLoanVal? hfw' hc)) hew).1 w' hr'⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hncs, hncm, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl
        refine ⟨c4 ℓ hℓ0 hℓ1 hcl, fun h => ?_, fun h => hncm (c2 ℓ h), by rw [hL'_ne ℓ hℓ1]; exact hLeq⟩
        rcases (c1 ℓ).mp h with h | h
        · exact hncs h
        · exact hℓ1 h
      · intro ℓ us hSe
        obtain ⟨hqs, hSeq⟩ := hS_ext ℓ us hSe
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hqs
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_containsBorrowShrRes_state (hqt ℓ q hq).1)
        exact ⟨hqs, by rw [hS'_ne ℓ hℓ1]; exact hSeq⟩
    isplitl []; · iexact Hinv
    isplitl [Henv₂]
    · dsimp only [State.pushAbs]; iexact Henv₂
    isplitl [Habs₂ HA]
    · dsimp only [State.pushAbs]
      iapply (OwnAbsList.pushAbs Ω₂.abs _).mpr
      isplitl [Habs₂]
      · iapply (OwnAbsList.congr_fracs (fun B hB => by simp [FR'', hne_abs B hB])
          (fun B hB => by simp [FO'', hne_abs B hB])) $$ Habs₂
      · simp only [FR'', FO'', beq_self_eq_true, ↓reduceIte]; iexact HA
    · iexact Hpool₃
  · iexact Hwp'

/-! #### Reborrow of a shared loan (core): node replacement `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` -/

theorem rb_srv_core_props_v {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ absValNoNestedRef v = Bool.true ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | @sym w _ _ hplain _ _ _ =>
    have key : ∀ {z : Val}, z.isPlainVal = Bool.true →
        activeLoanMutTys z = [] ∧ activeBorrowMutTys z = [] ∧ absValNoNestedRef z = Bool.true ∧
          (∀ ℓ, z.containsLoanMut ℓ = Bool.false) := by
      intro z hz
      induction z with
      | lit _ | sym _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
      | left _ _ ih | right _ _ ih => exact ih hz
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.isPlainVal, Bool.and_eq_true] at hz
        obtain ⟨a1, a2, a3, a4⟩ := ih₀ hz.1; obtain ⟨b1, b2, b3, b4⟩ := ih₁ hz.2
        exact ⟨by simp [activeLoanMutTys, a1, b1], by simp [activeBorrowMutTys, a2, b2],
          by simp [absValNoNestedRef, a3, b3], fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ]⟩
      | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.isPlainVal] at hz
    exact key hplain
  | left τ _ ih | right τ _ ih => exact ih (by simpa [Val.allLoansShr] using hc)
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    obtain ⟨a1, a2, a3, a4⟩ := iha hc.1; obtain ⟨b1, b2, b3, b4⟩ := ihb hc.2
    exact ⟨by simp [activeLoanMutTys, a1, b1], by simp [activeBorrowMutTys, a2, b2],
      by simp [absValNoNestedRef, a3, b3], fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ]⟩
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

/-- Coarsening of a core shared payload `v ↦ v_f` (plain subtrees become symbols bound in `ρ`). -/
theorem rbl_payload_coarse {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    ∀ {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {u : LLBC.Val} {hv : HLLC.Val}, RbBound ρ v_f hv →
      OwnShrPayload (GF := GF) L S ρ q a fb fl v u hv ⊢ OwnShrPayload L S ρ q a fb fl v_f u hv := by
  induction h with
  | lit _ | borrowShr _ _ => intro q a fb fl u hv _; exact .rfl
  | @sym w σ τ hplain _ _ hty =>
    intro q a fb fl u hv hb
    cases hb with
    | sym hl =>
      iintro H
      icases (ownShrPayload_plain_cells (hasPlainTy_of_isPlainVal hplain)) $$ H with ⟨%⟨hpt, hfb, hfl⟩, Hc⟩
      rw [hty] at hpt
      dsimp only [OwnShrPayload]
      iframe Hc; ipureintro; exact ⟨hl, hpt, hpt.sizeof_eq, hfb, hfl⟩
  | left τ _ ih =>
    intro q a fb fl u hv hb
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hb with
    | left _ hb₀ =>
      iexists u₀, τ₁', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      iapply (ih (by simpa [Val.allLoansShr] using hc) hb₀) $$ Hsub
  | right τ _ ih =>
    intro q a fb fl u hv hb
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hb with
    | right _ hb₀ =>
      iexists u₀, τ₀', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      iapply (ih (by simpa [Val.allLoansShr] using hc) hb₀) $$ Hsub
  | pair _ _ _ iha ihb =>
    intro q a fb fl u hv hb
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, hfb, hfl⟩
    cases hb with
    | pair hb₀ hb₁ =>
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, hfb, hfl⟩
      isplitl [H₀]; · iapply (iha hc.1 hb₀) $$ H₀
      · iapply (ihb hc.2 hb₁) $$ H₁
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

/-- Replacing the shared-loan node `loan^s ℓ₀ v` of an environment entry by `loan^s ℓ₁ v_f`
    (`ℓ₁` interpreted like `ℓ₀`, `v_f` the core coarsening of `v`): the issued loan fraction moves
    from `ℓ₀` to `ℓ₁` in the entry's loan-fraction map. -/
theorem rbl_entry_node {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v_r v_r' v v_k v_f : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan}
    {Ω_s : State} {splits : List (Loan × Loan)} {u_s : LLBC.Val} {hv_s : HLLC.Val}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hcore : v.allLoansShr = [])
    (hbound : RbBound ρ v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hlook : v_r.lookup vh = some (.loanShr ℓ₀ v)) (hupd : v_r.update vh (.loanShr ℓ₁ v_f) = some v_r') :
    OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id v_r ⊢
      ∃ q c, ⌜LE id = FracMap.add (FracMap.single ℓ₀ q) c⌝ ∗
        OwnIdEntry L S ρ uMap bMap FE
          (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) c else LE id') id v_r' := by
  iintro Hid
  icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  have hbot : v_r'.isBot = v_r.isBot := val_isBot_eq_of_update hlook hupd rfl
  have hno' : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r' = Bool.true := fun hn => by
    have := valHasNoBorrowMutAndLoans_of_lookup (hno hn) hlook
    simp [valHasNoBorrowMutAndLoans] at this
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    dsimp only [OwnValLoanFrac]
    icases Hu with ⟨%q_keep, %q_out, %a, %v_in, %fl_in, %h, Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    have hu_eq : hu = hv_s := by
      have := hSu.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hu
    ihave Hw : OwnValLoanFrac (GF := GF) L S ρ fb_u (FracMap.add (FracMap.single ℓ₁ q_out.toShrFrac) fl_in)
        (.loanShr ℓ₁ v_f) u_llbc hv_s $$ [Haddr Hpay]
    · dsimp only [OwnValLoanFrac]
      iexists q_keep, q_out, a, v_in, fl_in
      isplitl []
      · ipureintro; exact ⟨hq, by rw [hLℓ]; exact hul, by rw [hSℓ]; exact hSu, rfl⟩
      isplitl [Haddr]
      · rw [hLℓ]; iexact Haddr
      · iapply (rbl_payload_coarse hpart hcore hbound) $$ Hpay
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₁ v_f) %u_llbc %hv_s %fb_u
      %(FracMap.add (FracMap.single ℓ₁ q_out.toShrFrac) fl_in) %v_r'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    have hhe : hv' = hv := by
      rw [hllcValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hve; subst hhe
    iexists q_out.toShrFrac, FracMap.add fl_in fl_ctx
    isplitl []; · ipureintro; rw [hfl, hflu, FracMap.add_assoc]
    iapply (OwnIdEntry_equiv id v_r').mpr
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfb, ← FracMap.add_assoc]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    dsimp only [OwnShrPayload]
    icases Hu with ⟨%q_keep, %q_out, %v_in, %fl_in, %h, Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    have hu_eq : hu = hv_s := by
      have := hSu.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hu
    ihave Hw : OwnShrPayload (GF := GF) L S ρ q_u a_u fb_u (FracMap.add (FracMap.single ℓ₁ q_out.toShrFrac) fl_in)
        (.loanShr ℓ₁ v_f) u_llbc hv_s $$ [Haddr Hpay]
    · dsimp only [OwnShrPayload]
      iexists q_keep, q_out, v_in, fl_in
      isplitl []
      · ipureintro; exact ⟨hq, by rw [hLℓ]; exact hul, by rw [hSℓ]; exact hSu, rfl⟩
      isplitl [Haddr]
      · rw [hLℓ]; iexact Haddr
      · iapply (rbl_payload_coarse hpart hcore hbound) $$ Hpay
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₁ v_f) %u_llbc %fb_u
      %(FracMap.add (FracMap.single ℓ₁ q_out.toShrFrac) fl_in) %v_r'
      %⟨hupd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', _, _⟩ := h'
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    subst hve
    iexists q_out.toShrFrac, FracMap.add fl_in fl_ctx
    isplitl []; · ipureintro; rw [hfl, hflu, FracMap.add_assoc]
    iapply (OwnIdEntry_equiv id v_r').mpr
    iexists v_llbc', hv
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfb, ← FracMap.add_assoc]; iexact Hv'

/-- Renaming the required `ℓ₁`-token of a bag back to `ℓ₀` (with `ℓ₁` interpreted like `ℓ₀`). -/
theorem rbl_bag_rename_back {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {g g' : FracMap}
    (hg'₁ : g' ℓ₁ = g ℓ₀) (hg'₀ : g' ℓ₀ = none) (hg₁ : g ℓ₁ = none)
    (hg'o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → g' ℓ = g ℓ) :
    ⊢ ∀ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ -∗
      shrTokBag (GF := GF) L S g' ls' ={E}=∗
        ∃ ls, ⌜ls.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls⌝ ∗ shrTokBag L S g ls := by
  iintro %ls' ⟨%hls', %hcov'⟩ Hbag
  cases hg0 : g ℓ₀ with
  | none =>
    have hpt : ∀ ℓ, g' ℓ = g ℓ := fun ℓ => by
      by_cases h0 : ℓ = ℓ₀
      · subst h0; rw [hg'₀, hg0]
      · by_cases h1 : ℓ = ℓ₁
        · subst h1; rw [hg'₁, hg0, hg₁]
        · exact hg'o ℓ h0 h1
    imodintro; iexists ls'
    isplitl []; · ipureintro; exact ⟨hls', fun ℓ h => hcov' ℓ (by rw [hpt]; exact h)⟩
    iapply (rb_bag_congr hpt) $$ Hbag
  | some q =>
    have hs : (g' ℓ₁).isSome = Bool.true := by rw [hg'₁, hg0]; rfl
    icases (rb_bag_move (GF := GF) (L := L) (S := S) (ℓ₀ := ℓ₁) (ℓ₁ := ℓ₀) (Ne.symm hne) hLℓ.symm hSℓ.symm
      Bool.false hls' hcov' hs) $$ Hbag with ⟨%ls, ⟨%hls, %hcov⟩, Hres⟩
    have hpt : ∀ ℓ, (fun ℓ => if ℓ == ℓ₁ then (if Bool.false = Bool.true then (g' ℓ₁).map ShrFrac.half else none)
        else if ℓ == ℓ₀ then optQpAdd (g' ℓ₀) (if Bool.false = Bool.true then (g' ℓ₁).map ShrFrac.half else g' ℓ₁)
        else g' ℓ) ℓ = g ℓ := fun ℓ => by
      by_cases h1 : ℓ = ℓ₁
      · subst h1; simp [hg₁]
      · by_cases h0 : ℓ = ℓ₀
        · subst h0; simp [h1, hg'₀, hg'₁]
        · simp [h0, h1, hg'o ℓ h0 h1]
    imodintro; iexists ls
    isplitl []; · ipureintro; exact ⟨hls, fun ℓ h => hcov ℓ (by rw [hpt]; exact h)⟩
    iapply (rb_bag_congr hpt) $$ Hres

theorem rbl_val_cls_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      all_goals simp [Val.containsLoanShr, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hvl]
      · simp [Val.containsLoanShr, ih₁ hvl]

/-- Replacing the shared-loan node `loan^s ℓ₀ v` inside an abstraction by `loan^s ℓ₁ v_f`: the
    abstraction now requires at `ℓ₁` (interpreted like `ℓ₀`) what it required at `ℓ₀`. -/
theorem rbl_abs_node {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {FR FO : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' Ω_s : State} {h : Hole} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hcore : v.allLoansShr = [])
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some (.loanShr ℓ₀ v))
    (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω'.containsLoanShr ℓ₀) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO Ω.abs ⊢
      ∃ FR', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ B ∈ Ω'.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₁ ∧ B₀.containsLoanShr ℓ = Bool.true ∧ FR' B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧ FR' B.absId ℓ₁ = FR B₀.absId ℓ₀)))⌝ ∗
        OwnAbsList E prog_hllc L S ρ FR' FO Ω'.abs := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨hp1, hp2, hp3, -, -, -, -, hp8, hp9⟩ := rb_srv_core_props hpart hcore
  obtain ⟨hv8, hv9, -, -⟩ := rb_srv_core_props_v hpart hcore
  have hty := (SharedReborrowVal.ty_eq hpart).2
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₁ v_f)
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by simp [activeLoanMutTys, hp8, hv8]))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by simp [activeBorrowMutTys, hp9, hv9])
        (by simp [Val.ty, hty]))
  have hbshr : ∀ ℓ, B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun ℓ =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu
      (by simp [Val.containsBorrowShrRes, hp3 ℓ]))
  have hls_o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsLoanShr ℓ = B.containsLoanShr ℓ := fun ℓ h0 h1 =>
    list_set_any_eq _ hidx (rb_val_containsLoanShr_of_update hvl hvu
      (by simp [Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1, hp1 ℓ, hp2 ℓ]))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hB'₁ : B'.containsLoanShr ℓ₁ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr])⟩
  have hB₀ : B.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩
  iintro Habs
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
  have hq₁ : FR B.absId ℓ₁ = none := by
    cases hq : FR B.absId ℓ₁ with
    | none => rfl
    | some _ =>
      exact absurd (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr (hdomq ℓ₁ (by simp [hq]))⟩) hfr₁
  let qr' : FracMap := fun ℓ => if ℓ = ℓ₁ then FR B.absId ℓ₀ else if ℓ = ℓ₀ then none else FR B.absId ℓ
  have hlshr' : ∀ ℓ, (qr' ℓ).isSome = Bool.true → B'.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h1 : ℓ = ℓ₁
    · subst h1; exact hB'₁
    · by_cases h0 : ℓ = ℓ₀
      · subst h0; simp [qr', h1] at hs
      · simp only [qr', h1, h0, ↓reduceIte] at hs
        rw [hls_o ℓ h0 h1]; exact hdomq ℓ hs
  ihave Hconv := rbl_bag_rename_back (GF := GF) (E := E) (L := L) (S := S) (g := FR B.absId) (g' := qr') hne hLℓ hSℓ
    (by simp [qr']) (by simp [qr', Ne.symm hne]) hq₁ (fun ℓ h0 h1 => by simp [qr', h0, h1])
  have hren : ShrSkelLeR (fun x => if x = ℓ₁ then ℓ₀ else x) v_r' v_r := by
    refine ShrSkelLeR.of_update (fun ℓ hc => ?_) hvl hvu ⟨fun ℓ p hn => ?_, fun ℓs p ℓ hT => ?_⟩
    · have hne1 : ℓ ≠ ℓ₁ := fun he => by
        subst he
        exact hfr₁ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
          (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
      simp [hne1]
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · simp; exact .inl ⟨rfl, rfl⟩
      · exact absurd (valShrNodes_containsLoanShr hn) (by simp [hp1])
    · rcases hT with ⟨_, hn⟩ | hT
      · exact absurd (valShrNodes_containsLoanShr hn) (by simp [hp1])
      · exact absurd (valShrTriples_containsLoanShr hT).1 (by simp [hp1])
  have hLr : ∀ x, L (if x = ℓ₁ then ℓ₀ else x) = L x := fun x => by by_cases hx : x = ℓ₁ <;> simp [hx, hLℓ]
  have hSr : ∀ x, S (if x = ℓ₁ then ℓ₀ else x) = S x := fun x => by by_cases hx : x = ℓ₁ <;> simp [hx, hSℓ]
  ihave HB' := (OwnAbsEntry.precompose_req (A := B) (A' := B') (q_req' := qr') rfl hmut hbor hbshr hlshr'
    (htrip := fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact ⟨ℓs, ℓ, ⟨z, hz, hT⟩, rfl, rfl, rfl⟩
      · exact ⟨_, _, ⟨v_r, List.mem_of_getElem? hidx, hren.2 ℓs p ℓ hT⟩,
          (hLr ℓs).symm, (hLr ℓ).symm, (hSr ℓs).symm⟩))
    $$ Hconv HB
  iexists (fun a => if a == B.absId then qr' else FR a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC]
    · intro C hC ℓ hcl
      simp only [State.updateAbsVals, List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      by_cases hCB : C₀.absId = B.absId
      · have hC₀B : C₀ = B := abs_eq_of_nodup_absId hnd hC₀ hB hCB
        subst hC₀B
        simp only [beq_self_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, ?_⟩
        by_cases h1 : ℓ = ℓ₁
        · subst h1; exact .inr ⟨rfl, hB₀, by simp [qr']⟩
        · have h0 : ℓ ≠ ℓ₀ := by
            rintro rfl
            exact hno₀ (.inr ⟨B', by simp [State.updateAbsVals]; exact ⟨C₀, hC₀, by simp [B']⟩, hcl⟩)
          refine .inl ⟨h1, by rw [← hls_o ℓ h0 h1]; exact hcl, by simp [qr', h0, h1]⟩
      · simp only [beq_false_of_ne hCB, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, .inl ⟨fun he => ?_, hcl, rfl⟩⟩
        exact hfr₁ (he ▸ .inr ⟨C₀, hC₀, RegionAbs.containsLoan_of_containsLoanShr hcl⟩)
  · simp only [State.updateAbsVals]
    iapply (OwnAbsList.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
    isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
    iapply (OwnAbsList.congr_fracs (fun C hC => ?_) fun _ _ => rfl) $$ Hrest
    have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
    simp [hne_C]

/-- Node replacement `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` (at any hole, in a variable or an abstraction) on
    raw environment/abstraction ownership, with the induced loan-fraction bookkeeping. -/
theorem rbl_node_update {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {FR FO : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω₁ Ω_s : State} {h : Hole} {v v_k v_f : Val} {splits : List (Loan × Loan)} {u_s : LLBC.Val}
    {hv_s : HLLC.Val}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hcore : v.allLoansShr = [])
    (hbound : RbBound ρ v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hlook : Ω.lookup h = some (.loanShr ℓ₀ v)) (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω₁)
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω₁.containsLoanShr ℓ₀) :
    ([∗map] id ↦ w ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w) ∗
      OwnAbsList E prog_hllc L S ρ FR FO Ω.abs ⊢
    ∃ LE₁ FR₁, ⌜Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
        (∀ ℓ, (∃ id w, Ω₁ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
          (ℓ ≠ ℓ₁ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE ℓ) ∨
          (ℓ = ℓ₁ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ₀ = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ₁ = foldEnvFrac Ω.env LE ℓ₀)) ∧
        (∀ B ∈ Ω₁.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
          ((ℓ ≠ ℓ₁ ∧ B₀.containsLoanShr ℓ = Bool.true ∧ FR₁ B.absId ℓ = FR B₀.absId ℓ) ∨
           (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧ FR₁ B.absId ℓ₁ = FR B₀.absId ℓ₀)))⌝ ∗
      ([∗map] id ↦ w ∈ Ω₁.env, OwnIdEntry L S ρ uMap bMap FE LE₁ id w) ∗
      OwnAbsList E prog_hllc L S ρ FR₁ FO Ω₁.abs := by
  obtain ⟨hp1, hp2, -, -, -, -, -, -, -⟩ := rb_srv_core_props hpart hcore
  have hfr : ∀ ℓ, Ω.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfr₁ (he ▸ h)
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id_r, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ₁
    have hnl_env : ∀ id w, Iris.Std.PartialMap.get? (M := StateF) Ω.env id = some w →
        w.containsLoanShr ℓ₁ = Bool.false := fun id w hg => by
      cases hc : w.containsLoanShr ℓ₁
      · rfl
      · exact absurd rfl (hfr ℓ₁ (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩))
    have hnl₀_env₁ : ∀ id w, Iris.Std.PartialMap.get? (M := StateF) (Ω.set id_r v_r').env id = some w →
        w.containsLoanShr ℓ₀ = Bool.false := fun id w hg => by
      cases hc : w.containsLoanShr ℓ₀
      · rfl
      · exact absurd (.inl ⟨id, w, hg, hc⟩) hno₀
    have hcls_o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := fun ℓ h0 h1 =>
      rb_val_containsLoanShr_of_update hvl hvu
        (by simp [Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1, hp1 ℓ, hp2 ℓ])
    iintro ⟨Henv, Habs⟩
    icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ₁) hnl_env) $$ Henv with ⟨Henv, %hLE₁⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    icases (rbl_entry_node hLℓ hSℓ hpart hcore hbound hS₀ hvl hvu) $$ Hid with ⟨%q, %c, %hLE, Hid'⟩
    ihave Henv₁ : [∗map] id ↦ w ∈ (Ω.set id_r v_r').env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE
        (fun id' => if id' == id_r then FracMap.add (FracMap.single ℓ₁ q) c else LE id') id w $$ [Hid' Hrest]
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      isplitl [Hid']; · iexact Hid'
      iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
      · cases hdel
      · rename_i hne_id
        have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
        exact OwnIdEntry.congr_frac rfl (by simp [beq_false_of_ne hne'])
    icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ₀) hnl₀_env₁) $$ Henv₁ with ⟨Henv₁, %hLE₁₀⟩
    have hacc : rbAcct ℓ₀ ℓ₁ (foldEnvFrac Ω.env LE)
        (foldEnvFrac (Ω.set id_r v_r').env
          (fun id' => if id' == id_r then FracMap.add (FracMap.single ℓ₁ q) c else LE id')) := by
      have hset := foldEnvFrac_set_of_some LE (FracMap.add (FracMap.single ℓ₁ q) c) (w := v_r') hget
      simp only at hset
      dsimp only [State.set]
      rw [hset, foldEnvFrac_delete LE hget, hLE]
      exact (rbAcct.single_move hne q c).add_right _
    iexists (fun id' => if id' == id_r then FracMap.add (FracMap.single ℓ₁ q) c else LE id'), FR
    isplitl []
    · ipureintro
      refine ⟨rfl, fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B hB ℓ hcl => ?_⟩
      · by_cases h1 : ℓ = ℓ₁
        · subst ℓ
          refine .inr ⟨rfl, ⟨id_r, v_r, hget, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩, ?_⟩
          have h2 := hacc.2
          rw [hLE₁₀, hLE₁, optQpAdd_none_left, optQpAdd_none_right] at h2
          exact h2
        · have h0 : ℓ ≠ ℓ₀ := by rintro rfl; exact hno₀ (.inl ⟨id, w, hg, hc⟩)
          refine .inl ⟨h1, ?_, hacc.1 ℓ h0 h1⟩
          simp only [State.set_apply] at hg
          split at hg
          · rename_i hid; cases hg
            exact ⟨id_r, v_r, hget, by rw [← hcls_o ℓ h0 h1]; exact hc⟩
          · exact ⟨id, w, hg, hc⟩
      · refine ⟨B, hB, rfl, .inl ⟨fun he => ?_, hcl, rfl⟩⟩
        exact hfr ℓ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hcl⟩) he
    isplitl [Henv₁]
    · iexact Henv₁
    · dsimp only [State.set]; iexact Habs
  | true =>
    iintro ⟨Henv, Habs⟩
    icases (rbl_abs_node (E := E) (prog_hllc := prog_hllc) (ρ := ρ) (FR := FR) (FO := FO) hne hLℓ hSℓ hpart hcore
      hia hlook hupd hnd hfr₁ hno₀) $$ Habs with ⟨%FR₁, ⟨%henv, %hids, %hNA⟩, Habs₁⟩
    iexists LE, FR₁
    isplitl []
    · ipureintro
      refine ⟨hids, fun ℓ ⟨id, w, hg, hc⟩ => ?_, hNA⟩
      have hg' : Ω id = some w := by
        change Iris.Std.PartialMap.get? (M := StateF) Ω₁.env id = some w at hg
        rw [henv] at hg; exact hg
      refine .inl ⟨fun he => hfr ℓ (.inl ⟨id, w, hg', Val.containsLoan_of_containsLoanShr hc⟩) he,
        ⟨id, w, hg', hc⟩, by rw [henv]⟩
    rw [henv]; iframe Henv Habs₁

/-- `w'` is `w` with borrows of `ℓ₀` possibly renamed to `ℓ₁` and the loan node `loan^s ℓ₀ v`
    possibly replaced by `loan^s ℓ₁ v_f`. -/
inductive RblRen (ℓ₀ ℓ₁ : Loan) (v v_f : Val) : Val → Val → Prop where
  | refl (w : Val) : RblRen ℓ₀ ℓ₁ v v_f w w
  | shr (τ : Ty) : RblRen ℓ₀ ℓ₁ v v_f (.borrowShr ℓ₀ τ) (.borrowShr ℓ₁ τ)
  | res (τ : Ty) : RblRen ℓ₀ ℓ₁ v v_f (.borrowRes ℓ₀ τ) (.borrowRes ℓ₁ τ)
  | node : RblRen ℓ₀ ℓ₁ v v_f (.loanShr ℓ₀ v) (.loanShr ℓ₁ v_f)
  | pair {a a' b b' : Val} : RblRen ℓ₀ ℓ₁ v v_f a a' → RblRen ℓ₀ ℓ₁ v v_f b b' →
      RblRen ℓ₀ ℓ₁ v v_f (.pair a b) (.pair a' b')
  | left {a a' : Val} (τ : Ty) : RblRen ℓ₀ ℓ₁ v v_f a a' → RblRen ℓ₀ ℓ₁ v v_f (.left a τ) (.left a' τ)
  | right {a a' : Val} (τ : Ty) : RblRen ℓ₀ ℓ₁ v v_f a a' → RblRen ℓ₀ ℓ₁ v v_f (.right a τ) (.right a' τ)
  | borrowMut {a a' : Val} (ℓ : Loan) : RblRen ℓ₀ ℓ₁ v v_f a a' →
      RblRen ℓ₀ ℓ₁ v v_f (.borrowMut ℓ a) (.borrowMut ℓ a')
  | loanShr {a a' : Val} (ℓ : Loan) : RblRen ℓ₀ ℓ₁ v v_f a a' →
      RblRen ℓ₀ ℓ₁ v v_f (.loanShr ℓ a) (.loanShr ℓ a')

theorem RblRen.of_rbRen {ℓ₀ ℓ₁ : Loan} {v v_f w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w') :
    RblRen ℓ₀ ℓ₁ v v_f w w' := by
  induction h with
  | refl => exact .refl _
  | shr τ => exact .shr τ
  | res τ => exact .res τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

theorem rb_rbRen_eq_of_noBor {ℓ₀ ℓ₁ : Loan} {w w' : Val} (h : RbRen ℓ₀ ℓ₁ w w')
    (hno : w.containsBorrowShrRes ℓ₀ = Bool.false) : w' = w := by
  induction h with
  | refl => rfl
  | shr _ | res _ => simp [Val.containsBorrowShrRes] at hno
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hno
    rw [ih₀ hno.1, ih₁ hno.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => rw [ih hno]

/-- Composition of a node replacement with a subsequent borrow renaming (`v_f` mentions no `ℓ₀`). -/
theorem RblRen.trans_rbRen {ℓ₀ ℓ₁ : Loan} {v v_f a b c : Val} (hne : ℓ₁ ≠ ℓ₀)
    (hvf : v_f.containsBorrowShrRes ℓ₀ = Bool.false)
    (h₁ : RblRen ℓ₀ ℓ₁ v v_f a b) (h₂ : RbRen ℓ₀ ℓ₁ b c) : RblRen ℓ₀ ℓ₁ v v_f a c := by
  induction h₁ generalizing c with
  | refl => exact RblRen.of_rbRen h₂
  | shr τ =>
    rw [rb_rbRen_eq_of_noBor h₂ (by simp [Val.containsBorrowShrRes, beq_false_of_ne (Ne.symm hne)])]
    exact .shr τ
  | res τ =>
    rw [rb_rbRen_eq_of_noBor h₂ (by simp [Val.containsBorrowShrRes, beq_false_of_ne (Ne.symm hne)])]
    exact .res τ
  | node =>
    cases h₂ with
    | refl => exact .node
    | loanShr _ h => rw [rb_rbRen_eq_of_noBor h hvf]; exact .node
  | pair _ _ ih₀ ih₁ => cases h₂ with
    | refl => exact .pair (ih₀ (.refl _)) (ih₁ (.refl _))
    | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | left τ _ ih => cases h₂ with
    | refl => exact .left τ (ih (.refl _))
    | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases h₂ with
    | refl => exact .right τ (ih (.refl _))
    | right _ h => exact .right τ (ih h)
  | borrowMut ℓ _ ih => cases h₂ with
    | refl => exact .borrowMut ℓ (ih (.refl _))
    | borrowMut _ h => exact .borrowMut ℓ (ih h)
  | loanShr ℓ _ ih => cases h₂ with
    | refl => exact .loanShr ℓ (ih (.refl _))
    | loanShr _ h => exact .loanShr ℓ (ih h)

/-- A node replacement at a hole is an `RblRen`. -/
theorem RblRen.of_update {ℓ₀ ℓ₁ : Loan} {v v_f u u' w w' : Val} {vh : ValHole}
    (hw : RblRen ℓ₀ ℓ₁ v v_f w w') (hvl : u.lookup vh = some w) (hvu : u.update vh w' = some u') :
    RblRen ℓ₀ ℓ₁ v v_f u u' := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .left τ (ih hvl hup)
  | right z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .right τ (ih hvl hup)
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .borrowMut ℓ (ih hvl hup)
  | loanShr ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .loanShr ℓ (ih hvl hup)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z', hup, rfl⟩; exact .pair (ih₀ hvl hup) (.refl _)
      · rcases hvu with ⟨z', hup, rfl⟩; exact .pair (.refl _) (ih₁ hvl hup)

theorem rb_srv_core_vf_loan {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    ∀ ℓ, v_f.containsLoan ℓ = v_f.containsBorrowShrRes ℓ := by
  induction h with
  | lit _ | borrowShr _ _ | sym _ _ _ _ => intro ℓ; rfl
  | left τ _ ih | right τ _ ih => exact ih (by simpa [Val.allLoansShr] using hc)
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    intro ℓ; simp [Val.containsLoan, Val.containsBorrowShrRes, iha hc.1 ℓ, ihb hc.2 ℓ]
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc


theorem rb_srv_core_payloadOK {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hc : v.allLoansShr = []) :
    absBorrowMutPayloadOK v_f = absBorrowMutPayloadOK v := by
  induction h with
  | lit _ | borrowShr _ _ => rfl
  | @sym w _ _ hplain _ _ _ =>
    have key : ∀ {z : Val}, z.isPlainVal = Bool.true → absBorrowMutPayloadOK z = Bool.true := by
      intro z hz
      induction z with
      | lit _ | sym _ _ => rfl
      | left _ _ ih | right _ _ ih => exact ih hz
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.isPlainVal, Bool.and_eq_true] at hz
        simp [absBorrowMutPayloadOK, ih₀ hz.1, ih₁ hz.2]
      | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.isPlainVal] at hz
    exact (key hplain).symm
  | left τ _ ih | right τ _ ih => exact ih (by simpa [Val.allLoansShr] using hc)
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
    simp [absBorrowMutPayloadOK, iha hc.1, ihb hc.2]
  | loanShr_keep _ _ | loanShr_fresh _ _ | loanShr_split_keep _ _ | loanShr_split_fresh _ _ =>
    simp [Val.allLoansShr] at hc

/-- Facts preserved by `RblRen` (core node replacement). -/
theorem RblRen.props {ℓ₀ ℓ₁ : Loan} {Ω : State} {v v_k v_f w w' : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits) (hcore : v.allLoansShr = [])
    (h : RblRen ℓ₀ ℓ₁ v v_f w w') :
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w'.containsLoanShr ℓ = w.containsLoanShr ℓ) ∧
    (∀ ℓ, w'.containsLoanMut ℓ = w.containsLoanMut ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w'.containsBorrowShrRes ℓ = w.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w'.containsLoan ℓ = w.containsLoan ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w'.countLoanShr ℓ = w.countLoanShr ℓ) ∧
    absValNoNestedRef w' = absValNoNestedRef w ∧ absBorrowMutPayloadOK w' = absBorrowMutPayloadOK w ∧
    activeLoanMutTys w' = activeLoanMutTys w ∧ activeBorrowMutTys w' = activeBorrowMutTys w ∧
    w'.ty = w.ty := by
  obtain ⟨hp1, hp2, hp3, hp4, -, hp6, hp7, hp8, hp9⟩ := rb_srv_core_props hpart hcore
  obtain ⟨hv8, hv9, hv7, hv_lm⟩ := rb_srv_core_props_v hpart hcore
  have hvf_cl := rb_srv_core_vf_loan hpart hcore
  have hty := (SharedReborrowVal.ty_eq hpart).2
  have hpok := rb_srv_core_payloadOK hpart hcore
  induction h with
  | refl => exact ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  | shr τ | res τ =>
    refine ⟨fun _ _ _ => rfl, fun _ => rfl, fun ℓ h0 h1 => ?_, fun ℓ h0 h1 => ?_, fun _ _ _ => rfl,
      rfl, rfl, rfl, rfl, rfl⟩
    · simp [Val.containsBorrowShrRes, beq_false_of_ne h0, beq_false_of_ne h1]
    · simp [Val.containsLoan, beq_false_of_ne h0, beq_false_of_ne h1]
  | node =>
    refine ⟨fun ℓ h0 h1 => ?_, fun ℓ => ?_, fun ℓ _ _ => ?_, fun ℓ h0 h1 => ?_, fun ℓ h0 h1 => ?_,
      ?_, by simp [absBorrowMutPayloadOK, hpok], ?_, ?_, ?_⟩
    · simp [Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1, hp1 ℓ, hp2 ℓ]
    · simp [Val.containsLoanMut, hp4 ℓ, hv_lm ℓ]
    · simp [Val.containsBorrowShrRes, hp3 ℓ]
    · simp [Val.containsLoan, beq_false_of_ne h0, beq_false_of_ne h1, hvf_cl ℓ, hp6 ℓ, hp3 ℓ]
    · simp [Val.countLoanShr, h0, h1, Val.countLoanShr_eq_zero_of_containsLoanShr_false (hp1 ℓ),
        Val.countLoanShr_eq_zero_of_containsLoanShr_false (hp2 ℓ)]
    · simp [absValNoNestedRef, hp7, hv7]
    · simp [activeLoanMutTys, hp8, hv8]
    · simp [activeBorrowMutTys, hp9, hv9]
    · simp [Val.ty, hty]
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a6', a7, a8, a9⟩ := ih₀
    obtain ⟨b1, b2, b3, b4, b5, b6, b6', b7, b8, b9⟩ := ih₁
    exact ⟨fun ℓ h0 h1 => by simp [Val.containsLoanShr, a1 ℓ h0 h1, b1 ℓ h0 h1],
      fun ℓ => by simp [Val.containsLoanMut, a2, b2],
      fun ℓ h0 h1 => by simp [Val.containsBorrowShrRes, a3 ℓ h0 h1, b3 ℓ h0 h1],
      fun ℓ h0 h1 => by simp [Val.containsLoan, a4 ℓ h0 h1, b4 ℓ h0 h1],
      fun ℓ h0 h1 => by simp [Val.countLoanShr, a5 ℓ h0 h1, b5 ℓ h0 h1],
      by simp [absValNoNestedRef, a6, b6], by simp [absBorrowMutPayloadOK, a6', b6'],
      by simp [activeLoanMutTys, a7, b7], by simp [activeBorrowMutTys, a8, b8], by simp [Val.ty, a9, b9]⟩
  | left τ _ ih | right τ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a6', a7, a8, a9⟩ := ih
    exact ⟨fun ℓ h0 h1 => by simpa [Val.containsLoanShr] using a1 ℓ h0 h1,
      fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ h0 h1 => by simpa [Val.containsBorrowShrRes] using a3 ℓ h0 h1,
      fun ℓ h0 h1 => by simpa [Val.containsLoan] using a4 ℓ h0 h1,
      fun ℓ h0 h1 => by simpa [Val.countLoanShr] using a5 ℓ h0 h1,
      by simpa [absValNoNestedRef] using a6, by simpa [absBorrowMutPayloadOK] using a6',
      by simpa [activeLoanMutTys] using a7, by simpa [activeBorrowMutTys] using a8, by simp [Val.ty, a9]⟩
  | borrowMut ℓ' _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a6', a7, a8, a9⟩ := ih
    exact ⟨fun ℓ h0 h1 => by simpa [Val.containsLoanShr] using a1 ℓ h0 h1,
      fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ h0 h1 => by simpa [Val.containsBorrowShrRes] using a3 ℓ h0 h1,
      fun ℓ h0 h1 => by simp [Val.containsLoan, a4 ℓ h0 h1],
      fun ℓ h0 h1 => by simpa [Val.countLoanShr] using a5 ℓ h0 h1,
      by simpa [absValNoNestedRef] using a6', rfl,
      by simpa [activeLoanMutTys] using a7, by simp [activeBorrowMutTys, a9], by simp [Val.ty, a9]⟩
  | loanShr ℓ' _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a6', a7, a8, a9⟩ := ih
    exact ⟨fun ℓ h0 h1 => by simp [Val.containsLoanShr, a1 ℓ h0 h1],
      fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ h0 h1 => by simpa [Val.containsBorrowShrRes] using a3 ℓ h0 h1,
      fun ℓ h0 h1 => by simp [Val.containsLoan, a4 ℓ h0 h1],
      fun ℓ h0 h1 => by simp [Val.countLoanShr, a5 ℓ h0 h1],
      by simpa [absValNoNestedRef] using a6, by simpa [absBorrowMutPayloadOK] using a6',
      by simpa [activeLoanMutTys] using a7, by simpa [activeBorrowMutTys] using a8, by simp [Val.ty, a9]⟩

def rblOptRel (ℓ₀ ℓ₁ : Loan) (v v_f : Val) : Option Val → Option Val → Prop
  | none, none => True
  | some x, some x' => RblRen ℓ₀ ℓ₁ v v_f x x'
  | _, _ => False

theorem rblOptRel_refl (ℓ₀ ℓ₁ : Loan) (v v_f : Val) : ∀ o : Option Val, rblOptRel ℓ₀ ℓ₁ v v_f o o
  | none => trivial
  | some x => RblRen.refl x

theorem rb_findSharedLoan?_none {w : Val} {ℓ : Loan} (h : w.containsLoanShr ℓ = Bool.false) :
    w.findSharedLoan? ℓ = none := by
  cases hf : w.findSharedLoan? ℓ with
  | none => rfl
  | some _ => rw [val_containsLoanShr_of_findSharedLoan? hf] at h; cases h

theorem RblRen.findSharedLoan? {ℓ₀ ℓ₁ : Loan} {Ω : State} {v v_k v_f w w' : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits) (hcore : v.allLoansShr = [])
    (h : RblRen ℓ₀ ℓ₁ v v_f w w') (ℓ : Loan) (h0 : ℓ ≠ ℓ₀) (h1 : ℓ ≠ ℓ₁) :
    rblOptRel ℓ₀ ℓ₁ v v_f (w.findSharedLoan? ℓ) (w'.findSharedLoan? ℓ) := by
  obtain ⟨hp1, hp2, -, -, -, -, -, -, -⟩ := rb_srv_core_props hpart hcore
  induction h with
  | refl w => exact rblOptRel_refl _ _ _ _ _
  | shr _ | res _ => trivial
  | node =>
    simp only [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), beq_false_of_ne (Ne.symm h1),
      Bool.false_eq_true, ↓reduceIte, rb_findSharedLoan?_none (hp1 ℓ), rb_findSharedLoan?_none (hp2 ℓ)]
    trivial
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?]
    revert ih₀ ih₁
    cases (Val.findSharedLoan? ℓ _) <;> cases (Val.findSharedLoan? ℓ _) <;>
      cases (Val.findSharedLoan? ℓ _) <;> cases (Val.findSharedLoan? ℓ _) <;>
      simp [rblOptRel, Option.orElse] <;> intros <;> assumption
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | @loanShr a a' ℓ' hren ih =>
    simp only [Val.findSharedLoan?]
    split
    · exact hren
    · exact ih

theorem RblRen.valMatchesLLBC {ℓ₀ ℓ₁ : Loan} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} {u_s : LLBC.Val} {hv_s : HLLC.Val}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hcore : v.allLoansShr = [])
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hbound : RbBound ρ v_f hv_s)
    {w w' : Val} (h : RblRen ℓ₀ ℓ₁ v v_f w w') :
    ∀ {u : LLBC.Val} {hv : HLLC.Val}, ValMatchesLLBC L S ρ w u hv → ValMatchesLLBC L S ρ w' u hv := by
  induction h with
  | refl => exact id
  | shr τ | res τ =>
    intro u hv hm; obtain ⟨u_s', hu, hs⟩ := hm; exact ⟨u_s', by rw [hLℓ]; exact hu, by rw [hSℓ]; exact hs⟩
  | node =>
    intro u hv hm
    obtain ⟨hs, hmv⟩ := hm
    have hhv : hv = hv_s := by
      have := hs.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hhv
    exact ⟨by rw [hSℓ]; exact hs, rb_valMatches_coarse hpart hcore (fun _ _ => ⟨rfl, rfl⟩) hmv hbound⟩
  | pair _ _ ih₀ ih₁ =>
    intro u hv hm; obtain ⟨u₀, u₁, hv₀, hv₁, hu, hhv, h₀, h₁⟩ := hm
    exact ⟨u₀, u₁, hv₀, hv₁, hu, hhv, ih₀ h₀, ih₁ h₁⟩
  | left τ _ ih | right τ _ ih =>
    intro u hv hm; obtain ⟨u₀, τ', hv₀, hu, hsz, hhv, h₀⟩ := hm
    exact ⟨u₀, τ', hv₀, hu, hsz, hhv, ih h₀⟩
  | borrowMut ℓ _ ih =>
    intro u hv hm; obtain ⟨u₀, hu, h₀⟩ := hm; exact ⟨u₀, hu, ih h₀⟩
  | loanShr ℓ _ ih =>
    intro u hv hm; obtain ⟨hs, h₀⟩ := hm; exact ⟨hs, ih h₀⟩

theorem rbl_ren_valContainsSymWithTy {ℓ₀ ℓ₁ : Loan} {v v_f w w' : Val}
    (h : RblRen ℓ₀ ℓ₁ v v_f w w') (σ : SymId) (τ : Ty) :
    valContainsSymWithTy w' σ τ = Bool.true →
      valContainsSymWithTy w σ τ = Bool.true ∨ valContainsSymWithTy v_f σ τ = Bool.true := by
  induction h with
  | refl => exact .inl
  | shr _ | res _ => intro hc; simp [valContainsSymWithTy] at hc
  | node => intro hc; exact .inr (by simpa [valContainsSymWithTy] using hc)
  | pair _ _ ih₀ ih₁ =>
    intro hc; simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
    rcases hc with hc | hc
    · rcases ih₀ hc with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases ih₁ hc with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro hc; simpa [valContainsSymWithTy] using ih (by simpa [valContainsSymWithTy] using hc)

/-- State-level relation: node replacement plus borrow renaming. -/
structure RblStRen (ℓ₀ ℓ₁ : Loan) (v v_f : Val) (Ωa Ωb : State) : Prop where
  env : ∀ id, rblOptRel ℓ₀ ℓ₁ v v_f (Ωa id) (Ωb id)
  abs : List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals)
    Ωa.abs Ωb.abs

theorem forall₂_rblRen_refl {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ (xs : List Val),
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (forall₂_rblRen_refl xs)

theorem forall₂_set_rblRen {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ {xs : List Val} {i : Nat} {a b : Val},
    xs[i]? = some a → RblRen ℓ₀ ℓ₁ v v_f a b → List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs (xs.set i b)
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, a, b, h, hr => by simp at h; subst h; exact .cons hr (forall₂_rblRen_refl xs)
  | x :: xs, i + 1, a, b, h, hr => .cons (.refl x) (forall₂_set_rblRen (by simpa using h) hr)

theorem rbl_forall₂_abs_refl {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ (As₀ : List RegionAbs),
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals) As₀ As₀
  | [] => .nil
  | _ :: As => .cons ⟨rfl, forall₂_rblRen_refl _⟩ (rbl_forall₂_abs_refl As)

theorem RblStRen.of_step {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hw : RblRen ℓ₀ ℓ₁ v v_f w w') (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) : RblStRen ℓ₀ ℓ₁ v v_f Ω Ω' := by
  cases hia : h.insideAbs
  · obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => ?_, ?_⟩
    · simp only [State.set_apply]; split
      · rename_i he; have : id' = id := by simpa using he
        subst this; rw [hget]; exact RblRen.of_update hw hvl hvu
      · exact rblOptRel_refl _ _ _ _ _
    · exact rbl_forall₂_abs_refl _
  · obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => rblOptRel_refl _ _ _ _ _, ?_⟩
    simp only [State.updateAbsVals]
    have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have hBid : B.absId = absId := by simpa using List.find?_some hfind
    refine rb_forall₂_map fun C hC => ?_
    by_cases hCid : C.absId = absId
    · have hCB : C = B := abs_eq_of_nodup_absId hnd hC hB (hCid.trans hBid.symm)
      subst hCB
      simp only [hCid, beq_self_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_set_rblRen hidx (RblRen.of_update hw hvl hvu)⟩
    · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_rblRen_refl _⟩

theorem rbl_forall₂_trans {ℓ₀ ℓ₁ : Loan} {v v_f : Val} (hne : ℓ₁ ≠ ℓ₀)
    (hvf : v_f.containsBorrowShrRes ℓ₀ = Bool.false) : ∀ {xs ys zs : List Val},
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs ys → List.Forall₂ (RbRen ℓ₀ ℓ₁) ys zs →
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ =>
    .cons (RblRen.trans_rbRen hne hvf h₁ h₂) (rbl_forall₂_trans hne hvf t₁ t₂)

theorem rblOptRel_trans_rb {ℓ₀ ℓ₁ : Loan} {v v_f : Val} (hne : ℓ₁ ≠ ℓ₀)
    (hvf : v_f.containsBorrowShrRes ℓ₀ = Bool.false) : ∀ {a b c : Option Val},
    rblOptRel ℓ₀ ℓ₁ v v_f a b → rbOptRel ℓ₀ ℓ₁ b c → rblOptRel ℓ₀ ℓ₁ v v_f a c
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h₁, h₂ => RblRen.trans_rbRen hne hvf h₁ h₂
  | none, some _, _, h, _ => h.elim
  | some _, none, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, some _, none, _, h => h.elim

theorem RblStRen.trans_rbStRen {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {Ωa Ωb Ωc : State} (hne : ℓ₁ ≠ ℓ₀)
    (hvf : v_f.containsBorrowShrRes ℓ₀ = Bool.false)
    (h₁ : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωb) (h₂ : RbStRen ℓ₀ ℓ₁ Ωb Ωc) : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωc := by
  refine ⟨fun id => rblOptRel_trans_rb hne hvf (h₁.env id) (h₂.env id), ?_⟩
  have key : ∀ {Aa Ab Ac : List RegionAbs},
        List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals) Aa Ab →
        List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ab Ac →
        List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals) Aa Ac := by
      intro Aa Ab Ac h h'
      induction h generalizing Ac with
      | nil => cases h'; exact .nil
      | cons hab _ ih =>
        cases h' with
        | cons hbc t => exact .cons ⟨hab.1.trans hbc.1, rbl_forall₂_trans hne hvf hab.2 hbc.2⟩ (ih t)
  exact key h₁.abs h₂.abs

theorem RblStRen.env_fwd {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {Ωa Ωb : State} (h : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωb)
    {id : Ident} {w : Val} (hg : Ωa id = some w) : ∃ w', Ωb id = some w' ∧ RblRen ℓ₀ ℓ₁ v v_f w w' := by
  have := h.env id; rw [hg] at this
  cases hb : Ωb id with
  | none => rw [hb] at this; exact this.elim
  | some w' => rw [hb] at this; exact ⟨w', rfl, this⟩

theorem RblStRen.env_bwd {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {Ωa Ωb : State} (h : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωb)
    {id : Ident} {w' : Val} (hg : Ωb id = some w') : ∃ w, Ωa id = some w ∧ RblRen ℓ₀ ℓ₁ v v_f w w' := by
  have := h.env id; rw [hg] at this
  cases ha : Ωa id with
  | none => rw [ha] at this; exact this.elim
  | some w => rw [ha] at this; exact ⟨w, rfl, this⟩

theorem rbl_forall₂_mem_left {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals) xs ys →
    ∀ B ∈ ys, ∃ A ∈ xs, A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals
  | [], [], .nil => fun _ h => nomatch h
  | A :: _, _ :: _, .cons h t => fun B hB => by
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact ⟨A, List.mem_cons_self .., h⟩
    · obtain ⟨A', hA', h'⟩ := rbl_forall₂_mem_left t B hB'; exact ⟨A', List.mem_cons_of_mem _ hA', h'⟩

theorem rbl_forall₂_mem_right {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals) xs ys →
    ∀ A ∈ xs, ∃ B ∈ ys, A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, B :: _, .cons h t => fun A hA => by
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ⟨B, List.mem_cons_self .., h⟩
    · obtain ⟨B', hB', h'⟩ := rbl_forall₂_mem_right t A hA'; exact ⟨B', List.mem_cons_of_mem _ hB', h'⟩

theorem rbl_forall₂_val_mem_left {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ {xs ys : List Val},
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs ys → ∀ y ∈ ys, ∃ x ∈ xs, RblRen ℓ₀ ℓ₁ v v_f x y
  | [], [], .nil => fun _ h => nomatch h
  | x :: _, _ :: _, .cons h t => fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨x', hx', h'⟩ := rbl_forall₂_val_mem_left t y hy'; exact ⟨x', List.mem_cons_of_mem _ hx', h'⟩

theorem rbl_forall₂_val_mem_right {ℓ₀ ℓ₁ : Loan} {v v_f : Val} : ∀ {xs ys : List Val},
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs ys → ∀ x ∈ xs, ∃ y ∈ ys, RblRen ℓ₀ ℓ₁ v v_f x y
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, y :: _, .cons h t => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y, List.mem_cons_self .., h⟩
    · obtain ⟨y', hy', h'⟩ := rbl_forall₂_val_mem_right t x hx'; exact ⟨y', List.mem_cons_of_mem _ hy', h'⟩

theorem rbl_forall₂_any_eq {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {P : Val → Bool}
    (hP : ∀ x y, RblRen ℓ₀ ℓ₁ v v_f x y → P y = P x) : ∀ {xs ys : List Val},
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs ys → ys.any P = xs.any P
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [hP _ _ h, rbl_forall₂_any_eq hP t]

theorem rbl_forall₂_listSumCnt {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {cnt : Val → Nat}
    (hc : ∀ x y, RblRen ℓ₀ ℓ₁ v v_f x y → cnt y = cnt x) : ∀ {xs ys : List Val},
    List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) xs ys → listSumCnt cnt ys = listSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    simp only [listSumCnt, List.map_cons, List.sum_cons] at *
    rw [hc _ _ h]; have := rbl_forall₂_listSumCnt hc t; simp only [listSumCnt] at this; omega

theorem rbl_absSumCnt_eq {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {cnt : Val → Nat}
    (hc : ∀ x y, RblRen ℓ₀ ℓ₁ v v_f x y → cnt y = cnt x) : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblRen ℓ₀ ℓ₁ v v_f) A.vals B.vals) xs ys →
    absSumCnt cnt ys = absSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [absSumCnt_cons, absSumCnt_cons, rbl_forall₂_listSumCnt hc h.2, rbl_absSumCnt_eq hc t]

theorem RblStRen.contains_iff {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {Ωa Ωb : State}
    (h : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωb) {P : Val → Bool} (hP : ∀ x y, RblRen ℓ₀ ℓ₁ v v_f x y → P y = P x) :
    ((∃ id w, Ωb id = some w ∧ P w = Bool.true) ∨ (∃ A ∈ Ωb.abs, A.vals.any P = Bool.true)) ↔
    ((∃ id w, Ωa id = some w ∧ P w = Bool.true) ∨ (∃ A ∈ Ωa.abs, A.vals.any P = Bool.true)) := by
  constructor
  · rintro (⟨id, w', hg, hp⟩ | ⟨B, hB, hp⟩)
    · obtain ⟨w, hga, hr⟩ := h.env_bwd hg; exact .inl ⟨id, w, hga, by rw [← hP _ _ hr]; exact hp⟩
    · obtain ⟨A, hA, _, hr⟩ := rbl_forall₂_mem_left h.abs B hB
      exact .inr ⟨A, hA, by rw [← rbl_forall₂_any_eq hP hr]; exact hp⟩
  · rintro (⟨id, w, hg, hp⟩ | ⟨A, hA, hp⟩)
    · obtain ⟨w', hgb, hr⟩ := h.env_fwd hg; exact .inl ⟨id, w', hgb, by rw [hP _ _ hr]; exact hp⟩
    · obtain ⟨B, hB, _, hr⟩ := rbl_forall₂_mem_right h.abs A hA
      exact .inr ⟨B, hB, by rw [rbl_forall₂_any_eq hP hr]; exact hp⟩

theorem RblStRen.atMostOne {ℓ₀ ℓ₁ : Loan} {v v_f : Val} {Ωa Ωb : State}
    (h : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωb) {cnt : Val → Nat} (hc : ∀ x y, RblRen ℓ₀ ℓ₁ v v_f x y → cnt y = cnt x)
    (ha : AtMostOneOf cnt Ωa) : AtMostOneOf cnt Ωb := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨fun id w hg => ?_, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => ?_, ?_, ?_⟩
  · obtain ⟨w₀, hga, hr⟩ := h.env_bwd hg; rw [hc _ _ hr]; exact h1 id w₀ hga
  · obtain ⟨u₁, hga₁, hr₁⟩ := h.env_bwd hg₁; obtain ⟨u₂, hga₂, hr₂⟩ := h.env_bwd hg₂
    rw [hc _ _ hr₂]; exact h2 id₁ id₂ u₁ u₂ hne hga₁ hga₂ (by rw [← hc _ _ hr₁]; exact hpos)
  · rw [rbl_absSumCnt_eq hc h.abs]; exact h3
  · rintro ⟨⟨id, w, hg, hpos⟩, habs⟩
    obtain ⟨w₀, hga, hr⟩ := h.env_bwd hg
    exact h4 ⟨⟨id, w₀, hga, by rw [← hc _ _ hr]; exact hpos⟩, by rw [← rbl_absSumCnt_eq hc h.abs]; exact habs⟩

theorem RblStRen.findSharedLoanVal? {ℓ₀ ℓ₁ : Loan} {Ω_s : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {Ωa Ωb : State}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hcore : v.allLoansShr = [])
    (h : RblStRen ℓ₀ ℓ₁ v v_f Ωa Ωb) {ℓ : Loan} (h0 : ℓ ≠ ℓ₀) (h1 : ℓ ≠ ℓ₁)
    (hua : AtMostOneOf (Val.countLoanShr ℓ) Ωa) :
    rblOptRel ℓ₀ ℓ₁ v v_f (Ωa.findSharedLoanVal? ℓ) (Ωb.findSharedLoanVal? ℓ) := by
  have hub := h.atMostOne (fun x y hr => (RblRen.props hpart hcore hr).2.2.2.2.1 ℓ h0 h1) hua
  have fwd : ∀ w, Ωa.findSharedLoanVal? ℓ = some w →
      ∃ w', Ωb.findSharedLoanVal? ℓ = some w' ∧ RblRen ℓ₀ ℓ₁ v v_f w w' := fun w hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hua).mp hf with ⟨id, z, hg, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
    · obtain ⟨z', hgb, hr⟩ := h.env_fwd hg
      have hrel := RblRen.findSharedLoan? hpart hcore hr ℓ h0 h1; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inl ⟨id, z', hgb, hz'⟩), hrel⟩
    · obtain ⟨B, hB, _, hvals⟩ := rbl_forall₂_mem_right h.abs A hA
      obtain ⟨z', hz'_mem, hr⟩ := rbl_forall₂_val_mem_right hvals z hz_mem
      have hrel := RblRen.findSharedLoan? hpart hcore hr ℓ h0 h1; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inr ⟨B, hB, z', hz'_mem, hz'⟩), hrel⟩
  have bwd : ∀ w', Ωb.findSharedLoanVal? ℓ = some w' → ∃ w, Ωa.findSharedLoanVal? ℓ = some w := fun w' hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hub).mp hf with ⟨id, z', hg, hz⟩ | ⟨B, hB, z', hz_mem, hz⟩
    · obtain ⟨z, hga, hr⟩ := h.env_bwd hg
      have hrel := RblRen.findSharedLoan? hpart hcore hr ℓ h0 h1; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inl ⟨id, z, hga, hzz⟩)⟩
    · obtain ⟨A, hA, _, hvals⟩ := rbl_forall₂_mem_left h.abs B hB
      obtain ⟨z, hz_mem', hr⟩ := rbl_forall₂_val_mem_left hvals z' hz_mem
      have hrel := RblRen.findSharedLoan? hpart hcore hr ℓ h0 h1; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inr ⟨A, hA, z, hz_mem', hzz⟩)⟩
  cases hfa : Ωa.findSharedLoanVal? ℓ with
  | none =>
    cases hfb : Ωb.findSharedLoanVal? ℓ with
    | none => trivial
    | some w' => obtain ⟨w, hw⟩ := bwd w' hfb; rw [hfa] at hw; cases hw
  | some w =>
    obtain ⟨w', hfb, hr⟩ := fwd w hfa
    rw [hfb]; exact hr

/-- Transport of `EvalVal` across a node replacement plus borrow renaming. -/
theorem rbl_evalVal_transport {Ω_l Ω_o : State} {ρ ρ' : HLLCEnv} {ℓ₀ ℓ₁ : Loan}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {hv_s : HLLC.Val}
    (hfind : ∀ ℓ w, Ω_l.findSharedLoanVal? ℓ = some w →
      ∃ w', RblRen ℓ₀ ℓ₁ v v_f w w' ∧ Ω_o.findSharedLoanVal? ℓ = some w')
    (hfind₀ : Ω_l.findSharedLoanVal? ℓ₀ = some v) (hfind₁ : Ω_o.findSharedLoanVal? ℓ₁ = some v_f)
    (hsrv : SharedReborrowVal Ω_l v v_k v_f splits) (hcore : v.allLoansShr = [])
    (hbound : RbBound ρ' v_f hv_s) (hev_v : EvalVal Ω_l ρ v (some hv_s))
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ∀ {z : Val} {hv? : Option HLLC.Val}, (∀ σ, z.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ) →
      EvalVal Ω_l ρ z hv? →
      (∀ z', RblRen ℓ₀ ℓ₁ v v_f z z' → EvalVal Ω_o ρ' z' hv?) ∧
      (∀ z_k z_f sp, SharedReborrowVal Ω_l z z_k z_f sp → z.allLoansShr = [] →
        ∀ hv, hv? = some hv → RbBound ρ' z_f hv → EvalVal Ω_o ρ' z_f (some hv)) := by
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ hv hhv hb => ?_⟩
    · cases hr; exact .lit l
    · cases hs with
      | lit => cases hhv; exact .lit l
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | sym σ' τ' =>
    have hnf : ¬ Ω_l.FreshSym σ' := hns σ' (by simp [Val.containsSym])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ hv hhv hb => ?_⟩
    · cases hr; rw [← hρ σ' hnf]; exact .sym σ' τ'
    · cases hs with
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | bot τ | loanMut _ τ | ignored τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ hv hhv hb => ?_⟩
    · cases hr; constructor
    · cases hhv
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    obtain ⟨ih0a, ih0b⟩ := ih₀ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    obtain ⟨ih1a, ih1b⟩ := ih₁ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs hc hv hhv hb => ?_⟩
    · cases hr with
      | refl => exact .pair (ih0a _ (.refl _)) (ih1a _ (.refl _))
      | pair r₀ r₁ => exact .pair (ih0a _ r₀) (ih1a _ r₁)
    · cases hs with
      | pair hs₀ hs₁ _ =>
        simp only [Val.allLoansShr, List.append_eq_nil_iff] at hc
        cases hb with
        | pair hb₀ hb₁ =>
          cases hv₀? with
          | none => simp [pairHLLCOpt] at hhv
          | some a =>
            cases hv₁? with
            | none => simp [pairHLLCOpt] at hhv
            | some b =>
              simp only [pairHLLCOpt, Option.some.injEq, HLLC.Val.pair.injEq] at hhv
              obtain ⟨rfl, rfl⟩ := hhv
              exact .pair (ih0b _ _ _ hs₀ hc.1 _ rfl hb₀) (ih1b _ _ _ hs₁ hc.2 _ rfl hb₁)
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | @left w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs hc hv hhv hb => ?_⟩
    · cases hr with
      | refl => exact .left τ (iha _ (.refl _))
      | left _ r => exact .left τ (iha _ r)
    · cases hs with
      | left _ hs₀ =>
        cases hb with
        | left _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq, HLLC.Val.inl.injEq] at hhv
            subst hhv
            exact .left τ (ihb _ _ _ hs₀ (by simpa [Val.allLoansShr] using hc) _ rfl hb₀)
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | @right w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs hc hv hhv hb => ?_⟩
    · cases hr with
      | refl => exact .right τ (iha _ (.refl _))
      | right _ r => exact .right τ (iha _ r)
    · cases hs with
      | right _ hs₀ =>
        cases hb with
        | right _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq, HLLC.Val.inr.injEq] at hhv
            subst hhv
            exact .right τ (ihb _ _ _ hs₀ (by simpa [Val.allLoansShr] using hc) _ rfl hb₀)
      | sym _ _ _ _ => cases hb with | sym hl => rw [← hl]; exact .sym _ _
  | @borrowMut ℓ' w hv? _ ih =>
    obtain ⟨iha, _⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ _ _ _ => ?_⟩
    · cases hr with
      | refl => exact .borrowMut ℓ' (iha _ (.refl _))
      | borrowMut _ r => exact .borrowMut ℓ' (iha _ r)
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @loanShr ℓ' w hv? hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp _ hc _ _ _ => ?_⟩
    · cases hr with
      | refl => exact .loanShr ℓ' (iha _ (.refl _))
      | loanShr _ r => exact .loanShr ℓ' (iha _ r)
      | node =>
        have hdet := EvalVal.det hew hev_v
        subst hdet
        exact .loanShr ℓ₁ (ihb _ _ _ hsrv hcore _ rfl hbound)
    · simp [Val.allLoansShr] at hc
  | @borrowShr ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', RblRen ℓ₀ ℓ₁ v v_f (.borrowShr ℓ' τ') z' → EvalVal Ω_o ρ' z' hv? := by
      intro z' hr
      cases hr with
      | refl =>
        obtain ⟨w', hr', hf'⟩ := hfind ℓ' w hf
        exact .borrowShr τ' hf' (iha _ hr')
      | shr _ =>
        rw [hfind₀] at hf; cases hf
        have hdet := EvalVal.det hew hev_v
        subst hdet
        exact .borrowShr τ' hfind₁ (ihb _ _ _ hsrv hcore _ rfl hbound)
    refine ⟨part1, fun z_k z_f sp hs _ hv hhv _ => ?_⟩
    cases hs with
    | borrowShr _ _ => rw [← hhv]; exact part1 _ (.refl _)
    | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @borrowRes ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs _ _ _ _ => ?_⟩
    · cases hr with
      | refl =>
        obtain ⟨w', hr', hf'⟩ := hfind ℓ' w hf
        exact .borrowRes τ' hf' (iha _ hr')
      | res _ =>
        rw [hfind₀] at hf; cases hf
        have hdet := EvalVal.det hew hev_v
        subst hdet
        exact .borrowRes τ' hfind₁ (ihb _ _ _ hsrv hcore _ rfl hbound)
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain

/-- Fraction accounting of the core shared-loan reborrow. -/
theorem rbl_core_total {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) {f_pool pool₃ fA T T' : FracMap}
    {p₀ r : ShrFrac} {c : Loan → Bool}
    (hp₀ : f_pool ℓ₀ = some p₀) (hc₀ : c ℓ₀ = Bool.false) (hc₁ : c ℓ₁ = Bool.false)
    (hfA : ∀ ℓ, fA ℓ = if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none)
    (hpool₃ : ∀ ℓ, pool₃ ℓ = if ℓ = ℓ₀ then some p₀.half else if ℓ = ℓ₁ then some p₀.half
      else if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ)
    (hacct : rbAcct ℓ₀ ℓ₁ T T') (hT₁ : T ℓ₁ = none)
    (hr : optQpAdd (some p₀.half) (T' ℓ₀) = some r) :
    (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → optQpAdd (pool₃ ℓ) (optQpAdd (T' ℓ) (optQpAdd (FracMap.single ℓ₁ r ℓ) (fA ℓ))) =
      optQpAdd (f_pool ℓ) (T ℓ)) ∧
    optQpAdd (pool₃ ℓ₁) (optQpAdd (T' ℓ₁) (optQpAdd (FracMap.single ℓ₁ r ℓ₁) (fA ℓ₁))) =
      optQpAdd (f_pool ℓ₀) (T ℓ₀) ∧
    optQpAdd (pool₃ ℓ₀) (optQpAdd (T' ℓ₀) (optQpAdd (FracMap.single ℓ₁ r ℓ₀) (fA ℓ₀))) = some r := by
  refine ⟨fun ℓ h0 h1 => ?_, ?_, ?_⟩
  · rw [hpool₃, hfA, hacct.1 ℓ h0 h1]
    simp only [h0, h1, ↓reduceIte, FracMap.single_apply, beq_iff_eq, optQpAdd_none_left]
    by_cases hcℓ : c ℓ = Bool.true
    · simp only [hcℓ, ↓reduceIte]
      apply srQv_inj; intro p
      have hh' := congrArg (fun x => srQv x p) (optQpAdd_half_self (f_pool ℓ))
      simp only [srQv_add] at hh' ⊢
      grind
    · simp only [hcℓ, Bool.false_eq_true, ↓reduceIte, optQpAdd_none_right]
  · rw [hpool₃, hfA, hc₁, hp₀]
    simp only [hne, ↓reduceIte, Bool.false_eq_true, FracMap.single_apply, beq_self_eq_true,
      optQpAdd_none_right]
    apply srQv_inj; intro p
    have hh := congrArg (fun x => srQv x p) (optQpAdd_half_self (some p₀))
    have h2 := congrArg (fun x => srQv x p) hacct.2
    have h3 := congrArg (fun x => srQv x p) hr
    rw [hT₁] at h2
    simp only [Option.map_some, srQv_add] at hh h2 h3 ⊢
    simp only [srQv_none] at h2 ⊢
    grind
  · rw [hpool₃, hfA, hc₀]
    simp only [↓reduceIte, Bool.false_eq_true, FracMap.single_apply, beq_iff_eq, Ne.symm hne,
      optQpAdd_none_right]
    exact hr

theorem RbStRen.atMostOne_bwd {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (h : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    {cnt : Val → Nat} (hc : ∀ x y, RbRen ℓ₀ ℓ₁ x y → cnt y = cnt x) (hb : AtMostOneOf cnt Ωb) :
    AtMostOneOf cnt Ωa := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨fun id w hg => ?_, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => ?_, ?_, ?_⟩
  · obtain ⟨w', hgb, hr⟩ := h.env_fwd hg; rw [← hc _ _ hr]; exact h1 id w' hgb
  · obtain ⟨u₁, hgb₁, hr₁⟩ := h.env_fwd hg₁; obtain ⟨u₂, hgb₂, hr₂⟩ := h.env_fwd hg₂
    rw [← hc _ _ hr₂]; exact h2 id₁ id₂ u₁ u₂ hne hgb₁ hgb₂ (by rw [hc _ _ hr₁]; exact hpos)
  · rw [← rb_absSumCnt_eq hc h.abs]; exact h3
  · rintro ⟨⟨id, w, hg, hpos⟩, habs⟩
    obtain ⟨w', hgb, hr⟩ := h.env_fwd hg
    exact h4 ⟨⟨id, w', hgb, by rw [hc _ _ hr]; exact hpos⟩, by rw [rb_absSumCnt_eq hc h.abs]; exact habs⟩

theorem rb_atMostOne_of_pushAbs {cnt : Val → Nat} {Ω : State} {A : RegionAbs}
    (h : AtMostOneOf cnt (Ω.pushAbs A)) : AtMostOneOf cnt Ω := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hle : absSumCnt cnt Ω.abs ≤ absSumCnt cnt (Ω.pushAbs A).abs := by
    simp only [State.pushAbs, absSumCnt_append]; omega
  exact ⟨fun id w hg => h1 id w hg, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => h2 id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos,
    Nat.le_trans hle h3, fun ⟨he, ha⟩ => h4 ⟨he, Nat.le_trans ha hle⟩⟩

theorem rb_cls_of_find {Ω : State} {ℓ : Loan} {w : Val} (hf : Ω.findSharedLoanVal? ℓ = some w) :
    Ω.containsLoanShr ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := List.exists_of_findSome?_eq_some h₁
    have hget := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem
    exact .inl ⟨id, z, hget, val_containsLoanShr_of_findSharedLoan? hfz⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨z, hmemz, hfz⟩ := List.exists_of_findSome?_eq_some hfA
    exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨z, hmemz, val_containsLoanShr_of_findSharedLoan? hfz⟩⟩

theorem rb_foldAbs_of_ids {F : AbsId → FracMap} : ∀ {abs₁ abs₂ : List RegionAbs},
    abs₁.map RegionAbs.absId = abs₂.map RegionAbs.absId → foldAbsFrac abs₁ F = foldAbsFrac abs₂ F
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | A :: as₁, B :: as₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [foldAbsFrac_cons, foldAbsFrac_cons, h.1, rb_foldAbs_of_ids h.2]

/-- `ReorgWF` of the core shared-loan reborrow target state. -/
theorem rbl_core_wf {Ω_l Ω₂ : State} {ρ ρ' : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_fresh : Val} {absId : AbsId} {regions : List RegionVar} {k_r k_l : HLLC.Expr} {hv_s : HLLC.Val}
    (hwf : ReorgWF Ω_l ρ)
    (hrel : StateRelHLLC Ω_l (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) k_r k_l)
    (hst : RblStRen ℓ₀ ℓ₁ v v_fresh Ω_l Ω₂)
    (hpart : SharedReborrowVal Ω_l v v v_fresh []) (hcore : v.allLoansShr = [])
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalVal Ω_l ρ v (some hv_s)) (hbound : RbBound ρ' v_fresh hv_s)
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) ρ' := by
  have hsymv : ∀ σ' τ', valContainsSymWithTy v σ' τ' = Bool.true →
      ∃ hv, ρ.lookup? (symVar σ') = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ') := fun σ' τ' h =>
    hwf.symWT σ' τ' (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using h))
  have hfc := rb_symWT_fresh hpart hcore hsymv hev_v hbound
  refine reorgWF_of_stateRel hwf hrel (fun σ τ hc => ?_) ⟨fun _ _ _ => rfl, fun B hB w hw => ?_⟩
  · rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, w, hw, hws⟩
    · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
      rcases rbl_ren_valContainsSymWithTy hr σ τ hw with hw₀ | hwf'
      · have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (.inl ⟨id, w₀, hg₀, containsSym_of_valContainsSymWithTy hw₀⟩)
        rw [hρ σ hnf]; exact hwf.symWT σ τ (.inl ⟨id, w₀, hg₀, hw₀⟩)
      · exact hfc σ τ hwf'
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | hB
      · obtain ⟨B₀, hB₀, _, hvals⟩ := rbl_forall₂_mem_left hst.abs B hB
        obtain ⟨w₀, hw₀, hr⟩ := rbl_forall₂_val_mem_left hvals w hw
        rcases rbl_ren_valContainsSymWithTy hr σ τ hws with hws₀ | hwf'
        · have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
            hf (.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨w₀, hw₀, containsSym_of_valContainsSymWithTy hws₀⟩⟩)
          rw [hρ σ hnf]; exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w₀, hw₀, hws₀⟩)
        · exact hfc σ τ hwf'
      · subst B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp [valContainsSymWithTy] at hws
        · have hws' : valContainsSymWithTy v σ τ = Bool.true := by simpa [valContainsSymWithTy] using hws
          have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
            hf (EnvState.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hws'))
          rw [hρ σ hnf]; exact hsymv σ τ hws'
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | hB
    · obtain ⟨B₀, hB₀, _, hvals⟩ := rbl_forall₂_mem_left hst.abs B hB
      obtain ⟨w₀, hw₀, hr⟩ := rbl_forall₂_val_mem_left hvals w hw
      rw [(RblRen.props hpart hcore hr).2.2.2.2.2.1]; exact hwf.noNestedRef.2 B₀ hB₀ w₀ hw₀
    · subst B
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (rb_srv_core_props_v hpart hcore).2.2.1

/-- Core case (`v.allLoansShr = []`) of `Le-Reborrow-SharedLoan` under Option A: the loan node
    `loan^s ℓ₀ v` becomes `loan^s ℓ₁ v_fresh` (with `ℓ₁` interpreted like `ℓ₀`), borrows of `ℓ₀` may be
    renamed to `ℓ₁`, and a fresh abstraction `{borrow^s ℓ₁, loan^s ℓ₀ v}` keeps the original loan. -/
theorem stateRel_reborrowSharedLoan_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {ρ : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {k_r e_v : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁) (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (he : HoleOrValToExprHLLC Ω_l h_loan v e_v)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) (hcore : v.allLoansShr = []) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  have hrel := StateRelHLLC.reborrowSharedLoan (k_r := .val (.lit .unit)) (regions := regions)
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits
    hneSplits hnodupSplits hrewSplits
  obtain ⟨hk, hs⟩ := rb_srv_core hpart hcore
  subst v_keep; subst splits
  have hΩ3 : Ω₂ = Ω₃ := by cases hrewSplits; rfl
  subst Ω₃
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ₀) hlook
    (hwf.wf.allUniqueAbs.uniqueAbsIn h_loan)
  have hcs₀ : Ω_l.containsLoanShr ℓ₀ := rb_cls_of_find hfind_v
  have hfr : ∀ ℓ, Ω_l.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfreshLoan (he ▸ h)
  have hne : ℓ₁ ≠ ℓ₀ := fun he => hfr ℓ₀ (State.containsLoan_of_containsLoanShr hcs₀) he.symm
  have hno₁ : v.containsBorrowShrRes ℓ₁ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (containsLoan_of_findSharedLoanVal? hfind_v
        (.inr (rb_containsLoan_of_cbr hc))))
  have hns_v : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
    hf (EnvState.containsSym_of_findSharedLoanVal? hfind_v hc)
  obtain ⟨hpf1, hpf2, hpf3, hpf4, -, hpf6, -, hpf8, hpf9⟩ := rb_srv_core_props hpart hcore
  obtain ⟨hpv8, hpv9, -, hpv_lm⟩ := rb_srv_core_props_v hpart hcore
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
    %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  obtain ⟨p₀, hp₀⟩ := optFracIsPos_iff.mp (hpool_res ℓ₀ hcs₀)
  have htot₀ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ₀).isSome = Bool.true := by
    rw [FracMap.add_apply, hp₀]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₀ <;> rfl
  obtain ⟨⟨u_pl, hv_s⟩, hS₀⟩ := Option.isSome_iff_exists.mp (hS ℓ₀ htot₀)
  have hqt₀ : qTargets ℓ₀ = none := by
    cases hq : qTargets ℓ₀ with
    | none => rfl
    | some q => exact absurd hcs₀ (hqt ℓ₀ q hq).2.1
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ₀ u_pl hv_s hqt₀ hS₀
  have hev_v : EvalVal Ω_l ρ v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  obtain ⟨u₁, hv₁, hS₁, hns_u, hm_v⟩ := hval ℓ₀ v hfind_v
  have hS₁' := hS₁.symm.trans hS₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hS₁'
  obtain ⟨e1, e2⟩ := hS₁'
  subst u₁; subst hv₁
  have hnoself : v.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₀
    · rfl
    · exact (rb_evalVal_noSelf hfind_v hc hev_v hc).elim
  have hvf₀ : v_fresh.containsBorrowShrRes ℓ₀ = Bool.false := by rw [hpf3]; exact hnoself
  icases (freshSharedBorrow_wp_prep (E := E) (prog := prog_hllc) hlook he hev_v hS₀) $$ Henv with
    ⟨Henv, %Hwp_ev⟩
  let clo : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
  let ρ' : HLLCEnv := (bindValSymsEnv v_fresh hv_s ρ).set (backVar absId) clo
  have hfresh_vf := rb_srv_fresh_syms hpart
  have hρ_sym : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ hnf => by
    simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
    refine lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ' hσ' heq => hnf ?_
    rw [symVar_inj.mp heq]; exact hfresh_vf σ' (rb_mem_allSyms_iff.mp hσ')
  have hbound : RbBound ρ' v_fresh hv_s :=
    (rb_bound_bind hpart hcore hev_v ρ).mono fun σ _ => by
      simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
  have hnoTmp' : ρ'.NoTmpVars :=
    HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsEnv _ _ hnoTmp) (backVar_ne_tmpVar absId) clo
  have hwp_eq : HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
      (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ =
      HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
    rw [wp_substMany_bindValSyms Hwp_ev (rb_srv_valLiveAgree_fresh hpart hev_v)
      (fun σ hσ => rb_holeOrVal_hasVar_freshSym hlook he (hfresh_vf σ (rb_mem_allSyms_iff.mp hσ)) hns_v) Φ]
    exact wp_substMany_letIn_val _ _ _ _ Φ
  ihave Hwp' : HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ $$ [Hwp]
  · rw [← hwp_eq]; iexact Hwp
  have hnb_env : ∀ id w, Iris.Std.PartialMap.get? (M := StateF) Ω_l.env id = some w →
      w.containsBorrowShrRes ℓ₁ = Bool.false := fun id w hg => by
    cases hc : w.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (.inl ⟨id, w, hg, rb_containsLoan_of_cbr hc⟩))
  have hnb_abs : ∀ B ∈ Ω_l.abs, B.containsBorrowShrRes ℓ₁ = Bool.false := fun B hB => by
    cases hc : B.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (.inr ⟨B, hB, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩))
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ₁) hnb_env) $$ Henv with ⟨Henv, %hTe⟩
  icases (bigSepL_OwnAbsEntry_frac_none (ℓ := ℓ₁) hnb_abs) $$ Habs with ⟨Habs, %hTa⟩
  have hT₁ : FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₁ = none := by
    rw [FracMap.add_apply, hTe, hTa]; rfl
  let L' : Loan → LLBC.Loan := fun ℓ => if ℓ = ℓ₁ then L ℓ₀ else L ℓ
  let S' : ShrCtx := S.put ℓ₁ (S ℓ₀)
  have hL'_ne : ∀ ℓ, ℓ ≠ ℓ₁ → L' ℓ = L ℓ := fun ℓ h => by simp [L', h]
  have hL'₁ : L' ℓ₁ = L' ℓ₀ := by simp [L']
  have hS'_ne : ∀ ℓ, ℓ ≠ ℓ₁ → S' ℓ = S ℓ := fun ℓ h => ShrCtx.put_ne S (S ℓ₀) h
  have hS'₁ : S' ℓ₁ = S' ℓ₀ := by rw [hS'_ne ℓ₀ hne.symm]; exact ShrCtx.put_self S ℓ₁ (S ℓ₀)
  have hS'₀ : S' ℓ₀ = some (u_pl, hv_s) := by rw [hS'_ne ℓ₀ hne.symm]; exact hS₀
  have hidρ : ∀ id, ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := fun id => by
    simp only [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar id absId, ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ _ => identToHLLC_ne_symVar id σ
  have hback : ∀ B ∈ Ω_l.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B hB => by
    have hne' : backVar B.absId ≠ backVar absId := fun h => hfreshAbs ⟨B, hB, backVar_inj.mp h⟩
    simp only [ρ', HLLCEnv.lookup?_set, hne', ↓reduceIte]
    exact HLLCEnv.lookup?_bindValSymsEnv_backVar _ _ _ _
  ihave Henv' : ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) L' S' ρ' uMap bMap fracsEnv loanFracsEnv id w)
    $$ [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_l.env) fun {id w} hget =>
      (OwnIdEntry.congr_env (fun _ => hidρ id)
        fun σ hc => (hρ_sym σ fun hf => hf (.inl ⟨id, w, hget, hc⟩)).symm).trans
      ((OwnIdEntry.congr_loanMap fun ℓ hc => hL'_ne ℓ (hfr ℓ (.inl ⟨id, w, hget, hc⟩))).trans
      (OwnIdEntry.congr_shrCtx fun ℓ hc => hS'_ne ℓ (hfr ℓ (.inl ⟨id, w, hget, hc⟩))))) $$ Henv
  ihave Habs' : OwnAbsList (GF := GF) E prog_hllc L' S' ρ' fracsReq fracsOut Ω_l.abs $$ [Habs]
  · iapply ((OwnAbsList.congr_env hback).trans ((OwnAbsList.congr_loanMap fun B hB ℓ hc =>
      hL'_ne ℓ (hfr ℓ (.inr ⟨B, hB, hc⟩))).trans (OwnAbsList.congr_shrCtx fun B hB ℓ hc =>
      hS'_ne ℓ (hfr ℓ (.inr ⟨B, hB, hc⟩))))) $$ Habs
  icases (rbl_node_update (E := E) (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap) (FE := fracsEnv)
      (LE := loanFracsEnv) (FR := fracsReq) (FO := fracsOut) hne hL'₁ hS'₁ hpart hcore hbound hS'₀ hlook hupd hnd
      hfreshLoan hnoLoanShr) $$ [Henv' Habs'] with ⟨%LE₁, %FR₁, ⟨%hids₁, %hNE, %hNA⟩, Henv₁, Habs₁⟩
  · isplitl [Henv']
    · iexact Henv'
    · iexact Habs'
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by rw [hids₁]; exact hnd
  icases (rb_rewrite_steps (GF := GF) (E := E) (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (LE := LE₁) (FR := FR₁) hne hL'₁ hS'₁ hrew fracsEnv fracsOut hnd₁) $$ [Henv₁ Habs₁] with
    ⟨%FE', %FO', ⟨%hids₂, %hacct⟩, Henv₂, Habs₂⟩
  · isplitl [Henv₁]
    · iexact Henv₁
    · iexact Habs₁
  rw [rb_update_foldEnv hlook hupd fracsEnv, rb_foldAbs_of_ids hids₁] at hacct
  have hp₀_half : p₀.toShrFrac.half = p₀.half.toShrFrac := Subtype.ext rfl
  let fA : FracMap := fun ℓ => if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none
  let pool₃ : FracMap := fun ℓ => if ℓ = ℓ₀ then some p₀.toShrFrac.half else if ℓ = ℓ₁ then some p₀.toShrFrac.half
    else if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ
  icases (rb_pool_prep (GF := GF) (L' := L') (S' := S') (fA := fA) (pool₃ := pool₃)
      (c := fun ℓ => v.containsBorrowShrRes ℓ) hne hls hcov hp₀ hnoself hno₁ hL'_ne hL'₁ hS'_ne hS'₁
      (fun _ => rfl) (fun _ => rfl)) $$ Hpool with ⟨⟨%ls₃, ⟨%hls₃, %hcov₃⟩, Hpool₃⟩, HfA⟩
  obtain ⟨r, hr⟩ : ∃ r, optQpAdd (some p₀.toShrFrac.half)
      (FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ₀) = some r := by
    cases FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ₀ with
    | none => exact ⟨_, rfl⟩
    | some _ => exact ⟨_, rfl⟩
  have hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    refine hcov ℓ ?_
    simp only [fA] at h; split at h
    · simpa using h
    · cases h
  have hpool_b : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → (f_pool ℓ).isSome = Bool.true :=
    fun ℓ h => (hpool_res ℓ (hwf.sharedLoansBorrowsHaveLoan ℓ₀ v ℓ hfind_v h)).isSome
  have hcbrA : ∀ ℓ, (FracMap.add (FracMap.single ℓ₁ r) fA ℓ).isSome =
      RegionAbs.containsBorrowShrRes ℓ { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] } := fun ℓ => by
    rw [FracMap.isSome_add]
    by_cases h1 : ℓ = ℓ₁
    · subst h1; simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
    · have hb : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne h1
      cases hc : v.containsBorrowShrRes ℓ
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, fA, hb, hc]
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, fA, hb, hc, hpool_b ℓ hc]
  have hmutA : regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] } = [] := by
    simp [regionAbsLoanMutTys, activeLoanMutTys, hpv8]
  have hborA : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] } = [] := by
    simp [regionAbsBorrowMutTys, activeBorrowMutTys, hpv9]
  ihave HA := (rb_newAbs_entry (ℓ₀ := ℓ₁) (ℓ₁ := ℓ₀) (E := E) (prog_hllc := prog_hllc) (ρ := ρ')
      (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] })
      (r := r) hL'₁.symm hS'₁.symm (by simp [ρ', clo, HLLCEnv.lookup?_set]) hls hcovA
      (by simp [RegionAbs.containsLoanShr, Val.containsLoanShr]) hcbrA hmutA hborA
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact valHasNoLoanShr_of_forall_not_containsLoanShr hpf2)) $$ HfA
  have hst₁₂ : RbStRen ℓ₀ ℓ₁ Ω₁ Ω₂ := RbStRen.of_rewrite hrew hnd₁
  have hst : RblStRen ℓ₀ ℓ₁ v v_fresh Ω_l Ω₂ :=
    (RblStRen.of_step .node hlook hupd hnd).trans_rbStRen hne hvf₀ hst₁₂
  have hne_abs : ∀ B ∈ Ω₂.abs, B.absId ≠ absId := fun B hB he => by
    have hm : B.absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map_of_mem hB
    rw [hids₂, hids₁] at hm
    obtain ⟨B₀, hB₀, hB₀id⟩ := List.mem_map.mp hm
    exact hfreshAbs ⟨B₀, hB₀, hB₀id.trans he⟩
  let FR'' : AbsId → FracMap := fun a => if a == absId then FracMap.single ℓ₀ r else FR₁ a
  let FO'' : AbsId → FracMap := fun a => if a == absId then FracMap.add (FracMap.single ℓ₁ r) fA else FO' a
  have hfold := rb_core_fold (Ω₂ := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) (FE' := FE') (FO' := FO') (FO'' := FO'') (pool₃ := pool₃)
    (fNew := FracMap.add (FracMap.single ℓ₁ r) fA) (fun B hB => by simp [FO'', hne_abs B hB]) (by simp [FO''])
  obtain ⟨htot, htot₁, htot₀⟩ := rbl_core_total (f_pool := f_pool) (pool₃ := pool₃) (fA := fA)
    (c := fun ℓ => v.containsBorrowShrRes ℓ) hne hp₀ hnoself hno₁ (fun _ => rfl) (fun _ => rfl) hacct hT₁ hr
  have htot' : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).env FE') (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).abs FO'')) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ :=
    fun ℓ h0 h1 => by rw [hfold ℓ]; exact htot ℓ h0 h1
  have htot₁' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).env FE') (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).abs FO'')) ℓ₁ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ₀ := by
    rw [hfold ℓ₁]; exact htot₁
  have htot₀' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).env FE') (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).abs FO'')) ℓ₀ = some r := by
    rw [hfold ℓ₀]; exact htot₀
  have hwf' := rbl_core_wf (regions := regions) hwf hrel hst hpart hcore hlook hev_v hbound hρ_sym
  have hu₂ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₂ := fun ℓ => rb_atMostOne_of_pushAbs (hwf'.uniqueLoanShr ℓ)
  have hu₁ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := fun ℓ =>
    hst₁₂.atMostOne_bwd (fun x y hr => RbRen.countLoanShr hr ℓ) (hu₂ ℓ)
  have hcls₂₀ : ¬ Ω₂.containsLoanShr ℓ₀ := fun h => hnoLoanShr
    ((hst₁₂.contains_iff (P := fun w => w.containsLoanShr ℓ₀) (fun x y hr => (RbRen.props hr).1 ℓ₀)).mp h)
  have hf2₀ : Ω₂.findSharedLoanVal? ℓ₀ = none := by
    cases hf : Ω₂.findSharedLoanVal? ℓ₀ with
    | none => rfl
    | some w => exact absurd (rb_cls_of_find hf) hcls₂₀
  have fo₀ : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).findSharedLoanVal? ℓ₀ = some v :=
    rb_find_pushAbs_some hf2₀ (by simp only [List.findSome?_cons, Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte])
  have hf1₁ : Ω₁.findSharedLoanVal? ℓ₁ = some v_fresh :=
    State.findSharedLoanVal?_of_lookup_loanShr (hu₁ ℓ₁) (State.lookup_of_update hupd)
      (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
  have hf2₁ : Ω₂.findSharedLoanVal? ℓ₁ = some v_fresh := by
    have hrel₁ := hst₁₂.findSharedLoanVal? (hu₁ ℓ₁)
    rw [hf1₁] at hrel₁
    cases hf : Ω₂.findSharedLoanVal? ℓ₁ with
    | none => rw [hf] at hrel₁; exact hrel₁.elim
    | some w => rw [hf] at hrel₁; rw [rb_rbRen_eq_of_noBor hrel₁ hvf₀]
  have fo₁ : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).findSharedLoanVal? ℓ₁ = some v_fresh := by
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne), rb_findSharedLoan?_none (hpf2 ℓ₁)])]
    exact hf2₁
  have fo_o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      rblOptRel ℓ₀ ℓ₁ v v_fresh (Ω_l.findSharedLoanVal? ℓ) ((Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).findSharedLoanVal? ℓ) := fun ℓ h0 h1 => by
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), rb_findSharedLoan?_none (hpf2 ℓ)])]
    exact RblStRen.findSharedLoanVal? hpart hcore hst h0 h1 (hwf.uniqueLoanShr ℓ)
  have hfind_tr : ∀ ℓ w, Ω_l.findSharedLoanVal? ℓ = some w →
      ∃ w', RblRen ℓ₀ ℓ₁ v v_fresh w w' ∧ (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).findSharedLoanVal? ℓ = some w' := fun ℓ w hf => by
    by_cases h0 : ℓ = ℓ₀
    · subst ℓ
      have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
      subst w; exact ⟨v, .refl _, fo₀⟩
    · have h1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_findSharedLoanVal? hf (.inl rfl))
      have hrelf := fo_o ℓ h0 h1
      rw [hf] at hrelf
      cases hfo : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).findSharedLoanVal? ℓ with
      | none => rw [hfo] at hrelf; exact hrelf.elim
      | some w' => rw [hfo] at hrelf; exact ⟨w', hrelf, rfl⟩
  have hcls_iff : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → ((Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ) :=
    fun ℓ h0 h1 => by
      have e1 := rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) (P := fun w => w.containsLoanShr ℓ)
      have e2 := hst.contains_iff (P := fun w => w.containsLoanShr ℓ)
        (fun x y hr => (RblRen.props hpart hcore hr).1 ℓ h0 h1)
      constructor
      · intro h
        rcases e1.mp h with h' | h'
        · exact e2.mp h'
        · simp [Val.containsLoanShr, beq_false_of_ne h0, hpf2 ℓ] at h'
      · intro h; exact e1.mpr (.inl (e2.mpr h))
  have hclm : ∀ ℓ, (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := fun ℓ h => by
    rcases (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) (P := fun w => w.containsLoanMut ℓ)).mp h with h' | h'
    · exact (hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
        (fun x y hr => (RblRen.props hpart hcore hr).2.1 ℓ)).mp h'
    · simp [Val.containsLoanMut, hpv_lm ℓ] at h'
  have hcbr : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → Ω_l.containsBorrowShrRes ℓ →
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).containsBorrowShrRes ℓ := fun ℓ h0 h1 h =>
    (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) (P := fun w => w.containsBorrowShrRes ℓ)).mpr
      (.inl ((hst.contains_iff (P := fun w => w.containsBorrowShrRes ℓ)
        (fun x y hr => (RblRen.props hpart hcore hr).2.2.1 ℓ h0 h1)).mpr h))
  have hcl : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → Ω_l.containsLoan ℓ → (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }).containsLoan ℓ := fun ℓ h0 h1 h =>
    (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v] }) (P := fun w => w.containsLoan ℓ)).mpr
      (.inl ((hst.contains_iff (P := fun w => w.containsLoan ℓ)
        (fun x y hr => (RblRen.props hpart hcore hr).2.2.2.1 ℓ h0 h1)).mpr h))
  have hv_loans : ∀ ℓ, v.containsLoan ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    rw [he, hpf6, hno₁] at hc; cases hc
  imodintro
  iexists ρ'
  isplitl []
  · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L', S', uMap, FE', LE₁, FR'', FO'', pool₃, ls₃
    isplitl []
    · ipureintro
      refine ⟨hnoTmp', ?_, hls₃, hcov₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [State.pushAbs]
        rw [List.map_append, List.map_singleton, List.nodup_append, hids₂, hids₁]
        refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
        exact hfreshAbs ⟨B, hB, heq⟩
      · intro ℓ h
        by_cases h0 : ℓ = ℓ₀
        · simp only [pool₃, h0, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
        · by_cases h1 : ℓ = ℓ₁
          · subst h1; simp only [pool₃, hne, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
          · have hs := hpool_res ℓ ((hcls_iff ℓ h0 h1).mp h)
            simp only [pool₃, h0, h1, ↓reduceIte]
            split
            · exact optFracIsPos_map_half hs
            · exact hs
      · intro ℓ hex
        obtain ⟨id, w, hg, hc⟩ := hex
        obtain ⟨w₀, hg₀, hr⟩ := hst₁₂.env_bwd (show Ω₂ id = some w from hg)
        have hc₀ : w₀.containsLoanShr ℓ = Bool.true := by rw [← (RbRen.props hr).1 ℓ]; exact hc
        have hℓ0 : ℓ ≠ ℓ₀ := by rintro rfl; exact hnoLoanShr (.inl ⟨id, w₀, hg₀, hc₀⟩)
        dsimp only [State.pushAbs]
        rw [rb_rewrite_foldEnv hrew LE₁]
        rcases hNE ℓ ⟨id, w₀, hg₀, hc₀⟩ with ⟨hℓ1, hexl, hfe⟩ | ⟨rfl, hexl, hfe⟩
        · rw [hfe, ← hshr_e ℓ hexl, ← htot' ℓ hℓ0 hℓ1]; rfl
        · rw [hfe, ← hshr_e ℓ₀ hexl, ← htot₁']; rfl
      · intro ℓ B hB hc
        dsimp only [State.pushAbs] at hB
        rcases List.mem_append.mp hB with hB | hB
        · obtain ⟨B₁, hB₁, hid₁, hvals⟩ := rb_forall₂_mem_left hst₁₂.abs B hB
          have hc₁ : B₁.containsLoanShr ℓ = Bool.true :=
            (rb_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (RbRen.props hr).1 ℓ) hvals).symm.trans hc
          have hℓ0 : ℓ ≠ ℓ₀ := by rintro rfl; exact hnoLoanShr (.inr ⟨B₁, hB₁, hc₁⟩)
          simp only [FR'', beq_false_of_ne (hne_abs B hB), Bool.false_eq_true, ↓reduceIte]
          rw [← hid₁]
          obtain ⟨B₀, hB₀, hid₀, hcase⟩ := hNA B₁ hB₁ ℓ hc₁
          rcases hcase with ⟨hℓ1, hc₀, hfr₀⟩ | ⟨rfl, hc₀, hfr₀⟩
          · rw [hfr₀, htot' ℓ hℓ0 hℓ1]; exact hshr_a ℓ B₀ hB₀ hc₀
          · rw [hfr₀, htot₁']; exact hshr_a ℓ₀ B₀ hB₀ hc₀
        · rw [List.mem_singleton] at hB; subst B
          have hℓ : ℓ = ℓ₀ := by simpa [RegionAbs.containsLoanShr, Val.containsLoanShr, hpf2] using hc
          subst ℓ
          simp only [FR'', beq_self_eq_true, ↓reduceIte, FracMap.single_apply]
          rw [htot₀']; exact optQpLe_refl _
      · intro ℓ q hq
        obtain ⟨hcb, hncs, hft⟩ := hqt ℓ q hq
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_containsBorrowShrRes_state hcb)
        exact ⟨hcbr ℓ hℓ0 hℓ1 hcb, fun h => hncs ((hcls_iff ℓ hℓ0 hℓ1).mp h), by rw [htot' ℓ hℓ0 hℓ1]; exact hft⟩
      · intro ℓ hs
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ; rw [hS'₁, hS'₀]; rfl
        · rw [hS'_ne ℓ hℓ1]
          by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ; rw [hS₀]; rfl
          · exact hS ℓ (by rw [← htot' ℓ hℓ0 hℓ1]; exact hs)
      · intro ℓ v_shr hf
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [fo₁] at hf
          have hvv : v_shr = v_fresh := (Option.some.inj hf).symm
          subst v_shr
          refine ⟨u_pl, hv_s, by rw [hS'₁, hS'₀], hns_u, ?_⟩
          refine rb_valMatches_coarse hpart hcore (fun ℓ' hc => ?_) hm_v hbound
          have hℓ' : ℓ' ≠ ℓ₁ := fun he => by rw [he, hno₁] at hc; cases hc
          exact ⟨hL'_ne ℓ' hℓ', hS'_ne ℓ' hℓ'⟩
        · by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            rw [fo₀] at hf
            have hvv : v_shr = v := (Option.some.inj hf).symm
            subst v_shr
            refine ⟨u_pl, hv_s, hS'₀, hns_u, ?_⟩
            exact ValMatchesLLBC.congr_env (fun σ hc => (hρ_sym σ (hns_v σ hc)).symm)
              (ValMatchesLLBC.congr_shrCtx (fun ℓ' hc => (hS'_ne ℓ' (hv_loans ℓ' hc)).symm)
              (ValMatchesLLBC.congr_loanMap (fun ℓ' hc => (hL'_ne ℓ' (hv_loans ℓ' hc)).symm) hm_v))
          · have hrelf := fo_o ℓ hℓ0 hℓ1
            rw [hf] at hrelf
            cases hfl : Ω_l.findSharedLoanVal? ℓ with
            | none => rw [hfl] at hrelf; exact hrelf.elim
            | some w =>
              rw [hfl] at hrelf
              obtain ⟨u, hv, hSℓ, hnsu, hmw⟩ := hval ℓ w hfl
              refine ⟨u, hv, by rw [hS'_ne ℓ hℓ1]; exact hSℓ, hnsu, ?_⟩
              have hm1 : ValMatchesLLBC L' S' ρ' w u hv :=
                ValMatchesLLBC.congr_env (fun σ hc => (hρ_sym σ (not_freshSym_of_findSharedLoanVal? hfl hc)).symm)
                  (ValMatchesLLBC.congr_shrCtx (fun ℓ' hc =>
                    (hS'_ne ℓ' (hfr ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc)))).symm)
                  (ValMatchesLLBC.congr_loanMap (fun ℓ' hc =>
                    (hL'_ne ℓ' (hfr ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc)))).symm) hmw))
              exact RblRen.valMatchesLLBC hpart hcore hL'₁ hS'₁ hS'₀ hbound hrelf hm1
      · intro ℓ u hv hq hSℓ
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [hS'₁, hS'₀] at hSℓ
          simp only [Option.some.injEq, Prod.mk.injEq] at hSℓ
          obtain ⟨-, rfl⟩ := hSℓ
          exact ⟨v_fresh, fo₁, (rbl_evalVal_transport hfind_tr hfind_v fo₁ hpart hcore hbound hev_v hρ_sym hns_v
            hev_v).2 v v_fresh [] hpart hcore hv_s rfl hbound⟩
        · rw [hS'_ne ℓ hℓ1] at hSℓ
          obtain ⟨w, hfw', hew⟩ := hagree ℓ u hv hq hSℓ
          obtain ⟨w', hr', hfo⟩ := hfind_tr ℓ w hfw'
          exact ⟨w', hfo, (rbl_evalVal_transport hfind_tr hfind_v fo₁ hpart hcore hbound hev_v hρ_sym
            (fun σ hc hf => hf (EnvState.containsSym_of_findSharedLoanVal? hfw' hc)) hew).1 w' hr'⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl₀, hncs, hncm, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl₀
        exact ⟨hcl ℓ hℓ0 hℓ1 hcl₀, fun h => hncs ((hcls_iff ℓ hℓ0 hℓ1).mp h), fun h => hncm (hclm ℓ h),
          by rw [hL'_ne ℓ hℓ1]; exact hLeq⟩
      · intro ℓ us hSe
        obtain ⟨hqs, hSeq⟩ := hS_ext ℓ us hSe
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hqs
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_containsBorrowShrRes_state (hqt ℓ q hq).1)
        exact ⟨hqs, by rw [hS'_ne ℓ hℓ1]; exact hSeq⟩
    isplitl []; · iexact Hinv
    isplitl [Henv₂]
    · dsimp only [State.pushAbs]; iexact Henv₂
    isplitl [Habs₂ HA]
    · dsimp only [State.pushAbs]
      iapply (OwnAbsList.pushAbs Ω₂.abs _).mpr
      isplitl [Habs₂]
      · iapply (OwnAbsList.congr_fracs (fun B hB => by simp [FR'', hne_abs B hB])
          (fun B hB => by simp [FO'', hne_abs B hB])) $$ Habs₂
      · simp only [FR'', FO'', beq_self_eq_true, ↓reduceIte]; iexact HA
    · iexact Hpool₃
  · iexact Hwp'
-- @@REGION sr-reborrow END

theorem frame_ent_to_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hstep : OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ⊢
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc (k.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ' ∗
        HLLC.Iris.wp E prog_hllc (k.substMany ρ') Φ := by
  iintro Hfr Hwp; icases hstep $$ Hfr with ⟨%hwf', Hfr'⟩
  imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
  · iframe Hfr' Hwp

theorem frame_fupd_to_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : HLLCEnv} {k : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hstep : OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc (k.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ' ∗
        HLLC.Iris.wp E prog_hllc (k.substMany ρ') Φ := by
  iintro Hfr Hwp; imod hstep $$ Hfr with ⟨%hwf', Hfr'⟩
  imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
  · iframe Hfr' Hwp
