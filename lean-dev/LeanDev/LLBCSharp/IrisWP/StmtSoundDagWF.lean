import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallMain
import LeanDev.LLBCSharp.StateWF.DagWF

/-!
# Stage 2b General-DAG Call Well-Formedness (`StmtSoundDagWF`)

Companion module to `StmtSoundDagFinal.lean` and `StmtSoundDagCall.lean` isolating all
pure `StateWF` / `NestedReorgBaseWF` preservation theorems for `SymEvalStmtITree.callSymbolicDag`:
1. `InstSigDag` abstraction structural properties (`abs_nodup`, `freshAbs`, `disj_abs`);
2. `InstSigDag` WF preservation (`preserves_partialStateWF`, `preserves_uniqueLoanShr`,
   `preserves_loanShrClean`, `preserves_stateProjWF`, `preserves_absNoNestedRef`, reusing
   `InstSigDag.preserves_borrowsHaveLoan`, `InstSigDag.preserves_waitsOnWF`,
   `InstSigDag.preserves_pendingProjWF`, `InstSigDag.preserves_pendingProjSlotWF`);
3. Post-call assignment & unnamed-var WF (`pendingProjWF_of_callDag_assign`,
   `pendingProjSlotWF_of_callDag_assign`, `callSymbolicDag_wf`, `callSymbolicDag_nestedReorgBaseWF`,
   `extSymCtxPin_of_callSymbolicDag`);
4. `bindCallBacksDagAux_exists_of_buildDagAbsList` matching `applyCallSymbolicDagITree`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `InstSigDag` Abstraction Facts & Small Counting Helpers -/

section CallDagAbsFacts

theorem InstSigDag.abs_nodup {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    (As.map RegionAbs.absId).Nodup :=
  (InstSigDag.abs_spec hinst).2.1

theorem InstSigDag.freshAbs {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    ∀ A ∈ As, Ω.FreshAbsId A.absId := by
  cases hinst with
  | @mk A_in A_out _ _ P_in P_out absIds pipeIds _ _ _ hndReg hlen hlenPipe hndAbs
      hfreshAbs _ _ _ _ _ _ _ _ _ _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId _ hstaticFresh _ _ _ =>
    have hsub : ∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy, ρ ∈ regions :=
      fun _ h => (List.mem_filter.mp h).1
    have hndNi := nestedInnerRegionsDagOf_nodup hndReg paramTys retTy
    intro A hA
    rcases List.mem_append.mp hA with hA_fin | hA_st
    · have hmem := (buildDagAbsList_nodup_absId regions (nestedInnerRegionsDagOf regions paramTys retTy)
        absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr
        hndReg hsub hndNi hlen hlenPipe hndAbs).2 A hA_fin
      exact hfreshAbs A.absId hmem
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
      exact hstaticFresh

theorem InstSigDag.disj_abs {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    ∀ A ∈ Ω.abs, ∀ B ∈ As, A.absId ≠ B.absId := fun A hA B hB heq =>
  InstSigDag.freshAbs hinst B hB ⟨A, hA, heq⟩

private theorem treeSum_fBorMut_eq_countBorrowMut_dg (ℓ : Loan) (u : Val) :
    u.treeSum (fBorMut ℓ) = u.countBorrowMut ℓ := by
  induction u <;> simp_all [Val.treeSum, fBorMut, Val.countBorrowMut]

private theorem treeSum_fLoanShr_eq_countLoanShr_dg (ℓ : Loan) (u : Val) :
    u.treeSum (fLoanShr ℓ) = u.countLoanShr ℓ := by
  induction u <;> simp_all [Val.treeSum, fLoanShr, Val.countLoanShr]

private theorem listSumCnt_append_dg (f : Val → Nat) (xs ys : List Val) :
    listSumCnt f (xs ++ ys) = listSumCnt f xs + listSumCnt f ys := by
  simp [listSumCnt, List.map_append, List.sum_append]

private theorem listSumCnt_eq_zero_of_all_zero_dg {f : Val → Nat} :
    ∀ {xs : List Val}, (∀ w ∈ xs, f w = 0) → listSumCnt f xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    have hx := h x (.head _)
    have htl := listSumCnt_eq_zero_of_all_zero_dg (fun w hw => h w (.tail _ hw))
    dsimp only [listSumCnt] at htl; omega

private theorem listSumCnt_mem_eq_zero_dg {cnt : Val → Nat} :
    ∀ {vs : List Val}, listSumCnt cnt vs = 0 → ∀ v ∈ vs, cnt v = 0
  | [], _, _, h => by cases h
  | x :: xs, hz, v, hv => by
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hv with rfl | htl
    · omega
    · exact listSumCnt_mem_eq_zero_dg (by dsimp only [listSumCnt]; omega) v htl

private theorem absSumCnt_mem_eq_zero_dg {cnt : Val → Nat} :
    ∀ {As : List RegionAbs}, absSumCnt cnt As = 0 → ∀ A ∈ As, ∀ v ∈ A.vals, cnt v = 0
  | [], _, _, h, _, _ => by cases h
  | B :: Bs, hz, A, hA, v, hv => by
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hA with rfl | htl
    · exact listSumCnt_mem_eq_zero_dg (by omega) v hv
    · exact absSumCnt_mem_eq_zero_dg (by dsimp only [absSumCnt]; omega) A htl v hv

private theorem absSumCnt_eq_zero_of_all_zero_dg {cnt : Val → Nat} :
    ∀ {As : List RegionAbs}, (∀ A ∈ As, ∀ w ∈ A.vals, cnt w = 0) → absSumCnt cnt As = 0
  | [], _ => rfl
  | A :: As, h => by
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    have ha := listSumCnt_eq_zero_of_all_zero_dg (h A (.head _))
    have htl := absSumCnt_eq_zero_of_all_zero_dg (fun B hB w hw => h B (.tail _ hB) w hw)
    dsimp only [absSumCnt] at htl; omega

private theorem regions_sum_listSumCnt_eq_zero_dg (regions : List RegionVar)
    {cnt : Val → Nat} {f : RegionVar → List Val}
    (h : ∀ r ∈ regions, ∀ w ∈ f r, cnt w = 0) :
    (regions.map fun r => listSumCnt cnt (f r)).sum = 0 := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons,
      listSumCnt_eq_zero_of_all_zero_dg (h r (.head _)),
      ih (fun r' hr' => h r' (.tail _ hr'))]

private theorem exists_mem_of_sum_map_pos_dg {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, 1 ≤ (xs.map f).sum → ∃ x ∈ xs, 1 ≤ f x
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.map_cons, List.sum_cons] at h
    by_cases hx : 1 ≤ f x
    · exact ⟨x, .head _, hx⟩
    · have hfx : f x = 0 := Nat.eq_zero_of_not_pos (fun hp => hx hp)
      rw [hfx, Nat.zero_add] at h
      obtain ⟨y, hy, hfy⟩ := exists_mem_of_sum_map_pos_dg (xs := xs) h
      exact ⟨y, .tail _ hy, hfy⟩

private theorem list_sum_map_pos_of_mem_pos_dg {α : Type} {f : α → Nat} {x : α} :
    ∀ {xs : List α}, x ∈ xs → 1 ≤ f x → 1 ≤ (xs.map f).sum
  | [], hm, _ => by cases hm
  | y :: ys, hm, hp => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · omega
    · have ih := list_sum_map_pos_of_mem_pos_dg htl hp; omega

private theorem list_map_add_sum_dg {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_map_zero_sum_dg {α : Type} (xs : List α) : (xs.map fun _ => 0).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem list_sum_ite_eq_le_one_dg {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ {xs : List α}, xs.Nodup → (v : Nat) → (xs.map fun x => if x == a then v else 0).sum ≤ v
  | [], _, _ => Nat.zero_le _
  | x :: xs, hnd, v => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x == a
    · have hx' : x = a := beq_iff_eq.mp hx; subst hx'
      have hz : (xs.map fun y => if y == x then v else 0) = xs.map (fun _ => 0) :=
        List.map_congr_left fun y hy => by
          cases h : (y == x)
          · rfl
          · exact absurd (beq_iff_eq.mp h ▸ hy) hnd.1
      rw [hz, list_map_zero_sum_dg]; simp
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact list_sum_ite_eq_le_one_dg a hnd.2 v

private theorem val_containsLoanMut_iff_countLoanMut_pos_dg {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanMut ℓ = Bool.true ↔ 1 ≤ v.countLoanMut ℓ := by
  intro v; induction v with
  | loanMut _ _ => simp only [Val.containsLoanMut, Val.countLoanMut]; split <;> simp_all
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp only [Val.containsLoanMut, Val.countLoanMut, Bool.or_eq_true, ih₀, ih₁]; omega
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => simp [Val.containsLoanMut, Val.countLoanMut]

private theorem val_containsLoan_of_containsBorrowMut_dg {ℓ : Loan} :
    ∀ {v : Val}, v.containsBorrowMut ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | borrowMut _ _ ih =>
    intro h; simp only [Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp id ih
  | left _ _ ih | right _ _ ih => exact ih
  | loanShr _ _ ih => intro h; simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro h; simp [Val.containsBorrowMut] at h

private theorem val_containsLoan_of_containsLoanShr_dg {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanShr ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp id ih
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih => intro h; simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro h; simp [Val.containsLoanShr] at h

private theorem val_containsLoan_of_containsLoanMut_dg {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanMut ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | loanMut _ _ => intro h; simp only [Val.containsLoanMut] at h; simpa [Val.containsLoan] using h
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoanMut, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro h; simp [Val.containsLoanMut] at h

private theorem val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg {ℓ : Loan} (τ_ref : Ty) :
    ∀ {v : Val}, v.containsLoan ℓ = Bool.false → v.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro v; induction v with
  | borrowShr _ _ | borrowRes _ _ => intro h; simp only [Val.containsLoan] at h; simp [Val.badBorrowShrResTy, h]
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih => intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h; exact ih h.2
  | loanShr _ _ ih => intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h; exact ih h.2
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.badBorrowShrResTy, ih₀ h.1, ih₁ h.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => intro _; rfl

private theorem val_badLoanShrTy_eq_zero_of_containsLoan_false_dg {ℓ : Loan} (τ_ref : Ty) :
    ∀ {v : Val}, v.containsLoan ℓ = Bool.false → v.badLoanShrTy ℓ τ_ref = 0 := by
  intro v; induction v with
  | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.badLoanShrTy, h.1, ih h.2]
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih => intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h; exact ih h.2
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.badLoanShrTy, ih₀ h.1, ih₁ h.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro _; rfl

private theorem val_badLoanShrClean_eq_zero_of_lshr_zero_dg :
    ∀ {v : Val}, (∀ ℓ, v.treeSum (fLoanShr ℓ) = 0) → v.badLoanShrClean = 0 := by
  intro v; induction v with
  | loanShr ℓ u _ => intro h; have := h ℓ; simp [Val.treeSum, fLoanShr] at this
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    intro h; exact ih fun ℓ => by simpa [Val.treeSum, fLoanShr] using h ℓ
  | pair _ _ ih₀ ih₁ =>
    intro h
    have h0 := ih₀ fun ℓ => by have := h ℓ; simp only [Val.treeSum] at this; omega
    have h1 := ih₁ fun ℓ => by have := h ℓ; simp only [Val.treeSum] at this; omega
    simp [Val.badLoanShrClean, h0, h1]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro _; rfl

private theorem val_countBorrowShrRes_eq_zero_of_false_dg {ℓ : Loan} {v : Val}
    (h : v.containsBorrowShrRes ℓ = Bool.false) : v.countBorrowShrRes ℓ = 0 := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => simp only [Val.containsBorrowShrRes] at h; simp [Val.countBorrowShrRes, h]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.countBorrowShrRes, ih₀ h.1, ih₁ h.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => rfl

private theorem atMostOneOf_pushAbsList_dg {cnt : Val → Nat} {Ω : State} {As : List RegionAbs}
    (hamo : AtMostOneOf cnt Ω) (hle : absSumCnt cnt As ≤ 1)
    (himp : 1 ≤ absSumCnt cnt As → IsZeroOf cnt Ω) :
    AtMostOneOf cnt (Ω.pushAbsList As) := by
  by_cases hpos : 1 ≤ absSumCnt cnt As
  · have hz := himp hpos
    refine ⟨fun i w hw => by have := hz.1 i w hw; omega,
      fun i₁ _ _ _ _ h1 _ => by have := hz.1 i₁ _ h1; omega, ?_,
      fun ⟨⟨i, w, hw, _⟩, _⟩ => by have := hz.1 i w hw; omega⟩
    simp only [State.pushAbsList, absSumCnt, List.map_append, List.sum_append]
    change absSumCnt cnt Ω.abs + absSumCnt cnt As ≤ 1
    rw [hz.2, Nat.zero_add]; exact hle
  · have hz_as : absSumCnt cnt As = 0 := by omega
    rcases hamo with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, fun ⟨he, ha⟩ => h4 ⟨he, ?_⟩⟩
    · simp only [State.pushAbsList, absSumCnt, List.map_append, List.sum_append]
      change absSumCnt cnt Ω.abs + absSumCnt cnt As ≤ 1; omega
    · simp only [State.pushAbsList, absSumCnt, List.map_append, List.sum_append] at ha
      change absSumCnt cnt Ω.abs + absSumCnt cnt As ≥ 1 at ha; omega

private theorem absSumCnt_flatMap_dg (cnt : Val → Nat) (f : RegionVar → List Val)
    (g : RegionVar → List RegionAbs)
    (hg : ∀ r, absSumCnt cnt (g r) = listSumCnt cnt (f r)) :
    ∀ xs : List RegionVar, absSumCnt cnt (xs.flatMap g) = (xs.map fun r => listSumCnt cnt (f r)).sum
  | [] => rfl
  | r :: rs => by
    simp only [List.flatMap_cons, absSumCnt, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have h1 := hg r
    have h2 := absSumCnt_flatMap_dg cnt f g hg rs
    dsimp only [absSumCnt] at h1 h2; omega

private theorem absSumCnt_buildDagAbsList_dg (cnt : Val → Nat)
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (pipeProjs : RegionVar → List AbsProj)
    (f : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) :
    absSumCnt cnt (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      (fun _ => []) pipeProjs f mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr) =
      (regions.map fun ρ => listSumCnt cnt (f ρ)).sum :=
  absSumCnt_flatMap_dg cnt f _ (fun r => by split <;> simp [absSumCnt, listSumCnt]) regions

private theorem containsLoanShr_of_lookup_loanShr_dg {Ω : State} {h : Hole} {ℓ : Loan} {v_shr : Val}
    (hl : Ω.lookup h = some (.loanShr ℓ v_shr)) : Ω.containsLoanShr ℓ :=
  (State.containsLoanShr_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup hl (by simp [Val.treeSum, fLoanShr]))

private theorem list_findSome?_eq_some_dg {α β : Type} {f : α → Option β} {b : β} :
    ∀ {xs : List α}, xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?] at h
    cases hx : f x with
    | some y => rw [hx] at h; cases h; exact ⟨x, .head _, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := list_findSome?_eq_some_dg h
      exact ⟨y, .tail _ hy, hfy⟩

private theorem val_badBorrowShrResTy_le_of_findSharedLoan?_dg (ℓ : Loan) (τ_ref : Ty) (ℓ' : Loan) :
    ∀ {v w : Val}, v.findSharedLoan? ℓ' = some w →
      w.badBorrowShrResTy ℓ τ_ref ≤ v.badBorrowShrResTy ℓ τ_ref := by
  intro v w h
  induction v generalizing w with
  | loanShr ℓ₀ u ih =>
    dsimp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at h ⊢
    by_cases hb : ℓ₀ == ℓ'
    · simp only [hb, ↓reduceIte] at h; cases h; exact Nat.le_refl _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; exact ih h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at h ⊢
    cases h0 : v₀.findSharedLoan? ℓ' with
    | some w₀ => rw [h0] at h; cases h; have := ih₀ h0; omega
    | none => rw [h0] at h; have := ih₁ h; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => simp [Val.findSharedLoan?] at h

private theorem isZeroOf_badBorrowShrResTy_of_findSharedLoanVal?_dg
    {Ω : State} {ℓ ℓ' : Loan} {τ_ref : Ty} {w : Val}
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) (hfind : Ω.findSharedLoanVal? ℓ' = some w) :
    w.badBorrowShrResTy ℓ τ_ref = 0 := by
  dsimp only [State.findSharedLoanVal?] at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ') with
  | some w' =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := list_findSome?_eq_some_dg henv
    have hget : Ω id = some z :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem
    have hzz := hz.1 id z hget
    have hle := val_badBorrowShrResTy_le_of_findSharedLoan?_dg ℓ τ_ref ℓ' hfz
    omega
  | none =>
    rw [henv] at hfind
    obtain ⟨A, hA, hfa⟩ := list_findSome?_eq_some_dg hfind
    obtain ⟨z, hz_m, hfz⟩ := list_findSome?_eq_some_dg hfa
    have hzz := absSumCnt_mem_eq_zero_dg hz.2 A hA z hz_m
    have hle := val_badBorrowShrResTy_le_of_findSharedLoan?_dg ℓ τ_ref ℓ' hfz
    omega

end CallDagAbsFacts

/-! ## Section 2: `ProjOutputDag` / `ProjInputDag` WF Info & `InstSigDag` Base WF Preservation -/

section CallDagInstWF

private theorem not_absMapDag_containsSym_imp_dg {A : RegionVar → List Val × List AbsProj} {σ : SymId}
    (h : ¬ AbsMapDag.containsSym A σ) (r : RegionVar) : listSumCnt (Val.countSym σ) (A r).1 = 0 := by
  cases hz : listSumCnt (Val.countSym σ) (A r).1 with
  | zero => rfl
  | succ k =>
    exfalso
    obtain ⟨w, hw, hpos⟩ := exists_mem_of_sum_map_pos_dg (xs := (A r).1)
      (by rw [listSumCnt] at hz; rw [hz]; exact Nat.succ_le_succ (Nat.zero_le k))
    exact h ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hpos⟩⟩

private theorem not_absMapDag_containsLoan_imp_dg {A : RegionVar → List Val × List AbsProj} {ℓ : Loan}
    (h : ¬ AbsMapDag.containsLoan A ℓ) (r : RegionVar) : ∀ w ∈ (A r).1, w.containsLoan ℓ = Bool.false :=
  fun w hw => Bool.eq_false_iff.mpr fun hc => h ⟨r, .inl ⟨w, hw, hc⟩⟩

private theorem projOutDagWFInfo_pair {Ω_n : State} {regions : List RegionVar}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    (h₀ : (∀ ℓ, v₀.treeSum (fLoanShr ℓ) = 0) ∧
      (∀ ℓ, v₀.treeSum (fLoanMut ℓ) = 0 ∧ v₀.countLoanMut ℓ = 0) ∧
      (v₀.noStackedLoanShr = Bool.true ∧ v₀.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v₀.badLoanShrTy ℓ τ_ref = 0) ∧
      (∀ σ, v₀.countSym σ ≤ 1 ∧ (1 ≤ v₀.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A₀ r).1 = 0)) ∧
      (∀ ℓ, v₀.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v₀.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1 = 0)) ∧
      (∀ ℓ, 1 ≤ v₀.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A₀ r).1, w.containsLoanShr ℓ = Bool.false) ∧
      (∀ r, ∀ w ∈ (A₀ r).1,
        (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
        (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
          w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
          (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
          (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
            1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A₀ r).1).sum))) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum → Ω_n.FreshSym σ ∧ v₀.containsSym σ = Bool.false)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₀ r).1).sum = 0 ∧
        v₀.badBorrowShrResTy ℓ τ_c = 0 ∧
        (∀ r, ∀ w ∈ (A₀ r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
      (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A₀ r₀).1, ∀ w₁ ∈ (A₀ r₁).1,
        w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false))
    (h₁ : (∀ ℓ, v₁.treeSum (fLoanShr ℓ) = 0) ∧
      (∀ ℓ, v₁.treeSum (fLoanMut ℓ) = 0 ∧ v₁.countLoanMut ℓ = 0) ∧
      (v₁.noStackedLoanShr = Bool.true ∧ v₁.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v₁.badLoanShrTy ℓ τ_ref = 0) ∧
      (∀ σ, v₁.countSym σ ≤ 1 ∧ (1 ≤ v₁.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A₁ r).1 = 0)) ∧
      (∀ ℓ, v₁.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v₁.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1 = 0)) ∧
      (∀ ℓ, 1 ≤ v₁.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A₁ r).1, w.containsLoanShr ℓ = Bool.false) ∧
      (∀ r, ∀ w ∈ (A₁ r).1,
        (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
        (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
          w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
          (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
          (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
            1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A₁ r).1).sum))) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum → Ω_n.FreshSym σ ∧ v₁.containsSym σ = Bool.false)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₁ r).1).sum = 0 ∧
        v₁.badBorrowShrResTy ℓ τ_c = 0 ∧
        (∀ r, ∀ w ∈ (A₁ r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
      (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A₁ r₀).1, ∀ w₁ ∈ (A₁ r₁).1,
        w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false))
    (hdisj : (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ) →
      v₁.containsSym σ = Bool.false ∧ ¬ AbsMapDag.containsSym A₁ σ) ∧
      (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A₀ ℓ) →
      v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ)) :
    (∀ ℓ, (Val.pair v₀ v₁).treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, (Val.pair v₀ v₁).treeSum (fLoanMut ℓ) = 0 ∧ (Val.pair v₀ v₁).countLoanMut ℓ = 0) ∧
    ((Val.pair v₀ v₁).noStackedLoanShr = Bool.true ∧ (Val.pair v₀ v₁).isEnvVal = Bool.true ∧
      ∀ ℓ τ_ref, (Val.pair v₀ v₁).badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, (Val.pair v₀ v₁).countSym σ ≤ 1 ∧ (1 ≤ (Val.pair v₀ v₁).countSym σ →
      Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1) = 0)) ∧
    (∀ ℓ, (Val.pair v₀ v₁).countBorrowMut ℓ ≤ 1 ∧ (1 ≤ (Val.pair v₀ v₁).countBorrowMut ℓ →
      Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) ((A₀ r).1 ++ (A₁ r).1) = 0)) ∧
    (∀ ℓ, 1 ≤ (Val.pair v₀ v₁).treeSum (fBorMut ℓ) →
      Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A₀ r).1 ++ (A₁ r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A₀ r).1 ++ (A₁ r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') ((A₀ r).1 ++ (A₁ r).1)).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum →
        Ω_n.FreshSym σ ∧ (Val.pair v₀ v₁).containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
      (Val.pair v₀ v₁).badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A₀ r).1 ++ (A₁ r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A₀ r₀).1 ++ (A₁ r₀).1, ∀ w₁ ∈ (A₀ r₁).1 ++ (A₁ r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  obtain ⟨h₀_v_out_lshr, h₀_v_out_lmut, h₀_v_out_env, h₀_v_out_sym, h₀_v_out_bm, h₀_v_out_fbor,
    h₀_a_out_vals, h₀_a_out_sym, h₀_a_out_lm, h₀_a_out_lshr, h₀_canon, h₀_a_out_mix⟩ := h₀
  obtain ⟨h₁_v_out_lshr, h₁_v_out_lmut, h₁_v_out_env, h₁_v_out_sym, h₁_v_out_bm, h₁_v_out_fbor,
    h₁_a_out_vals, h₁_a_out_sym, h₁_a_out_lm, h₁_a_out_lshr, h₁_canon, h₁_a_out_mix⟩ := h₁
  have hsum_add : ∀ (cnt : Val → Nat),
      (regions.map fun r => listSumCnt cnt ((A₀ r).1 ++ (A₁ r).1)).sum =
      (regions.map fun r => listSumCnt cnt (A₀ r).1).sum +
      (regions.map fun r => listSumCnt cnt (A₁ r).1).sum := fun cnt => by
    simp only [listSumCnt_append_dg]; exact list_map_add_sum_dg regions _ _
  refine ⟨fun ℓ => by simp [Val.treeSum, h₀_v_out_lshr ℓ, h₁_v_out_lshr ℓ],
    fun ℓ => ⟨by simp [Val.treeSum, (h₀_v_out_lmut ℓ).1, (h₁_v_out_lmut ℓ).1],
      by simp [Val.countLoanMut, (h₀_v_out_lmut ℓ).2, (h₁_v_out_lmut ℓ).2]⟩,
    ⟨by simp [Val.noStackedLoanShr, h₀_v_out_env.1, h₁_v_out_env.1],
     by simp [Val.isEnvVal, h₀_v_out_env.2.1, h₁_v_out_env.2.1],
     fun ℓ τ_ref => by simp [Val.badLoanShrTy, h₀_v_out_env.2.2, h₁_v_out_env.2.2]⟩,
    fun σ => ?_, fun ℓ => ?_, fun ℓ hfb => ?_, fun r w hw => ?_,
    fun σ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ r₀ r₁ w₀ hw₀ w₁ hw₁ hs => ?_⟩
  · obtain ⟨hle₀, hf₀⟩ := h₀_v_out_sym σ
    obtain ⟨hle₁, hf₁⟩ := h₁_v_out_sym σ
    by_cases hp₀ : 1 ≤ v₀.countSym σ
    · have hnd := hdisj.1 σ (.inl (Val.containsSym_iff_countSym_pos.mpr hp₀))
      have hv₁z : v₁.countSym σ = 0 := by
        cases hc : v₁.countSym σ with
        | zero => rfl
        | succ k =>
          have hc' := (Val.containsSym_iff_countSym_pos (v := v₁)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k))
          rw [hnd.1] at hc'; cases hc'
      obtain ⟨hfr, ha₀⟩ := hf₀ hp₀
      refine ⟨by simp [Val.countSym, hv₁z]; exact hle₀, fun _ => ⟨hfr, fun r => ?_⟩⟩
      rw [listSumCnt_append_dg, ha₀ r, not_absMapDag_containsSym_imp_dg hnd.2 r]
    · by_cases hp₁ : 1 ≤ v₁.countSym σ
      · have hnot₀ : ¬ AbsMapDag.containsSym A₀ σ := fun ha => by
          have hnd := hdisj.1 σ (.inr ha)
          have hc' := Val.containsSym_iff_countSym_pos.mpr hp₁
          rw [hnd.1] at hc'; cases hc'
        obtain ⟨hfr, ha₁⟩ := hf₁ hp₁
        refine ⟨by simp [Val.countSym]; omega, fun _ => ⟨hfr, fun r => ?_⟩⟩
        rw [listSumCnt_append_dg, not_absMapDag_containsSym_imp_dg hnot₀ r, ha₁ r]
      · refine ⟨by simp [Val.countSym]; omega, fun h => by simp [Val.countSym] at h; omega⟩
  · obtain ⟨hle₀, hf₀⟩ := h₀_v_out_bm ℓ
    obtain ⟨hle₁, hf₁⟩ := h₁_v_out_bm ℓ
    by_cases hp₀ : 1 ≤ v₀.countBorrowMut ℓ
    · have hnd := hdisj.2 ℓ (.inl (val_containsLoan_of_containsBorrowMut_dg
        (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hp₀)))
      have hv₁z : v₁.countBorrowMut ℓ = 0 := by
        cases hc : v₁.countBorrowMut ℓ with
        | zero => rfl
        | succ k =>
          have hlo := val_containsLoan_of_containsBorrowMut_dg
            ((Val.containsBorrowMut_iff_countBorrowMut_pos (v := v₁)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
          rw [hnd.1] at hlo; cases hlo
      obtain ⟨hfr, ha₀⟩ := hf₀ hp₀
      refine ⟨by simp [Val.countBorrowMut, hv₁z]; exact hle₀, fun _ => ⟨hfr, fun r => ?_⟩⟩
      rw [listSumCnt_append_dg, ha₀ r, listSumCnt_eq_zero_of_all_zero_dg fun w hw => by
        have hnl := not_absMapDag_containsLoan_imp_dg hnd.2 r w hw
        cases hc : w.countBorrowMut ℓ with
        | zero => rfl
        | succ k =>
          have := val_containsLoan_of_containsBorrowMut_dg
            ((Val.containsBorrowMut_iff_countBorrowMut_pos (v := w)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
          rw [hnl] at this; cases this]
    · by_cases hp₁ : 1 ≤ v₁.countBorrowMut ℓ
      · have hlo₁ := val_containsLoan_of_containsBorrowMut_dg
          (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hp₁)
        have hnot₀ : ¬ AbsMapDag.containsLoan A₀ ℓ := fun ha => by
          have hnd := hdisj.2 ℓ (.inr ha); rw [hnd.1] at hlo₁; cases hlo₁
        obtain ⟨hfr, ha₁⟩ := hf₁ hp₁
        refine ⟨by simp [Val.countBorrowMut]; omega, fun _ => ⟨hfr, fun r => ?_⟩⟩
        rw [listSumCnt_append_dg, ha₁ r, listSumCnt_eq_zero_of_all_zero_dg fun w hw => by
          have hnl := not_absMapDag_containsLoan_imp_dg hnot₀ r w hw
          cases hc : w.countBorrowMut ℓ with
          | zero => rfl
          | succ k =>
            have := val_containsLoan_of_containsBorrowMut_dg
              ((Val.containsBorrowMut_iff_countBorrowMut_pos (v := w)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
            rw [hnl] at this; cases this]
      · refine ⟨by simp [Val.countBorrowMut]; omega, fun h => by simp [Val.countBorrowMut] at h; omega⟩
  · simp only [Val.treeSum] at hfb
    rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with hp₀ | hp₁
    · rw [treeSum_fBorMut_eq_countBorrowMut_dg] at hp₀
      have hnd := hdisj.2 ℓ (.inl (val_containsLoan_of_containsBorrowMut_dg
        (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hp₀)))
      obtain ⟨hfr, ha₀⟩ := h₀_v_out_fbor ℓ (by rw [treeSum_fBorMut_eq_countBorrowMut_dg]; exact hp₀)
      refine ⟨hfr, fun r w hw => ?_⟩
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ha₀ r w hw₀
      · exact Bool.eq_false_iff.mpr fun hs => by
          have hlo := val_containsLoan_of_containsLoanShr_dg hs
          rw [not_absMapDag_containsLoan_imp_dg hnd.2 r w hw₁] at hlo; cases hlo
    · rw [treeSum_fBorMut_eq_countBorrowMut_dg] at hp₁
      have hlo₁ := val_containsLoan_of_containsBorrowMut_dg
        (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hp₁)
      have hnot₀ : ¬ AbsMapDag.containsLoan A₀ ℓ := fun ha => by
        have hnd := hdisj.2 ℓ (.inr ha); rw [hnd.1] at hlo₁; cases hlo₁
      obtain ⟨hfr, ha₁⟩ := h₁_v_out_fbor ℓ (by rw [treeSum_fBorMut_eq_countBorrowMut_dg]; exact hp₁)
      refine ⟨hfr, fun r w hw => ?_⟩
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact Bool.eq_false_iff.mpr fun hs => by
          have hlo := val_containsLoan_of_containsLoanShr_dg hs
          rw [not_absMapDag_containsLoan_imp_dg hnot₀ r w hw₀] at hlo; cases hlo
      · exact ha₁ r w hw₁
  · rcases List.mem_append.mp hw with hw₀ | hw₁
    · rcases h₀_a_out_vals r w hw₀ with hlm | ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, hbsr⟩
      · exact .inl hlm
      · exact .inr ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, fun ℓ₀ hc => by
          have := hbsr ℓ₀ hc; rw [hsum_add]; omega⟩
    · rcases h₁_a_out_vals r w hw₁ with hlm | ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, hbsr⟩
      · exact .inl hlm
      · exact .inr ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, fun ℓ₀ hc => by
          have := hbsr ℓ₀ hc; rw [hsum_add]; omega⟩
  · rw [hsum_add]
    obtain ⟨hle₀, hf₀⟩ := h₀_a_out_sym σ
    obtain ⟨hle₁, hf₁⟩ := h₁_a_out_sym σ
    by_cases hp₀ : 1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum
    · obtain ⟨r, _, hrp⟩ := exists_mem_of_sum_map_pos_dg hp₀
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_sum_map_pos_dg hrp
      have hnd := hdisj.1 σ (.inr ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hwp⟩⟩)
      have ha₁ : (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_dg regions fun r' _ w' hw' =>
          listSumCnt_mem_eq_zero_dg (not_absMapDag_containsSym_imp_dg hnd.2 r') w' hw'
      obtain ⟨hfr, hnv₀⟩ := hf₀ hp₀
      exact ⟨by omega, fun _ => ⟨hfr, by simp [Val.containsSym, hnv₀, hnd.1]⟩⟩
    · have ha₀ : (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum = 0 := by omega
      rw [ha₀, Nat.zero_add]
      refine ⟨hle₁, fun hp₁ => ?_⟩
      obtain ⟨r, _, hrp⟩ := exists_mem_of_sum_map_pos_dg hp₁
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_sum_map_pos_dg hrp
      have hnot₀ : v₀.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun hv =>
        (hdisj.1 σ (.inl hv)).2 ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hwp⟩⟩
      obtain ⟨hfr, hnv₁⟩ := hf₁ hp₁
      exact ⟨hfr, by simp [Val.containsSym, hnot₀, hnv₁]⟩
  · rw [hsum_add]
    obtain ⟨hle₀, hf₀⟩ := h₀_a_out_lm ℓ
    obtain ⟨hle₁, hf₁⟩ := h₁_a_out_lm ℓ
    by_cases hp₀ : 1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum
    · obtain ⟨r, _, hrp⟩ := exists_mem_of_sum_map_pos_dg hp₀
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_sum_map_pos_dg hrp
      have hnd := hdisj.2 ℓ (.inr ⟨r, .inl ⟨w, hw,
        val_containsLoan_of_containsLoanMut_dg (val_containsLoanMut_iff_countLoanMut_pos_dg.mpr hwp)⟩⟩)
      have ha₁ : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_dg regions fun r' _ w' hw' => by
          have hnl := not_absMapDag_containsLoan_imp_dg hnd.2 r' w' hw'
          cases hc : w'.countLoanMut ℓ with
          | zero => rfl
          | succ k =>
            have := val_containsLoan_of_containsLoanMut_dg
              ((val_containsLoanMut_iff_countLoanMut_pos_dg (v := w')).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
            rw [hnl] at this; cases this
      exact ⟨by omega, fun _ => hf₀ hp₀⟩
    · have ha₀ : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum = 0 := by omega
      rw [ha₀, Nat.zero_add]; exact ⟨hle₁, hf₁⟩
  · rw [hsum_add]
    obtain ⟨hle₀, hf₀⟩ := h₀_a_out_lshr ℓ
    obtain ⟨hle₁, hf₁⟩ := h₁_a_out_lshr ℓ
    by_cases hp₀ : 1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum
    · obtain ⟨r, _, hrp⟩ := exists_mem_of_sum_map_pos_dg hp₀
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_sum_map_pos_dg hrp
      have hnd := hdisj.2 ℓ (.inr ⟨r, .inl ⟨w, hw,
        val_containsLoan_of_containsLoanShr_dg (Val.containsLoanShr_iff_countLoanShr_pos.mpr hwp)⟩⟩)
      have ha₁ : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_dg regions fun r' _ w' hw' => by
          have hnl := not_absMapDag_containsLoan_imp_dg hnd.2 r' w' hw'
          cases hc : w'.countLoanShr ℓ with
          | zero => rfl
          | succ k =>
            have := val_containsLoan_of_containsLoanShr_dg
              ((Val.containsLoanShr_iff_countLoanShr_pos (v := w')).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
            rw [hnl] at this; cases this
      exact ⟨by omega, fun _ => hf₀ hp₀⟩
    · have ha₀ : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum = 0 := by omega
      rw [ha₀, Nat.zero_add]; exact ⟨hle₁, hf₁⟩
  · by_cases hl₀ : v₀.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A₀ ℓ
    · have hnd := hdisj.2 ℓ hl₀
      obtain ⟨τ_c, ha₀, hv₀, hbsr₀⟩ := h₀_canon ℓ
      refine ⟨τ_c, ?_, ?_, fun r w hw => ?_⟩
      · rw [hsum_add, ha₀, Nat.zero_add]
        exact regions_sum_listSumCnt_eq_zero_dg regions fun r _ w hw =>
          val_badLoanShrTy_eq_zero_of_containsLoan_false_dg τ_c (not_absMapDag_containsLoan_imp_dg hnd.2 r w hw)
      · simp [Val.badBorrowShrResTy, hv₀, val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg τ_c hnd.1]
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact hbsr₀ r w hw₀
        · exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg τ_c (not_absMapDag_containsLoan_imp_dg hnd.2 r w hw₁)
    · have hv₀_f : v₀.containsLoan ℓ = Bool.false := Bool.eq_false_iff.mpr fun h => hl₀ (.inl h)
      have ha₀_f : ¬ AbsMapDag.containsLoan A₀ ℓ := fun h => hl₀ (.inr h)
      obtain ⟨τ_c, ha₁, hv₁, hbsr₁⟩ := h₁_canon ℓ
      refine ⟨τ_c, ?_, ?_, fun r w hw => ?_⟩
      · rw [hsum_add, ha₁, Nat.add_zero]
        exact regions_sum_listSumCnt_eq_zero_dg regions fun r _ w hw =>
          val_badLoanShrTy_eq_zero_of_containsLoan_false_dg τ_c (not_absMapDag_containsLoan_imp_dg ha₀_f r w hw)
      · simp [Val.badBorrowShrResTy, hv₁, val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg τ_c hv₀_f]
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg τ_c (not_absMapDag_containsLoan_imp_dg ha₀_f r w hw₀)
        · exact hbsr₁ r w hw₁
  · rcases List.mem_append.mp hw₀ with hw₀₀ | hw₀₁ <;> rcases List.mem_append.mp hw₁ with hw₁₀ | hw₁₁
    · exact h₀_a_out_mix ℓ r₀ r₁ w₀ hw₀₀ w₁ hw₁₀ hs
    · have hnd := hdisj.2 ℓ (.inr ⟨r₀, .inl ⟨w₀, hw₀₀, val_containsLoan_of_containsLoanShr_dg hs⟩⟩)
      exact Bool.eq_false_iff.mpr fun hm => by
        have hc := val_containsLoan_of_containsLoanMut_dg hm
        rw [not_absMapDag_containsLoan_imp_dg hnd.2 r₁ w₁ hw₁₁] at hc; cases hc
    · exact Bool.eq_false_iff.mpr fun hm =>
        (hdisj.2 ℓ (.inr ⟨r₁, .inl ⟨w₁, hw₁₀, val_containsLoan_of_containsLoanMut_dg hm⟩⟩)).2
          ⟨r₀, .inl ⟨w₀, hw₀₁, val_containsLoan_of_containsLoanShr_dg hs⟩⟩
    · exact h₁_a_out_mix ℓ r₀ r₁ w₀ hw₀₁ w₁ hw₁₁ hs

private theorem projOutDagWFInfo_sym_leaf {Ω_n : State} {regions : List RegionVar} {v_out : Val}
    {σ : SymId} (hfresh : Ω_n.FreshSym σ)
    (hv_lshr : ∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0)
    (hv_lmut : ∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0)
    (hv_env : v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0)
    (hv_sym : ∀ σ', v_out.countSym σ' = if σ == σ' then 1 else 0)
    (hv_bm : ∀ ℓ, v_out.countBorrowMut ℓ = 0)
    (hv_fbor : ∀ ℓ, v_out.treeSum (fBorMut ℓ) = 0)
    (hv_bsr : ∀ ℓ τ_ref, v_out.badBorrowShrResTy ℓ τ_ref = 0)
    {A_out : RegionVar → List Val × List AbsProj}
    (ha_nil : ∀ r, (A_out r).1 = []) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A_out r).1 = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A_out r).1 = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A_out r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A_out r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_out r).1).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum = 0 ∧
      v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A_out r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A_out r₀).1, ∀ w₁ ∈ (A_out r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  refine ⟨hv_lshr, hv_lmut, hv_env, fun σ' => ?_,
    fun ℓ => ⟨by simp [hv_bm ℓ], fun hp => by simp [hv_bm ℓ] at hp⟩,
    fun ℓ hp => by simp [hv_fbor ℓ] at hp,
    fun r w hw => by simp [ha_nil r] at hw,
    fun σ' => ⟨by simp [ha_nil, listSumCnt, list_map_zero_sum_dg],
      fun hp => by simp [ha_nil, listSumCnt, list_map_zero_sum_dg] at hp⟩,
    fun ℓ => ⟨by simp [ha_nil, listSumCnt, list_map_zero_sum_dg],
      fun hp => by simp [ha_nil, listSumCnt, list_map_zero_sum_dg] at hp⟩,
    fun ℓ => ⟨by simp [ha_nil, listSumCnt, list_map_zero_sum_dg],
      fun hp => by simp [ha_nil, listSumCnt, list_map_zero_sum_dg] at hp⟩,
    fun ℓ => ⟨.int, by simp [ha_nil, listSumCnt, list_map_zero_sum_dg], hv_bsr ℓ .int,
      fun r w hw => by simp [ha_nil r] at hw⟩,
    fun _ r _ _ hw => by have hnil := ha_nil r; rw [hnil] at hw; cases hw⟩
  rw [hv_sym]
  by_cases he : σ = σ'
  · subst he; simp; exact ⟨hfresh, fun r => by simp [ha_nil r, listSumCnt]⟩
  · simp [beq_false_of_ne he]

private theorem projOutDagWFInfo_mut_leaf {Ω_n : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {ρ : RegionVar} {τ : Ty} {v_in : Val} {σ : SymId} {ℓ₀ : Loan}
    (hfreshSym : Ω_n.FreshSym σ) (hfreshLoan : Ω_n.FreshLoan ℓ₀)
    (hi_lshr : ∀ ℓ, v_in.treeSum (fLoanShr ℓ) = 0)
    (hi_lmut : ∀ ℓ, v_in.treeSum (fLoanMut ℓ) = 0 ∧ v_in.countLoanMut ℓ = 0)
    (hi_env : v_in.noStackedLoanShr = Bool.true ∧ v_in.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_in.badLoanShrTy ℓ τ_ref = 0)
    (hi_sym : ∀ σ', v_in.countSym σ' = if σ == σ' then 1 else 0)
    (hi_bm : ∀ ℓ, v_in.countBorrowMut ℓ = 0)
    (hi_fbor : ∀ ℓ, v_in.treeSum (fBorMut ℓ) = 0)
    (hi_bsr : ∀ ℓ τ_ref, v_in.badBorrowShrResTy ℓ τ_ref = 0) :
    (∀ ℓ, (Val.borrowMut ℓ₀ v_in).treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, (Val.borrowMut ℓ₀ v_in).treeSum (fLoanMut ℓ) = 0 ∧ (Val.borrowMut ℓ₀ v_in).countLoanMut ℓ = 0) ∧
    ((Val.borrowMut ℓ₀ v_in).noStackedLoanShr = Bool.true ∧ (Val.borrowMut ℓ₀ v_in).isEnvVal = Bool.true ∧
      ∀ ℓ τ_ref, (Val.borrowMut ℓ₀ v_in).badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, (Val.borrowMut ℓ₀ v_in).countSym σ ≤ 1 ∧ (1 ≤ (Val.borrowMut ℓ₀ v_in).countSym σ →
      Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (if r == ρ then [Val.loanMut ℓ₀ τ] else []) = 0)) ∧
    (∀ ℓ, (Val.borrowMut ℓ₀ v_in).countBorrowMut ℓ ≤ 1 ∧ (1 ≤ (Val.borrowMut ℓ₀ v_in).countBorrowMut ℓ →
      Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (if r == ρ then [Val.loanMut ℓ₀ τ] else []) = 0)) ∧
    (∀ ℓ, 1 ≤ (Val.borrowMut ℓ₀ v_in).treeSum (fBorMut ℓ) →
      Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (if r == ρ then [Val.loanMut ℓ₀ τ] else []), w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (if r == ρ then [Val.loanMut ℓ₀ τ] else []),
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in', w = .loanShr ℓ v_in' ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in'.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in'.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum →
        Ω_n.FreshSym σ ∧ (Val.borrowMut ℓ₀ v_in).containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum →
        Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum →
        Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum = 0 ∧
      (Val.borrowMut ℓ₀ v_in).badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (if r == ρ then [Val.loanMut ℓ₀ τ] else []), w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (if r₀ == ρ then [Val.loanMut ℓ₀ τ] else []), ∀ w₁ ∈ (if r₁ == ρ then [Val.loanMut ℓ₀ τ] else []),
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ℓ => by simp [Val.treeSum, fLoanShr, hi_lshr ℓ]
  · exact fun ℓ => ⟨by simp [Val.treeSum, fLoanMut, (hi_lmut ℓ).1], by simp [Val.countLoanMut, (hi_lmut ℓ).2]⟩
  · exact ⟨by simpa [Val.noStackedLoanShr] using hi_env.1, by simpa [Val.isEnvVal] using hi_env.2.1,
      fun ℓ τ_ref => by simpa [Val.badLoanShrTy] using hi_env.2.2 ℓ τ_ref⟩
  · intro σ'
    refine ⟨by simp [Val.countSym, hi_sym]; split <;> omega, fun hp => ?_⟩
    simp only [Val.countSym, hi_sym] at hp
    by_cases he : σ = σ'
    · subst he; exact ⟨hfreshSym, fun r => by split <;> simp [listSumCnt, Val.countSym]⟩
    · simp [beq_false_of_ne he] at hp
  · intro ℓ
    refine ⟨by simp only [Val.countBorrowMut, hi_bm]; split <;> omega, fun hp => ?_⟩
    simp only [Val.countBorrowMut, hi_bm] at hp
    by_cases he : ℓ = ℓ₀
    · subst he; exact ⟨hfreshLoan, fun r => by split <;> simp [listSumCnt, Val.countBorrowMut]⟩
    · simp [beq_false_of_ne he] at hp
  · intro ℓ hp
    simp only [Val.treeSum, fBorMut, hi_fbor, Nat.add_zero] at hp
    by_cases he : ℓ = ℓ₀
    · subst he; refine ⟨hfreshLoan, fun r w hw => ?_⟩
      split at hw
      · simp only [List.mem_singleton] at hw; subst hw; rfl
      · cases hw
    · simp [beq_false_of_ne he] at hp
  · intro r w hw
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact .inl ⟨ℓ₀, τ, rfl, hfreshLoan⟩
    · cases hw
  · intro _
    refine ⟨by rw [regions_sum_listSumCnt_eq_zero_dg regions (f := fun r => if r == ρ then [Val.loanMut ℓ₀ τ] else []) fun r _ w hw => by
      split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw]; exact Nat.zero_le _,
      fun hp => by rw [regions_sum_listSumCnt_eq_zero_dg regions (f := fun r => if r == ρ then [Val.loanMut ℓ₀ τ] else []) fun r _ w hw => by
        split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw] at hp; cases hp⟩
  · intro ℓ
    have hfn : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (if r == ρ then [Val.loanMut ℓ₀ τ] else [])).sum =
        (regions.map fun r => if r == ρ then (if ℓ == ℓ₀ then 1 else 0) else 0).sum := by
      congr 1; apply List.map_congr_left; intro r _; split <;> simp [listSumCnt, Val.countLoanMut]
    rw [hfn]
    refine ⟨Nat.le_trans (list_sum_ite_eq_le_one_dg ρ hnd _) (by split <;> omega), fun hp => ?_⟩
    rcases exists_mem_of_sum_map_pos_dg hp with ⟨r, _, hrp⟩
    split at hrp
    · by_cases he : ℓ = ℓ₀
      · subst he; exact hfreshLoan
      · simp [beq_false_of_ne he] at hrp
    · omega
  · intro _
    refine ⟨by rw [regions_sum_listSumCnt_eq_zero_dg regions (f := fun r => if r == ρ then [Val.loanMut ℓ₀ τ] else []) fun r _ w hw => by
      split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw]; exact Nat.zero_le _,
      fun hp => by rw [regions_sum_listSumCnt_eq_zero_dg regions (f := fun r => if r == ρ then [Val.loanMut ℓ₀ τ] else []) fun r _ w hw => by
        split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw] at hp; cases hp⟩
  · intro ℓ
    refine ⟨.int, (regions_sum_listSumCnt_eq_zero_dg regions (cnt := Val.badLoanShrTy ℓ .int) (f := fun r => if r == ρ then [Val.loanMut ℓ₀ τ] else []) fun r _ w hw => by
      split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw), hi_bsr ℓ .int, fun r w hw => ?_⟩
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; rfl
    · cases hw
  · intro ℓ r₀ _ w₀ hw₀ _ _ hs
    split at hw₀
    · simp only [List.mem_singleton] at hw₀; subst hw₀; simp [Val.containsLoanShr] at hs
    · cases hw₀

private theorem projOutputDag_bsr_imp_lshr_pos {Ω_n : State} {regions : List RegionVar} {ℓ : Loan} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      ProjOutputDag Ω_n τ v_out A_out P_out → (∀ ρ ∈ τ.allRegions, ρ ∈ regions) →
      v_out.containsBorrowShrRes ℓ = Bool.true →
      1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum
  | _, _, _, _, .symbolic _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, _, .«mut» _ _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, _, .refMutNested _ _ _ _ _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, _, .symProj _ _ _ _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, _, .pair h₀ h₁ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    dsimp only; simp only [listSumCnt_append_dg, list_map_add_sum_dg]
    rcases hc with hc₀ | hc₁
    · have := projOutputDag_bsr_imp_lshr_pos h₀ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])) hc₀; omega
    · have := projOutputDag_bsr_imp_lshr_pos h₁ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])) hc₁; omega
  | _, _, _, _, .shared (ρ := ρ) _ _ _ _ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes] at hc
    have hρ : ρ ∈ regions := hregs ρ (by simp [Ty.allRegions])
    exact list_sum_map_pos_of_mem_pos_dg hρ (by simp [listSumCnt, Val.countLoanShr, hc])
  | _, _, _, _, .sharedUnfold (ρ := ρ) _ _ _ _ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes] at hc
    have hρ : ρ ∈ regions := hregs ρ (by simp [Ty.allRegions])
    refine list_sum_map_pos_of_mem_pos_dg hρ ?_
    simp only [listSumCnt, List.map_append, List.sum_append, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons, Val.countLoanShr, hc]
    omega

private theorem projOutputDag_ty_eqUpToRegions {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → EqUpToRegions v.ty τ
  | _, _, _, _, .symbolic _ _ => EqUpToRegions.refl _
  | _, _, _, _, .pair h₀ h₁ _ => EqUpToRegions.pair (projOutputDag_ty_eqUpToRegions h₀) (projOutputDag_ty_eqUpToRegions h₁)
  | _, _, _, _, .shared _ _ _ _ _ => EqUpToRegions.ref _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .sharedUnfold _ _ _ _ _ => EqUpToRegions.ref _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .«mut» _ _ _ => EqUpToRegions.refMut _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => EqUpToRegions.refMut _ _ (EqUpToRegions.refl _)
  | _, _, _, _, .symProj _ _ _ _ _ => EqUpToRegions.refl _

private theorem projOutputDag_canUnfoldShared_badInShared {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      τ.canUnfoldShared = Bool.true → ProjOutputDag Ω τ v A P →
      v.badInShared = 0 ∧ (∀ ℓ, v.countBorrowMut ℓ = 0)
  | _, _, _, _, _, .symbolic _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, hc, .pair h₀ h₁ _ => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    have ⟨a0, b0⟩ := projOutputDag_canUnfoldShared_badInShared hc.1 h₀
    have ⟨a1, b1⟩ := projOutputDag_canUnfoldShared_badInShared hc.2 h₁
    exact ⟨by simp [Val.badInShared, a0, a1], fun ℓ => by simp [Val.countBorrowMut, b0 ℓ, b1 ℓ]⟩
  | _, _, _, _, _, .shared _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, _, .sharedUnfold _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, hc, .«mut» _ _ _ => by simp [Ty.canUnfoldShared] at hc
  | _, _, _, _, hc, .refMutNested _ _ _ _ _ _ => by simp [Ty.canUnfoldShared] at hc
  | τ, _, _, _, hc, .symProj _ _ _ hhead _ => by
    cases τ <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem ProjOutputDag.wfInfo {Ω_n : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω_n τ v_out A_out P_out) (hregs : ∀ ρ ∈ τ.allRegions, ρ ∈ regions) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A_out r).1 = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A_out r).1 = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A_out r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A_out r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_out r).1).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum = 0 ∧
      v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A_out r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A_out r₀).1, ∀ w₁ ∈ (A_out r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  revert hregs
  induction h with
  | @symbolic τ σ _ hfresh =>
    intro _
    exact projOutDagWFInfo_sym_leaf hfresh (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
      ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun σ' => by simp only [Val.countSym]; by_cases he : σ = σ' <;> simp [he, Ne.symm])
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  | pair _ _ hdisj ih₀ ih₁ =>
    intro hregs
    exact projOutDagWFInfo_pair
      (ih₀ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])))
      (ih₁ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])))
      ⟨fun σ hc => ⟨(hdisj.1 σ (hc.imp id .inl)).1, (hdisj.1 σ (hc.imp id .inl)).2.1⟩,
       fun ℓ hc => ⟨(hdisj.2 ℓ (hc.imp id .inl)).1, (hdisj.2 ℓ (hc.imp id .inl)).2.1⟩⟩
  | @shared ρ τ σ ℓ₀ _ hfreshSym hfreshLoan _ _ =>
    intro _
    have hmk_sym : ∀ σ', (Val.mkSym σ τ).countSym σ' ≤ 1 ∧
        (1 ≤ (Val.mkSym σ τ).countSym σ' → σ' = σ) := fun σ' => by
      unfold Val.mkSym; split
      · simp only [Val.countSym]; by_cases he : σ' = σ <;> simp [he]
      · simp only [Val.countSym]; by_cases he : σ' = σ <;> simp [he]
    have hmk_lshr : ∀ ℓ, (Val.mkSym σ τ).countLoanShr ℓ = 0 := fun ℓ => by
      rw [← treeSum_fLoanShr_eq_countLoanShr_dg, Val.mkSym_treeSum_fLoanShr]
    have hmk_lm : ∀ ℓ, (Val.mkSym σ τ).countLoanMut ℓ = 0 := fun ℓ => by
      unfold Val.mkSym; split <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ => rfl
    · exact fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · exact fun _ => ⟨by simp [Val.countSym], fun hp => by simp [Val.countSym] at hp⟩
    · exact fun _ => ⟨by simp [Val.countBorrowMut], fun hp => by simp [Val.countBorrowMut] at hp⟩
    · exact fun _ hp => by simp [Val.treeSum, fBorMut] at hp
    · intro r w hw
      dsimp only at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw
        refine .inr ⟨ℓ₀, Val.mkSym σ τ, rfl, hfreshLoan, ?_, ?_, ?_, ?_⟩
        · unfold Val.mkSym; split <;> rfl
        · unfold Val.mkSym; split <;> rfl
        · intro _; unfold Val.mkSym; split <;> rfl
        · intro _; unfold Val.mkSym; split <;> simp [Val.containsBorrowShrRes]
      · cases hw
    · intro σ'
      have hfn : (regions.map fun r => listSumCnt (Val.countSym σ') (if r == ρ then [.loanShr ℓ₀ (Val.mkSym σ τ)] else [])).sum =
          (regions.map fun r => if r == ρ then (Val.mkSym σ τ).countSym σ' else 0).sum := by
        congr 1; apply List.map_congr_left; intro r _; split <;> simp [listSumCnt, Val.countSym]
      dsimp only; rw [hfn]
      have hle := Nat.le_trans (list_sum_ite_eq_le_one_dg ρ hnd _) (hmk_sym σ').1
      refine ⟨hle, fun hp => ⟨?_, by simp [Val.containsSym]⟩⟩
      rcases exists_mem_of_sum_map_pos_dg hp with ⟨r, _, hrp⟩
      split at hrp
      · rw [(hmk_sym σ').2 hrp]; exact hfreshSym
      · omega
    · intro ℓ
      have hz : regions.map (fun r => listSumCnt (Val.countLoanMut ℓ)
          (if r == ρ then [.loanShr ℓ₀ (Val.mkSym σ τ)] else [])) = regions.map (fun _ => 0) :=
        List.map_congr_left fun r _ => by split <;> simp [listSumCnt, Val.countLoanMut, hmk_lm]
      dsimp only; rw [hz, list_map_zero_sum_dg]; exact ⟨Nat.zero_le _, fun hp => by omega⟩
    · intro ℓ
      have hfn : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ)
          (if r == ρ then [.loanShr ℓ₀ (Val.mkSym σ τ)] else [])).sum =
          (regions.map fun r => if r == ρ then (if ℓ == ℓ₀ then 1 else 0) else 0).sum := by
        congr 1; apply List.map_congr_left; intro r _; split
        · simp [listSumCnt, Val.countLoanShr, hmk_lshr]
        · rfl
      dsimp only; rw [hfn]
      refine ⟨Nat.le_trans (list_sum_ite_eq_le_one_dg ρ hnd _) (by split <;> omega), fun hp => ?_⟩
      rcases exists_mem_of_sum_map_pos_dg hp with ⟨r, _, hrp⟩
      split at hrp
      · by_cases he : ℓ = ℓ₀
        · subst he; exact hfreshLoan
        · simp [beq_false_of_ne he] at hrp
      · omega
    · intro ℓ
      dsimp only
      refine ⟨τ, regions_sum_listSumCnt_eq_zero_dg regions fun r _ w hw => ?_, ?_, fun r w hw => ?_⟩
      · split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          simp only [Val.badLoanShrTy, Val.mkSym_ty, Val.mkSym_badLoanShrTy, Nat.add_zero]
          by_cases he : ℓ = ℓ₀
          · subst he; simp [EqUpToRegions.refl]
          · simp [beq_false_of_ne he]
        · cases hw
      · simp only [Val.badBorrowShrResTy]
        by_cases he : ℓ = ℓ₀
        · subst he; simp [EqUpToRegions.refl]
        · simp [beq_false_of_ne he]
      · split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          simpa [Val.badBorrowShrResTy] using Val.mkSym_badBorrowShrResTy σ τ τ ℓ
        · cases hw
    · intro ℓ _ _ _ _ w₁ hw₁ _
      dsimp only at hw₁; split at hw₁
      · simp only [List.mem_singleton] at hw₁; subst hw₁
        exact Bool.eq_false_iff.mpr fun hm => by
          have h1 := hmk_lm ℓ
          have h2 := val_containsLoanMut_iff_countLoanMut_pos_dg.mp hm
          simp only [Val.countLoanMut] at h2; omega
      · cases hw₁
  | @sharedUnfold ρ τ ℓ₀ v_in A_in P_in _ hunf hfreshLoan hinner hdisjLoan ih =>
    intro hregs
    have hregs_in : ∀ ρ' ∈ τ.allRegions, ρ' ∈ regions := fun ρ' hρ' => hregs ρ' (by simp [Ty.allRegions, hρ'])
    obtain ⟨hih_v_out_lshr, hih_v_out_lmut, hih_v_out_env, hih_v_out_sym, _, _,
      hih_a_out_vals, hih_a_out_sym, hih_a_out_lm, hih_a_out_lshr, hih_canon, hih_a_out_mix⟩ := ih hregs_in
    obtain ⟨hbad_in, hbm_in⟩ := projOutputDag_canUnfoldShared_badInShared hunf hinner
    have hv_clean : v_in.badLoanShrClean = 0 := val_badLoanShrClean_eq_zero_of_lshr_zero_dg hih_v_out_lshr
    have hv_outer : v_in.outerLoanShr?.isNone = Bool.true :=
      Val.outerLoanShr?_isNone_iff.mpr fun ℓ' w' h => by
        have ht := hih_v_out_lshr ℓ'; rw [h] at ht; simp [Val.treeSum, fLoanShr] at ht
    have hv_lshr_z : ∀ ℓ', v_in.countLoanShr ℓ' = 0 := fun ℓ' => by
      rw [← treeSum_fLoanShr_eq_countLoanShr_dg]; exact hih_v_out_lshr ℓ'
    have hsum_add : ∀ (cnt : Val → Nat),
        (regions.map fun r => listSumCnt cnt ((if r == ρ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1)).sum =
        (regions.map fun r => if r == ρ then cnt (.loanShr ℓ₀ v_in) else 0).sum +
        (regions.map fun r => listSumCnt cnt (A_in r).1).sum := fun cnt => by
      simp only [listSumCnt_append_dg, list_map_add_sum_dg]
      congr 1; congr 1; apply List.map_congr_left; intro r _; split <;> simp [listSumCnt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ => rfl
    · exact fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · exact fun _ => ⟨by simp [Val.countSym], fun hp => by simp [Val.countSym] at hp⟩
    · exact fun _ => ⟨by simp [Val.countBorrowMut], fun hp => by simp [Val.countBorrowMut] at hp⟩
    · exact fun _ hp => by simp [Val.treeSum, fBorMut] at hp
    · intro r w hw
      dsimp only at hw; rcases List.mem_append.mp hw with hw_l | hw_in
      · split at hw_l
        · simp only [List.mem_singleton] at hw_l; subst hw_l
          refine .inr ⟨ℓ₀, v_in, rfl, hfreshLoan,
            by simp [Val.noStackedLoanShr, hv_outer, hih_v_out_env.1],
            by simp [Val.badLoanShrClean, hbad_in, hv_clean],
            hbm_in, fun ℓ' hc => ?_⟩
          have hs := projOutputDag_bsr_imp_lshr_pos hinner hregs_in hc
          dsimp only; rw [hsum_add]; omega
        · cases hw_l
      · rcases hih_a_out_vals r w hw_in with hlm | ⟨ℓ', v', hw', hfr, hnstk, hcl, hbm, hbsr⟩
        · exact .inl hlm
        · exact .inr ⟨ℓ', v', hw', hfr, hnstk, hcl, hbm, fun ℓ₁ hc => by
            have hs := hbsr ℓ₁ hc; dsimp only; rw [hsum_add]; omega⟩
    · intro σ'
      dsimp only; rw [hsum_add]
      obtain ⟨hle_v, hf_v⟩ := hih_v_out_sym σ'
      obtain ⟨hle_a, hf_a⟩ := hih_a_out_sym σ'
      by_cases hp_v : 1 ≤ v_in.countSym σ'
      · obtain ⟨hfr, ha0⟩ := hf_v hp_v
        have hsum_in : (regions.map fun r => listSumCnt (Val.countSym σ') (A_in r).1).sum = 0 :=
          regions_sum_listSumCnt_eq_zero_dg regions fun r _ w hw => listSumCnt_mem_eq_zero_dg (ha0 r) w hw
        have hle1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countSym σ' else 0).sum ≤ 1 := by
          have hle_ite := list_sum_ite_eq_le_one_dg ρ hnd (Val.countSym σ' (Val.loanShr ℓ₀ v_in))
          have hcnt : (Val.loanShr ℓ₀ v_in).countSym σ' = v_in.countSym σ' := rfl
          omega
        exact ⟨by omega, fun _ => ⟨hfr, rfl⟩⟩
      · have hz_v : (Val.loanShr ℓ₀ v_in).countSym σ' = 0 := by dsimp only [Val.countSym]; omega
        have hz_sum : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countSym σ' else 0).sum = 0 := by
          have hz' : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countSym σ' else 0) =
              regions.map (fun _ => 0) :=
            List.map_congr_left fun r _ => by split <;> simp [hz_v]
          rw [hz', list_map_zero_sum_dg]
        rw [hz_sum, Nat.zero_add]; exact ⟨hle_a, fun hp => ⟨(hf_a hp).1, rfl⟩⟩
    · intro ℓ
      dsimp only; rw [hsum_add]
      have hz' : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countLoanMut ℓ else 0) =
          regions.map (fun _ => 0) :=
        List.map_congr_left fun r _ => by split; exact (hih_v_out_lmut ℓ).2; rfl
      rw [hz', list_map_zero_sum_dg, Nat.zero_add]; exact hih_a_out_lm ℓ
    · intro ℓ
      dsimp only; rw [hsum_add]
      by_cases he : ℓ = ℓ₀
      · subst he
        have hsum_in : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_in r).1).sum = 0 :=
          regions_sum_listSumCnt_eq_zero_dg regions fun r _ w hw => by
            have hnl := not_absMapDag_containsLoan_imp_dg hdisjLoan.2.1 r w hw
            cases hc : w.countLoanShr ℓ with
            | zero => rfl
            | succ k =>
              have := val_containsLoan_of_containsLoanShr_dg
                ((Val.containsLoanShr_iff_countLoanShr_pos (v := w)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
              rw [hnl] at this; cases this
        have hle1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ v_in).countLoanShr ℓ else 0).sum ≤ 1 := by
          have hcnt : (Val.loanShr ℓ v_in).countLoanShr ℓ = 1 := by simp [Val.countLoanShr, hv_lshr_z ℓ]
          simpa [hcnt] using list_sum_ite_eq_le_one_dg ρ hnd 1
        exact ⟨by omega, fun _ => hfreshLoan⟩
      · have hz' : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countLoanShr ℓ else 0) =
            regions.map (fun _ => 0) :=
          List.map_congr_left fun r _ => by
            split; simp [Val.countLoanShr, beq_false_of_ne he, hv_lshr_z ℓ]; rfl
        rw [hz', list_map_zero_sum_dg, Nat.zero_add]; exact hih_a_out_lshr ℓ
    · intro ℓ
      dsimp only
      by_cases he : ℓ = ℓ₀
      · subst he
        refine ⟨τ, ?_, ?_, fun r w hw => ?_⟩
        · rw [hsum_add]
          have hz1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ v_in).badLoanShrTy ℓ τ else 0) =
              regions.map (fun _ => 0) :=
            List.map_congr_left fun r _ => by
              split
              · simp [Val.badLoanShrTy, decide_eq_true (projOutputDag_ty_eqUpToRegions hinner),
                  hih_v_out_env.2.2 ℓ τ]
              · rfl
          have hz2 : (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ) (A_in r).1).sum = 0 :=
            regions_sum_listSumCnt_eq_zero_dg regions fun r _ w hw =>
              val_badLoanShrTy_eq_zero_of_containsLoan_false_dg τ (not_absMapDag_containsLoan_imp_dg hdisjLoan.2.1 r w hw)
          rw [hz1, list_map_zero_sum_dg, hz2]
        · simp [Val.badBorrowShrResTy, EqUpToRegions.refl]
        · rcases List.mem_append.mp hw with hw_l | hw_in
          · split at hw_l
            · simp only [List.mem_singleton] at hw_l; subst hw_l
              change v_in.badBorrowShrResTy ℓ τ = 0
              exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg τ hdisjLoan.1
            · cases hw_l
          · exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_dg τ
              (not_absMapDag_containsLoan_imp_dg hdisjLoan.2.1 r w hw_in)
      · obtain ⟨τ_c, ha_in, hv_in, hbsr_in⟩ := hih_canon ℓ
        refine ⟨τ_c, ?_, ?_, fun r w hw => ?_⟩
        · rw [hsum_add]
          have hz1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).badLoanShrTy ℓ τ_c else 0) =
              regions.map (fun _ => 0) :=
            List.map_congr_left fun r _ => by
              split; simp [Val.badLoanShrTy, beq_false_of_ne he, hih_v_out_env.2.2 ℓ τ_c]; rfl
          rw [hz1, list_map_zero_sum_dg, Nat.zero_add, ha_in]
        · simp [Val.badBorrowShrResTy, beq_false_of_ne he]
        · rcases List.mem_append.mp hw with hw_l | hw_in
          · split at hw_l
            · simp only [List.mem_singleton] at hw_l; subst hw_l; exact hv_in
            · cases hw_l
          · exact hbsr_in r w hw_in
    · intro ℓ r₀ r₁ w₀ hw₀ w₁ hw₁ hs
      dsimp only at hw₀ hw₁
      rcases List.mem_append.mp hw₁ with hw₁_l | hw₁_in
      · split at hw₁_l
        · simp only [List.mem_singleton] at hw₁_l; subst hw₁_l
          exact Bool.eq_false_iff.mpr fun hm => by
            have h1 := (hih_v_out_lmut ℓ).2
            have h2 := (val_containsLoanMut_iff_countLoanMut_pos_dg (v := Val.loanShr ℓ₀ v_in)).mp hm
            simp only [Val.countLoanMut] at h2; omega
        · cases hw₁_l
      · rcases List.mem_append.mp hw₀ with hw₀_l | hw₀_in
        · split at hw₀_l
          · simp only [List.mem_singleton] at hw₀_l; subst hw₀_l
            have he : ℓ = ℓ₀ := by
              simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hs
              rcases hs with rfl | h_in
              · rfl
              · exfalso
                have hp := Val.containsLoanShr_iff_countLoanShr_pos.mp h_in
                have hz := hv_lshr_z ℓ; omega
            subst he
            exact Bool.eq_false_iff.mpr fun hm => by
              have hc := val_containsLoan_of_containsLoanMut_dg hm
              rw [not_absMapDag_containsLoan_imp_dg hdisjLoan.2.1 r₁ w₁ hw₁_in] at hc; cases hc
          · cases hw₀_l
        · exact hih_a_out_mix ℓ r₀ r₁ w₀ hw₀_in w₁ hw₁_in hs
  | @«mut» ρ τ σ ℓ₀ _ hfreshSym hfreshLoan =>
    intro _
    exact projOutDagWFInfo_mut_leaf hnd hfreshSym hfreshLoan
      (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun σ' => by simp only [Val.countSym]; by_cases he : σ = σ' <;> simp [he, Ne.symm])
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  | @refMutNested ρ' τ_in ℓ₀ σ _ _ _ hfreshLoan hfreshSym _ =>
    intro _
    exact projOutDagWFInfo_mut_leaf hnd hfreshSym hfreshLoan
      (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun σ' => by simp only [Val.countSym]; by_cases he : σ = σ' <;> simp [he, Ne.symm])
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  | @symProj τ σ _ _ hfresh _ _ =>
    intro _
    exact projOutDagWFInfo_sym_leaf hfresh (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
      ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun σ' => by simp only [Val.countSym]; by_cases he : σ = σ' <;> simp [he, Ne.symm])
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun r => by split <;> rfl)

private theorem projInputDag_vals_kinds {Ω : State} {r : RegionVar} {allowAny : Bool}
    {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    ∀ w ∈ dir ++ nest, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
  induction h with
  | ignore _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => intro _ hw; cases hw
  | @shared _ ℓ' τ' hnoBor =>
    intro w hw; simp only [List.append_nil, List.mem_singleton] at hw; subst hw
    exact .inr ⟨ℓ', τ', rfl, Ty.flatMut_of_hasBorrows_false hnoBor⟩
  | @sharedOpaque _ ℓ' ρ_b τ_b τ_in _ hflat _ _ _ =>
    intro w hw; simp only [List.append_nil] at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact .inr ⟨ℓ', τ_in, rfl, hflat⟩
    · cases hw
  | @sharedNested _ ℓ' ρ_b τ_b τ_in _ _ _ _ _ _ hunf _ _ _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw_l | hw_n
    · rcases List.mem_append.mp hw_l with hw_r | hw_d
      · split at hw_r
        · simp only [List.mem_singleton] at hw_r; subst hw_r
          exact .inr ⟨ℓ', τ_in, rfl, Ty.canUnfoldShared_flatMut hunf⟩
        · cases hw_r
      · exact ih w (List.mem_append_left _ hw_d)
    · exact ih w (List.mem_append_right _ hw_n)
  | @«mut» allowAny' ℓ' _ τ' _ =>
    intro w hw
    cases allowAny' <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil, List.mem_singleton] at hw <;>
      (subst hw; exact .inl ⟨ℓ', τ', rfl⟩)
  | pair _ _ ih₀ ih₁ =>
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact ih₀ w (List.mem_append_left _ ha)
    · exact ih₁ w (List.mem_append_left _ hb)
    · exact ih₀ w (List.mem_append_right _ ha)
    · exact ih₁ w (List.mem_append_right _ hb)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @mutNested allowAny' ℓ' v_in ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    intro w hw
    by_cases hre : r = ρ'
    · have hbeq : (r == ρ') = Bool.true := beq_iff_eq.mpr hre
      cases allowAny' <;>
        simp only [hbeq, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ↓reduceIte,
          Bool.false_eq_true, List.nil_append, List.append_nil, List.mem_singleton] at hw <;>
        (subst hw; exact .inl ⟨ℓ', τ_in, rfl⟩)
    · have hbeq : (r == ρ') = Bool.false := beq_false_of_ne hre
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
      exact ih w hw

private theorem projInputsDag_vals_kinds {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    ∀ w ∈ dir ++ nest, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
  induction h with
  | nil => intro _ hw; cases hw
  | cons hh _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact projInputDag_vals_kinds hh w (List.mem_append_left _ ha)
    · exact ih w (List.mem_append_left _ hb)
    · exact projInputDag_vals_kinds hh w (List.mem_append_right _ ha)
    · exact ih w (List.mem_append_right _ hb)

private def countBorrowMutAtDag (r : RegionVar) (ℓ : Loan) : Val → Ty → Nat
  | .pair v₀ v₁, .pair τ₀ τ₁ => countBorrowMutAtDag r ℓ v₀ τ₀ + countBorrowMutAtDag r ℓ v₁ τ₁
  | .left v₀ _, .sum τ₀ _ => countBorrowMutAtDag r ℓ v₀ τ₀
  | .right v₁ _, .sum _ τ₁ => countBorrowMutAtDag r ℓ v₁ τ₁
  | .borrowMut ℓ' v_in, .refMut ρ' τ_in =>
      (if r == ρ' && ℓ == ℓ' then 1 else 0) + countBorrowMutAtDag r ℓ v_in τ_in
  | _, _ => 0

private theorem sum_countBorrowMutAtDag_le {regions : List RegionVar} (hnd : regions.Nodup) (ℓ : Loan) :
    ∀ (v : Val) (τ : Ty), (regions.map fun r => countBorrowMutAtDag r ℓ v τ).sum ≤ v.countBorrowMut ℓ := by
  intro v
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ; cases τ with
    | pair τ₀ τ₁ =>
      have h₀ := ih₀ τ₀; have h₁ := ih₁ τ₁
      have hsplit := list_map_add_sum_dg regions (fun r => countBorrowMutAtDag r ℓ v₀ τ₀) (fun r => countBorrowMutAtDag r ℓ v₁ τ₁)
      dsimp only [countBorrowMutAtDag, Val.countBorrowMut]; rw [hsplit]; omega
    | _ => simp [countBorrowMutAtDag, list_map_zero_sum_dg]
  | left v₀ _ ih =>
    intro τ; cases τ with | sum τ₀ _ => exact ih τ₀ | _ => simp [countBorrowMutAtDag, list_map_zero_sum_dg]
  | right v₁ _ ih =>
    intro τ; cases τ with | sum _ τ₁ => exact ih τ₁ | _ => simp [countBorrowMutAtDag, list_map_zero_sum_dg]
  | borrowMut ℓ' v_in ih =>
    intro τ; cases τ with
    | refMut ρ' τ_in =>
      have ih' := ih τ_in
      have hsplit := list_map_add_sum_dg regions
        (fun r => if r == ρ' && ℓ == ℓ' then 1 else 0) (fun r => countBorrowMutAtDag r ℓ v_in τ_in)
      have hite : (regions.map fun r => if r == ρ' && ℓ == ℓ' then 1 else 0).sum ≤
          if ℓ == ℓ' then 1 else 0 := by
        cases hℓ : (ℓ == ℓ')
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [list_map_zero_sum_dg]; exact Nat.zero_le _
        · simpa [hℓ] using list_sum_ite_eq_le_one_dg ρ' hnd 1
      dsimp only [countBorrowMutAtDag, Val.countBorrowMut]; rw [hsplit]; omega
    | _ => simp [countBorrowMutAtDag, list_map_zero_sum_dg]
  | _ => intro τ; simp [countBorrowMutAtDag, list_map_zero_sum_dg]

private theorem projInputDag_listSumCnt_countBorrowMut_zero_of_hasMutBorrows_false
    {Ω : State} {r : RegionVar} (ℓ : Loan) :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.hasMutBorrows = Bool.false → ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      listSumCnt (Val.countBorrowMut ℓ) (dir ++ nest) = 0 := by
  intro allowAny v τ dir nest projs pipe hnm h
  induction h with
  | ignore _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => simp [listSumCnt]
  | shared _ => simp [listSumCnt, Val.countBorrowMut]
  | sharedOpaque _ _ _ _ _ => split <;> simp [listSumCnt, Val.countBorrowMut]
  | «mut» _ | mutNested _ _ _ _ _ => simp [Ty.hasMutBorrows] at hnm
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    have h0 := ih₀ hnm.1; have h1 := ih₁ hnm.2
    simp only [listSumCnt, List.map_append, List.sum_append] at h0 h1 ⊢; omega
  | sumLeft _ _ _ ih => simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm; exact ih hnm.1
  | sumRight _ _ _ ih => simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm; exact ih hnm.2
  | sharedNested _ hunf _ _ _ ih =>
    have h0 := ih (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    simp only [listSumCnt, List.map_append, List.sum_append] at h0 ⊢
    split <;> simp [Val.countBorrowMut] <;> omega

private theorem projInputDag_listSumCnt_countBorrowMut_le {Ω : State} {r : RegionVar}
    (ℓ : Loan) {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    listSumCnt (Val.countBorrowMut ℓ) (dir ++ nest) ≤ countBorrowMutAtDag r ℓ v τ := by
  induction h with
  | ignore _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => simp [listSumCnt]
  | shared _ => simp [listSumCnt, Val.countBorrowMut]
  | sharedOpaque _ _ _ _ _ => split <;> simp [listSumCnt, Val.countBorrowMut]
  | sharedNested _ hunf _ _ hinner _ =>
    have h0 := projInputDag_listSumCnt_countBorrowMut_zero_of_hasMutBorrows_false ℓ
      (Ty.canUnfoldShared_hasMutBorrows_false hunf) hinner
    simp only [listSumCnt, List.map_append, List.sum_append] at h0 ⊢
    split <;> simp [Val.countBorrowMut] <;> omega
  | pair _ _ ih₀ ih₁ =>
    simp only [listSumCnt, List.map_append, List.sum_append] at ih₀ ih₁ ⊢
    dsimp only [countBorrowMutAtDag]; omega
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @«mut» allowAny' ℓ₀ _ _ _ =>
    dsimp only [countBorrowMutAtDag, listSumCnt]
    cases allowAny' <;> by_cases hℓ : ℓ == ℓ₀ <;> simp [hℓ, Val.countBorrowMut]
  | @mutNested allowAny' ℓ₀ v_in ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    dsimp only [countBorrowMutAtDag, listSumCnt]
    by_cases hre : r = ρ'
    · have hbeq : (r == ρ') = Bool.true := beq_iff_eq.mpr hre
      cases allowAny' <;> by_cases hℓ : ℓ == ℓ₀ <;>
        simp [hbeq, hℓ, Val.countBorrowMut] <;> omega
    · have hbeq : (r == ρ') = Bool.false := beq_false_of_ne hre
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.nil_append, Nat.zero_add]
      simpa [listSumCnt] using ih

private theorem projInputsDag_sum_countBorrowMut_le {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ {vs : List Val} {τs : List Ty}
      {A_dir A_nest : RegionVar → List Val} {P_m P_p : RegionVar → List AbsProj},
      (∀ r ∈ regions, ProjInputsDag Ω r vs τs (A_dir r) (A_nest r) (P_m r) (P_p r)) →
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_dir r ++ A_nest r)).sum ≤
        (vs.map (Val.countBorrowMut ℓ)).sum := by
  intro vs τs A_dir A_nest P_m P_p hpis
  have h1 : ∀ r ∈ regions, listSumCnt (Val.countBorrowMut ℓ) (A_dir r ++ A_nest r) ≤
      (List.zipWith (countBorrowMutAtDag r ℓ) vs τs).sum := fun r hr => by
    have aux : ∀ vs' τs' dir nest projs pipe,
        ProjInputsDag Ω r vs' τs' dir nest projs pipe →
        listSumCnt (Val.countBorrowMut ℓ) (dir ++ nest) ≤ (List.zipWith (countBorrowMutAtDag r ℓ) vs' τs').sum := by
      intro vs' τs' dir nest projs pipe hrp
      induction hrp with
      | nil => simp [listSumCnt]
      | cons hh _ ih =>
        have hhd := projInputDag_listSumCnt_countBorrowMut_le ℓ hh
        simp only [listSumCnt, List.map_append, List.sum_append, List.zipWith_cons_cons, List.sum_cons] at hhd ih ⊢
        omega
    exact aux vs τs (A_dir r) (A_nest r) (P_m r) (P_p r) (hpis r hr)
  have hsum_le : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_dir r ++ A_nest r)).sum ≤
      (regions.map fun r => (List.zipWith (countBorrowMutAtDag r ℓ) vs τs).sum).sum := by
    clear hnd hpis
    induction regions with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h1 r (.head _); have hb := ih (fun r' hr' => h1 r' (.tail _ hr')); omega
  have hswap : (regions.map fun r => (List.zipWith (countBorrowMutAtDag r ℓ) vs τs).sum).sum ≤
      (vs.map (Val.countBorrowMut ℓ)).sum := by
    clear h1 hpis hsum_le
    induction vs generalizing τs with
    | nil => simp [list_map_zero_sum_dg]
    | cons v vs ih =>
      cases τs with
      | nil => simp [list_map_zero_sum_dg]
      | cons τ τs =>
        have hhd := sum_countBorrowMutAtDag_le hnd ℓ v τ
        have htl := @ih τs
        have hsplit : (regions.map fun r => countBorrowMutAtDag r ℓ v τ + (List.zipWith (countBorrowMutAtDag r ℓ) vs τs).sum).sum =
            (regions.map fun r => countBorrowMutAtDag r ℓ v τ).sum +
            (regions.map fun r => (List.zipWith (countBorrowMutAtDag r ℓ) vs τs).sum).sum := by
          clear hnd hhd htl ih; induction regions with
          | nil => rfl
          | cons r rs ihr => simp only [List.map_cons, List.sum_cons]; rw [ihr]; omega
        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
        rw [hsplit]; omega
  exact Nat.le_trans hsum_le hswap

private theorem projInputDag_badBorrowShrResTy_zero {Ω : State} {r : RegionVar}
    {ℓ : Loan} {τ_ref : Ty} (hΩ : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      v.badBorrowShrResTy ℓ τ_ref = 0 → ∀ w ∈ dir ++ nest, w.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro allowAny v τ dir nest projs pipe h hv
  induction h with
  | ignore _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => intro _ hw; cases hw
  | @shared _ ℓ' τ' _ => intro w hw; simp only [List.append_nil, List.mem_singleton] at hw; subst hw; exact hv
  | @sharedOpaque _ ℓ' ρ_b τ_b τ_in _ _ _ heq _ =>
    intro w hw; simp only [List.append_nil] at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      simp only [Val.badBorrowShrResTy] at hv ⊢
      by_cases hℓ : (ℓ == ℓ') = Bool.true
      · simp only [hℓ, Bool.true_and] at hv ⊢
        cases hdec : decide (EqUpToRegions τ_b τ_ref)
        · simp [hdec] at hv
        · simp [decide_eq_true (EqUpToRegions.trans heq.symm (of_decide_eq_true hdec))]
      · simp [Bool.eq_false_iff.mpr hℓ]
    · cases hw
  | @sharedNested _ ℓ' ρ_b τ_b τ_in v_shr _ _ _ _ _ hunf heq hfind _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw_l | hw_n
    · rcases List.mem_append.mp hw_l with hw_r | hw_d
      · split at hw_r
        · simp only [List.mem_singleton] at hw_r; subst hw_r
          simp only [Val.badBorrowShrResTy] at hv ⊢
          by_cases hℓ : (ℓ == ℓ') = Bool.true
          · simp only [hℓ, Bool.true_and] at hv ⊢
            cases hdec : decide (EqUpToRegions τ_b τ_ref)
            · simp [hdec] at hv
            · simp [decide_eq_true (EqUpToRegions.trans heq.symm (of_decide_eq_true hdec))]
          · simp [Bool.eq_false_iff.mpr hℓ]
        · cases hw_r
      · exact ih (isZeroOf_badBorrowShrResTy_of_findSharedLoanVal?_dg hΩ hfind) w (List.mem_append_left _ hw_d)
    · exact ih (isZeroOf_badBorrowShrResTy_of_findSharedLoanVal?_dg hΩ hfind) w (List.mem_append_right _ hw_n)
  | @«mut» allowAny' ℓ' _ τ' _ =>
    intro w hw
    cases allowAny' <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil, List.mem_singleton] at hw <;>
      (subst hw; rfl)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.badBorrowShrResTy] at hv
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact ih₀ (by omega) w (List.mem_append_left _ ha)
    · exact ih₁ (by omega) w (List.mem_append_left _ hb)
    · exact ih₀ (by omega) w (List.mem_append_right _ ha)
    · exact ih₁ (by omega) w (List.mem_append_right _ hb)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hv
  | @mutNested allowAny' ℓ' v_in ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    intro w hw
    by_cases hre : r = ρ'
    · have hbeq : (r == ρ') = Bool.true := beq_iff_eq.mpr hre
      cases allowAny' <;>
        simp only [hbeq, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ↓reduceIte,
          Bool.false_eq_true, List.nil_append, List.append_nil, List.mem_singleton] at hw <;>
        (subst hw; rfl)
    · have hbeq : (r == ρ') = Bool.false := beq_false_of_ne hre
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
      exact ih (by simpa [Val.badBorrowShrResTy] using hv) w hw

private theorem projInputsDag_badBorrowShrResTy_zero {Ω : State} {r : RegionVar}
    {ℓ : Loan} {τ_ref : Ty} (hΩ : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsDag Ω r vs τs dir nest projs pipe →
      (∀ v ∈ vs, v.badBorrowShrResTy ℓ τ_ref = 0) →
      ∀ w ∈ dir ++ nest, w.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro vs τs dir nest projs pipe h hvs
  induction h with
  | nil => intro _ hw; cases hw
  | cons hh _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact projInputDag_badBorrowShrResTy_zero hΩ hh (hvs _ (.head _)) w (List.mem_append_left _ ha)
    · exact ih (fun v hv => hvs v (.tail _ hv)) w (List.mem_append_left _ hb)
    · exact projInputDag_badBorrowShrResTy_zero hΩ hh (hvs _ (.head _)) w (List.mem_append_right _ ha)
    · exact ih (fun v hv => hvs v (.tail _ hv)) w (List.mem_append_right _ hb)

private theorem a_in_kind_zero_counts_dg {w : Val}
    (h : (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨ (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true)) :
    (∀ σ, w.countSym σ = 0) ∧ (∀ ℓ, w.countLoanMut ℓ = 0) ∧
    (∀ ℓ, w.countLoanShr ℓ = 0) ∧ (∀ ℓ τ_ref, w.badLoanShrTy ℓ τ_ref = 0) := by
  rcases h with ⟨ℓ', τ', rfl⟩ | ⟨ℓ', τ', rfl, _⟩ <;>
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem argVals_sum_countBorrowMut_eq_zero_of_no_loan_dg (ℓ : Loan) :
    ∀ {argVals : List Val},
      (∀ v ∈ argVals, v.containsLoan ℓ = Bool.false) →
      (argVals.map (Val.countBorrowMut ℓ)).sum = 0
  | [], _ => rfl
  | v :: vs, h => by
    have hv_z : v.countBorrowMut ℓ = 0 := by
      cases hc : v.countBorrowMut ℓ with
      | zero => rfl
      | succ k =>
        have hc' := val_containsLoan_of_containsBorrowMut_dg
          ((Val.containsBorrowMut_iff_countBorrowMut_pos (v := v)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
        rw [h v (.head _)] at hc'; cases hc'
    simp [hv_z, argVals_sum_countBorrowMut_eq_zero_of_no_loan_dg ℓ (fun v' hv' => h v' (.tail _ hv'))]

private theorem InstSigDag.wfInfo {Ω_n : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω_n regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ absSumCnt (Val.countSym σ) As = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false) ∧
    ((As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0))) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, ∃ τ_c, absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0 ∧ v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (IsZeroOf (Val.badBorrowShrResTy ℓ τ_c) Ω_n → (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0) →
        ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_ref = 0) ∧
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → v_out.badBorrowShrResTy ℓ τ_ref = 0)) ∧
    (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_n.containsLoanShr ℓ) ∧
    (∀ ℓ A₀, A₀ ∈ As → ∀ A₁, A₁ ∈ As → ∀ w₀ ∈ A₀.vals, ∀ w₁ ∈ A₁.vals,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  have habs_nodup := InstSigDag.abs_nodup hinst
  have habs_fresh := InstSigDag.freshAbs hinst
  cases hinst with
  | @mk A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ _ _ hnd _ _ _ _
      _ hin hA_in_eq hout hshr hdisj _ _ _ _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId _ _ hnoStaticReg _ _ =>
    let regions' := regions ++ [staticRegion]
    have hnd' : regions'.Nodup := nodup_append_staticRegion hnd hnoStaticReg
    have hret_regs' : ∀ ρ ∈ retTy.allRegions, ρ ∈ regions' :=
      mem_append_staticRegion_of_nonStaticRegions hret_regs
    have hnoStaticMem : staticRegion ∉ regions := fun hm => by
      have hc := List.contains_iff_mem.mpr hm; rw [hnoStaticReg] at hc; cases hc
    let A_in_d' : RegionVar → List Val := fun r => if regions.contains r then A_in_dir r else []
    let A_in_n' : RegionVar → List Val := fun r => if regions.contains r then A_in_nest r else []
    obtain ⟨hinfo_v_out_lshr, hinfo_v_out_lmut, hinfo_v_out_env, hinfo_v_out_sym, hinfo_v_out_bm,
      hinfo_v_out_fbor, hinfo_a_out_vals, hinfo_a_out_sym, hinfo_a_out_lm, hinfo_a_out_lshr,
      hinfo_canon, hinfo_a_out_mix⟩ := ProjOutputDag.wfInfo hnd' hout hret_regs'
    have hAs_mem : ∀ A ∈ buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1,
        A.vals = [] ∨ ∃ r ∈ regions', A.vals = (A_in_d' r ++ A_in_n' r) ++ (A_out r).1 := fun A hA => by
      rcases List.mem_append.mp hA with hA_fin | hA_st
      · rcases buildDagAbsList_mem_cases hA_fin with ⟨ρ, _, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
        · exact .inl rfl
        · refine .inr ⟨ρ, List.mem_append_left _ hρ, ?_⟩
          dsimp only [A_in_d', A_in_n']; simp [hρ, hA_in_eq ρ hρ]
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
        refine .inr ⟨staticRegion, List.mem_append_right _ List.mem_cons_self, ?_⟩
        dsimp only [A_in_d', A_in_n']; simp [hnoStaticMem]
    have hAs_sum : ∀ cnt, absSumCnt cnt (buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy)
        absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++ mkStaticOutAbs staticId (A_out staticRegion).1) =
        (regions'.map fun r => listSumCnt cnt ((A_in_d' r ++ A_in_n' r) ++ (A_out r).1)).sum := fun cnt => by
      have habs_app : ∀ (xs ys : List RegionAbs), absSumCnt cnt (xs ++ ys) = absSumCnt cnt xs + absSumCnt cnt ys :=
        fun xs ys => by simp [absSumCnt, List.map_append, List.sum_append]
      rw [habs_app, absSumCnt_buildDagAbsList_dg, absSumCnt_mkStaticOutAbs_eq]
      simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      congr 1
      · congr 1; apply List.map_congr_left; intro r hr
        dsimp only [A_in_d', A_in_n']; simp [hr, hA_in_eq r hr]
      · dsimp only [A_in_d', A_in_n']; simp [hnoStaticMem]
    have h_in_kind : ∀ r ∈ regions', ∀ w ∈ A_in_d' r ++ A_in_n' r,
        (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨ (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
      intro r hr w hw
      rcases List.mem_append.mp hr with hr_reg | hr_st
      · dsimp only [A_in_d', A_in_n'] at hw; simp only [List.contains_iff_mem.mpr hr_reg, ↓reduceIte] at hw
        exact projInputsDag_vals_kinds (hin r hr_reg) w hw
      · rw [List.mem_singleton.mp hr_st] at hw
        dsimp only [A_in_d', A_in_n'] at hw; simp [hnoStaticMem] at hw
    have h_in_bm : ∀ ℓ, (regions'.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_d' r ++ A_in_n' r)).sum ≤
        (argVals.map (Val.countBorrowMut ℓ)).sum := fun ℓ => by
      have heq_sum : (regions'.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_d' r ++ A_in_n' r)).sum =
          (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_dir r ++ A_in_nest r)).sum := by
        simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hst0 : listSumCnt (Val.countBorrowMut ℓ) (A_in_d' staticRegion ++ A_in_n' staticRegion) = 0 := by
          dsimp only [A_in_d', A_in_n']; simp [hnoStaticMem, listSumCnt]
        rw [hst0, Nat.add_zero]
        congr 1; apply List.map_congr_left; intro r hr; dsimp only [A_in_d', A_in_n']; simp [hr]
      rw [heq_sum]
      exact projInputsDag_sum_countBorrowMut_le hnd ℓ hin
    have h_in_bad : ∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
        (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
        ∀ r ∈ regions', ∀ w ∈ A_in_d' r ++ A_in_n' r, w.badBorrowShrResTy ℓ τ_ref = 0 := by
      intro ℓ τ_ref hz hvs r hr w hw
      rcases List.mem_append.mp hr with hr_reg | hr_st
      · dsimp only [A_in_d', A_in_n'] at hw; simp only [List.contains_iff_mem.mpr hr_reg, ↓reduceIte] at hw
        exact projInputsDag_badBorrowShrResTy_zero hz (hin r hr_reg) hvs w hw
      · rw [List.mem_singleton.mp hr_st] at hw
        dsimp only [A_in_d', A_in_n'] at hw; simp [hnoStaticMem] at hw
    have hin_z : ∀ (cnt : Val → Nat), (∀ r ∈ regions', ∀ w ∈ A_in_d' r ++ A_in_n' r, cnt w = 0) →
        ∀ f_as : RegionVar → List Val,
        (regions'.map fun r => listSumCnt cnt ((A_in_d' r ++ A_in_n' r) ++ f_as r)).sum =
        (regions'.map fun r => listSumCnt cnt (f_as r)).sum := fun cnt hzero f_as => by
      have h1 : (regions'.map fun r => listSumCnt cnt ((A_in_d' r ++ A_in_n' r) ++ f_as r)) =
          regions'.map (fun r => listSumCnt cnt (A_in_d' r ++ A_in_n' r) + listSumCnt cnt (f_as r)) :=
        List.map_congr_left fun r _ => listSumCnt_append_dg cnt _ _
      rw [h1, list_map_add_sum_dg, regions_sum_listSumCnt_eq_zero_dg regions' hzero, Nat.zero_add]
    have ha_sym_z : ∀ σ, (regions'.map fun r => listSumCnt (Val.countSym σ) ((A_in_d' r ++ A_in_n' r) ++ (A_out r).1)).sum =
        (regions'.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum := fun σ =>
      hin_z (Val.countSym σ) (fun r hr w hw => (a_in_kind_zero_counts_dg (h_in_kind r hr w hw)).1 σ) _
    have ha_lm_z : ∀ ℓ, (regions'.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A_in_d' r ++ A_in_n' r) ++ (A_out r).1)).sum =
        (regions'.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum := fun ℓ =>
      hin_z (Val.countLoanMut ℓ) (fun r hr w hw => (a_in_kind_zero_counts_dg (h_in_kind r hr w hw)).2.1 ℓ) _
    have ha_lshr_z : ∀ ℓ, (regions'.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A_in_d' r ++ A_in_n' r) ++ (A_out r).1)).sum =
        (regions'.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum := fun ℓ =>
      hin_z (Val.countLoanShr ℓ) (fun r hr w hw => (a_in_kind_zero_counts_dg (h_in_kind r hr w hw)).2.2.1 ℓ) _
    have ha_bad_z : ∀ ℓ τ_c, (regions'.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) ((A_in_d' r ++ A_in_n' r) ++ (A_out r).1)).sum =
        (regions'.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum := fun ℓ τ_c =>
      hin_z (Val.badLoanShrTy ℓ τ_c) (fun r hr w hw => (a_in_kind_zero_counts_dg (h_in_kind r hr w hw)).2.2.2 ℓ τ_c) _
    have ha_bm_z : ∀ ℓ, (regions'.map fun r => listSumCnt (Val.countBorrowMut ℓ) ((A_in_d' r ++ A_in_n' r) ++ (A_out r).1)).sum =
        (regions'.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_d' r ++ A_in_n' r)).sum := fun ℓ => by
      simp only [listSumCnt_append_dg, list_map_add_sum_dg]
      have hz : (regions'.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_out r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_dg regions' fun r _ w hw => by
          rcases hinfo_a_out_vals r w hw with ⟨_, _, rfl, _⟩ | ⟨_, v_in, rfl, _, _, _, hbm, _⟩
          · rfl
          · exact hbm ℓ
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hinfo_v_out_lshr
    · exact hinfo_v_out_lmut
    · exact hinfo_v_out_env
    · exact fun σ => ⟨(hinfo_v_out_sym σ).1, fun hp =>
        let ⟨hfr, h0⟩ := (hinfo_v_out_sym σ).2 hp
        ⟨hfr, by rw [hAs_sum, ha_sym_z]; exact regions_sum_listSumCnt_eq_zero_dg regions' fun r _ w hw => listSumCnt_mem_eq_zero_dg (h0 r) w hw⟩⟩
    · intro ℓ
      refine ⟨(hinfo_v_out_bm ℓ).1, fun hp => ?_⟩
      obtain ⟨hfr, _⟩ := (hinfo_v_out_bm ℓ).2 hp
      refine ⟨hfr, ?_⟩
      rw [hAs_sum, ha_bm_z]
      have hlo : v_out.containsLoan ℓ = Bool.true :=
        val_containsLoan_of_containsBorrowMut_dg (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hp)
      have hz_args := argVals_sum_countBorrowMut_eq_zero_of_no_loan_dg ℓ
        fun v hv => hdisj v hv ℓ (.inl hlo)
      have hle := h_in_bm ℓ; omega
    · intro ℓ hp
      obtain ⟨hfr, ha⟩ := hinfo_v_out_fbor ℓ hp
      refine ⟨hfr, fun A hA w hw => ?_⟩
      rcases hAs_mem A hA with hnil | ⟨r, hr, hvals⟩
      · rw [hnil] at hw; cases hw
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with h_in | h_out
        · rcases h_in_kind r hr w h_in with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> rfl
        · exact ha r w h_out
    · exact ⟨habs_nodup, habs_fresh⟩
    · intro A hA w hw
      rcases hAs_mem A hA with hnil | ⟨r, hr, hvals⟩
      · rw [hnil] at hw; cases hw
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with h_in | h_out
        · rcases h_in_kind r hr w h_in with hbm | hbs
          · exact .inl hbm
          · exact .inr (.inl hbs)
        · rcases hinfo_a_out_vals r w h_out with hlm | ⟨ℓ, v_in, rfl, hfr, hnstk, hcl, hbm, _⟩
          · exact .inr (.inr (.inl hlm))
          · exact .inr (.inr (.inr ⟨ℓ, v_in, rfl, hfr, hnstk, hcl, hbm⟩))
    · exact fun σ => by rw [hAs_sum, ha_sym_z]; exact hinfo_a_out_sym σ
    · exact fun ℓ => by rw [hAs_sum, ha_lm_z]; exact hinfo_a_out_lm ℓ
    · exact fun ℓ => by rw [hAs_sum, ha_bm_z]; exact h_in_bm ℓ
    · intro ℓ
      rw [hAs_sum, ha_lshr_z]
      refine ⟨(hinfo_a_out_lshr ℓ).1, fun hp => ⟨(hinfo_a_out_lshr ℓ).2 hp, ?_⟩⟩
      rw [hAs_sum, ha_bm_z]
      obtain ⟨r, _, hrp⟩ := exists_mem_of_sum_map_pos_dg hp
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_sum_map_pos_dg hrp
      have hlo : AbsMapDag.containsLoan A_out ℓ :=
        ⟨r, .inl ⟨w, hw, val_containsLoan_of_containsLoanShr_dg (Val.containsLoanShr_iff_countLoanShr_pos.mpr hwp)⟩⟩
      have harg_z := argVals_sum_countBorrowMut_eq_zero_of_no_loan_dg ℓ
        fun v hv => hdisj v hv ℓ (.inr (.inl hlo))
      have hle := h_in_bm ℓ; omega
    · intro ℓ
      obtain ⟨τ_c, ha_c, hv_c, hbsr_c⟩ := hinfo_canon ℓ
      refine ⟨τ_c, ?_, hv_c, fun hz hvs A hA w hw => ?_⟩
      · rw [hAs_sum, ha_bad_z]; exact ha_c
      · rcases hAs_mem A hA with hnil | ⟨r, hr, hvals⟩
        · rw [hnil] at hw; cases hw
        · rw [hvals] at hw
          rcases List.mem_append.mp hw with h_in | h_out
          · exact h_in_bad ℓ τ_c hz hvs r hr w h_in
          · exact hbsr_c r w h_out
    · intro ℓ τ_ref hz hvs
      refine ⟨fun hz_lshr A hA w hw => ?_, fun hz_lshr => ?_⟩
      · rcases hAs_mem A hA with hnil | ⟨r, hr, hvals⟩
        · rw [hnil] at hw; cases hw
        · rw [hvals] at hw
          rcases List.mem_append.mp hw with h_in | h_out
          · exact h_in_bad ℓ τ_ref hz hvs r hr w h_in
          · rcases hinfo_a_out_vals r w h_out with ⟨_, _, rfl, _⟩ | ⟨ℓ', v_in, rfl, _, _, _, _, hbsr⟩
            · rfl
            · cases hc : v_in.containsBorrowShrRes ℓ
              · change v_in.badBorrowShrResTy ℓ τ_ref = 0
                have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_ref v_in
                have hz := val_countBorrowShrRes_eq_zero_of_false_dg hc
                omega
              · exfalso
                have hpos := hbsr ℓ hc
                rw [hAs_sum, ha_lshr_z] at hz_lshr; omega
      · cases hc : v_out.containsBorrowShrRes ℓ
        · exact Nat.eq_zero_of_le_zero (by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_ref v_out
            have := val_countBorrowShrRes_eq_zero_of_false_dg hc; omega)
        · exfalso
          have hpos := projOutputDag_bsr_imp_lshr_pos hout hret_regs' hc
          rw [hAs_sum, ha_lshr_z] at hz_lshr; omega
    · exact fun v hv ℓ hc => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hc
        exact containsLoanShr_of_lookup_loanShr_dg hl
    · intro ℓ A₀ hA₀ A₁ hA₁ w₀ hw₀ w₁ hw₁ hs
      rcases hAs_mem A₀ hA₀ with hnil₀ | ⟨r₀, hr₀, hvals₀⟩
      · rw [hnil₀] at hw₀; cases hw₀
      · rcases hAs_mem A₁ hA₁ with hnil₁ | ⟨r₁, hr₁, hvals₁⟩
        · rw [hnil₁] at hw₁; cases hw₁
        · rw [hvals₀] at hw₀; rw [hvals₁] at hw₁
          rcases List.mem_append.mp hw₀ with h_in₀ | h_out₀
          · exfalso; rcases h_in_kind r₀ hr₀ w₀ h_in₀ with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;>
              simp [Val.containsLoanShr] at hs
          · rcases List.mem_append.mp hw₁ with h_in₁ | h_out₁
            · rcases h_in_kind r₁ hr₁ w₁ h_in₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> rfl
            · exact hinfo_a_out_mix ℓ r₀ r₁ w₀ h_out₀ w₁ h_out₁ hs

theorem InstSigDag.preserves_uniqueLoanShr {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hu : Ω.UniqueLoanShr) :
    (Ω.pushAbsList As).UniqueLoanShr := fun ℓ => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, has_lshr, _, _, _, _⟩ := InstSigDag.wfInfo hinst hret_regs
  exact atMostOneOf_pushAbsList_dg (hu ℓ) (has_lshr ℓ).1 fun hp =>
    isZeroOf_countLoanShr_of_freshLoan ((has_lshr ℓ).2 hp).1

theorem InstSigDag.preserves_loanShrClean {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hclean : Ω.LoanShrClean) :
    (Ω.pushAbsList As).LoanShrClean := by
  obtain ⟨_, _, _, _, _, _, _, has_vals, _, _, _, _, _, _, _, _⟩ := InstSigDag.wfInfo hinst hret_regs
  refine ⟨hclean.1, ?_⟩
  change absSumCnt Val.badLoanShrClean (Ω.abs ++ As) = 0
  simp only [absSumCnt, List.map_append, List.sum_append]
  have ha : (As.map fun A => listSumCnt Val.badLoanShrClean A.vals).sum = 0 :=
    absSumCnt_eq_zero_of_all_zero_dg fun B hB w hw => by
      rcases has_vals B hB w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, _, hcl, _⟩
      · rfl
      · rfl
      · rfl
      · exact hcl
  change absSumCnt Val.badLoanShrClean Ω.abs + (As.map fun A => listSumCnt Val.badLoanShrClean A.vals).sum = 0
  rw [hclean.2, ha]

private theorem absNoNestedRef_of_countBorrowMut_zero_dg :
    ∀ {v : Val}, (∀ ℓ', v.countBorrowMut ℓ' = 0) → absValNoNestedRef v = Bool.true
  | .borrowMut ℓ' _, h => by have := h ℓ'; simp [Val.countBorrowMut] at this
  | .left v₀ _, h | .right v₀ _, h | .loanShr _ v₀, h =>
    absNoNestedRef_of_countBorrowMut_zero_dg (v := v₀) h
  | .pair v₀ v₁, h => by
    simp only [absValNoNestedRef, Bool.and_eq_true]
    exact ⟨absNoNestedRef_of_countBorrowMut_zero_dg (v := v₀) fun ℓ' => by
        have := h ℓ'; simp [Val.countBorrowMut] at this; omega,
      absNoNestedRef_of_countBorrowMut_zero_dg (v := v₁) fun ℓ' => by
        have := h ℓ'; simp [Val.countBorrowMut] at this; omega⟩
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .bot _, _ => rfl

theorem InstSigDag.preserves_absNoNestedRef {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (habs_nr : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) :
    ∀ A ∈ (Ω.pushAbsList As).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := by
  obtain ⟨_, _, _, _, _, _, _, has_vals, _, _, _, _, _, _, _, _⟩ := InstSigDag.wfInfo hinst hret_regs
  intro A hA w hw
  rcases List.mem_append.mp hA with hΩ | hAs
  · exact habs_nr A hΩ w hw
  · rcases has_vals A hAs w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, _, _, hbm⟩
    · rfl
    · rfl
    · rfl
    · exact absNoNestedRef_of_countBorrowMut_zero_dg hbm

private theorem instSigDag_noMixedLoans {Ω : State} {argVals : List Val}
    {As : List RegionAbs}
    (hΩ : PartialStateWF Ω)
    (has_lm : ∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω.FreshLoan ℓ))
    (has_bm : ∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum)
    (has_lshr : ∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0))
    (has_mix : ∀ ℓ A₀, A₀ ∈ As → ∀ A₁, A₁ ∈ As → ∀ w₀ ∈ A₀.vals, ∀ w₁ ∈ A₁.vals,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false)
    (hargs_bm : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) → ¬ Ω.containsLoanShr ℓ) :
    (Ω.pushAbsList As).NoMixedLoans := by
  have hnoMix_old : ∀ ℓ, Ω.containsLoanShr ℓ →
      ¬ (Ω.pushAbsList As).containsLoanMut ℓ ∧ ¬ (Ω.pushAbsList As).containsBorrowMut ℓ := by
    intro ℓ hshr_n
    obtain ⟨hlm_n, hbm_n⟩ := hΩ.noMixedLoans ℓ hshr_n
    have hz_lm : absSumCnt (Val.countLoanMut ℓ) As = 0 := by
      cases hc : absSumCnt (Val.countLoanMut ℓ) As with
      | zero => rfl
      | succ k =>
        exfalso
        exact (has_lm ℓ).2 (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k))
          (State.containsLoan_of_containsLoanShr hshr_n)
    have hz_bm : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by
      have hnot_pos : ¬ 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := fun hp => by
        obtain ⟨v, hv, hvp⟩ := exists_mem_of_sum_map_pos_dg hp
        exact hargs_bm ℓ ⟨v, hv, Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hvp⟩ hshr_n
      have hle := has_bm ℓ; omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h
      rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
      · exact hlm_n ((State.containsLoanMut_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hp⟩))
      · rcases List.mem_append.mp hB with hΩm | hAs
        · exact hlm_n ((State.containsLoanMut_iff_anyValTree _ _).mpr (.inr ⟨B, hΩm, z, hz, hp⟩))
        · have h1 := absSumCnt_mem_eq_zero_dg hz_lm B hAs z hz
          have h2 := val_containsLoanMut_iff_countLoanMut_pos_dg.mp ((Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp)
          omega
    · rw [State.containsBorrowMut_iff_anyValTree] at h
      rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
      · exact hbm_n ((State.containsBorrowMut_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hp⟩))
      · rcases List.mem_append.mp hB with hΩm | hAs
        · exact hbm_n ((State.containsBorrowMut_iff_anyValTree _ _).mpr (.inr ⟨B, hΩm, z, hz, hp⟩))
        · have h1 := absSumCnt_mem_eq_zero_dg hz_bm B hAs z hz
          have h2 : 1 ≤ z.countBorrowMut ℓ := by rw [← treeSum_fBorMut_eq_countBorrowMut_dg]; exact hp
          omega
  intro ℓ hshr
  rw [State.containsLoanShr_iff_anyValTree] at hshr
  rcases hshr with ⟨id', w, hid', hpos⟩ | ⟨A, hA, w, hw, hpos⟩
  · exact hnoMix_old ℓ ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inl ⟨id', w, hid', hpos⟩))
  · rcases List.mem_append.mp hA with hΩm | hAs
    · exact hnoMix_old ℓ ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inr ⟨A, hΩm, w, hw, hpos⟩))
    · obtain ⟨hfr, hz_bm⟩ := (has_lshr ℓ).2 (by
        have hp := Val.containsLoanShr_iff_countLoanShr_pos.mp ((Val.containsLoanShr_iff_treeSum_pos ℓ w).mpr hpos)
        exact list_sum_map_pos_of_mem_pos_dg (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) hAs
          (list_sum_map_pos_of_mem_pos_dg hw hp))
      have hzl_n := isZeroOf_countLoanMut_of_freshLoan hfr
      have hzb_n := isZeroOf_countBorrowMut_of_freshLoan hfr
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree] at h
        rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
        · have := hzl_n.1 i z hg
          have := val_containsLoanMut_iff_countLoanMut_pos_dg.mp ((Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp)
          omega
        · rcases List.mem_append.mp hB with hΩm | hAs'
          · have := absSumCnt_mem_eq_zero_dg hzl_n.2 B hΩm z hz
            have := val_containsLoanMut_iff_countLoanMut_pos_dg.mp ((Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp)
            omega
          · have hcw := (Val.containsLoanShr_iff_treeSum_pos ℓ w).mpr hpos
            have hcm := (Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp
            rw [has_mix ℓ A hAs B hAs' w hw z hz hcw] at hcm; cases hcm
      · rw [State.containsBorrowMut_iff_anyValTree] at h
        rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
        · have := hzb_n.1 i z hg; rw [treeSum_fBorMut_eq_countBorrowMut_dg] at hp; omega
        · rcases List.mem_append.mp hB with hΩm | hAs'
          · have := absSumCnt_mem_eq_zero_dg hzb_n.2 B hΩm z hz
            rw [treeSum_fBorMut_eq_countBorrowMut_dg] at hp; omega
          · have := absSumCnt_mem_eq_zero_dg hz_bm B hAs' z hz
            rw [treeSum_fBorMut_eq_countBorrowMut_dg] at hp; omega

theorem InstSigDag.preserves_partialStateWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hΩ : PartialStateWF Ω)
    (hargs_bm : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ¬ Ω.containsLoanShr ℓ ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω ∧
      (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1)
    (hargs_bsr : ∀ ℓ, ∃ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω ∧
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0)) :
    PartialStateWF (Ω.pushAbsList As) := by
  obtain ⟨_, _, _, _, _, _, has_abs, has_vals, has_sym, has_lm, has_bm, has_lshr, hcanon,
    ha_in_bad_bsr, harg_bsr_not_fresh, has_mix⟩ := InstSigDag.wfInfo hinst hret_regs
  have hall_abs : (Ω.pushAbsList As).AllUniqueAbs := by
    unfold State.AllUniqueAbs; simp only [State.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hΩ.allUniqueAbs, has_abs.1, fun id h1 id' h2 heq => by
      subst heq
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h2
      exact has_abs.2 A hA (List.mem_map.mp h1)⟩
  have hnoMix := instSigDag_noMixedLoans hΩ has_lm has_bm has_lshr has_mix (fun ℓ h => (hargs_bm ℓ h).1)
  have hsym : (Ω.pushAbsList As).UniqueSym := fun σ => by
    rw [atMostOneSym_iff]
    exact atMostOneOf_pushAbsList_dg ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)) (has_sym σ).1
      fun hp => isZeroOf_countSym_of_freshSym ((has_sym σ).2 hp).1
  have hlm : (Ω.pushAbsList As).UniqueLoanMut := fun ℓ => by
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_pushAbsList_dg ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)) (has_lm ℓ).1
      fun hp => isZeroOf_countLoanMut_of_freshLoan ((has_lm ℓ).2 hp)
  have hbm : (Ω.pushAbsList As).UniqueBorrowMut := fun ℓ => by
    rw [atMostOneBorrowMut_iff]
    by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
    · obtain ⟨_, hz, hle⟩ := hargs_bm ℓ harg
      exact atMostOneOf_pushAbsList_dg
        ⟨fun i w h => by have := hz.1 i w h; omega,
         fun i₁ _ _ _ _ h1 _ => by have := hz.1 i₁ _ h1; omega,
         by rw [hz.2]; exact Nat.zero_le _,
         fun ⟨⟨i, w, h, _⟩, _⟩ => by have := hz.1 i w h; omega⟩
        (Nat.le_trans (has_bm ℓ) hle) fun _ => hz
    · have hz_args : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
        clear hΩ has_bm hcanon ha_in_bad_bsr harg_bsr_not_fresh hargs_bm hargs_bsr hinst
        induction argVals with
        | nil => rfl
        | cons v vs ih =>
          have hv : v.countBorrowMut ℓ = 0 := by
            cases hc : v.countBorrowMut ℓ with
            | zero => rfl
            | succ k =>
              exfalso; apply harg
              exact ⟨v, .head _, Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega)⟩
          have htl := ih (fun ⟨w, hw, hwb⟩ => harg ⟨w, .tail _ hw, hwb⟩)
          simp only [List.map_cons, List.sum_cons, hv, htl, Nat.zero_add]
      have hz_as : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by have := has_bm ℓ; omega
      exact atMostOneOf_pushAbsList_dg ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ))
        (by omega) fun hp => by omega
  have hnstk : (Ω.pushAbsList As).NoStackedLoanShr := by
    refine ⟨hΩ.noStackedLoanShr.1, fun A hA w hw => ?_⟩
    rcases List.mem_append.mp hA with hΩm | hAs
    · exact hΩ.noStackedLoanShr.2 A hΩm w hw
    · rcases has_vals A hAs w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, hnstk, _⟩
      · rfl
      · rfl
      · rfl
      · exact hnstk
  have henv : (Ω.pushAbsList As).EnvIsEnvVal := hΩ.envIsEnvVal
  have hshrt : (Ω.pushAbsList As).SharedLoansTyped := fun ℓ => by
    by_cases hz : absSumCnt (Val.countLoanShr ℓ) As = 0
    · obtain ⟨τ_ref, hzl₀, hzb₀, hvs⟩ := hargs_bsr ℓ
      obtain ⟨has_bsr, _⟩ := ha_in_bad_bsr ℓ τ_ref hzb₀ hvs
      refine ⟨τ_ref, ?_, ?_⟩
      · refine ⟨hzl₀.1, ?_⟩
        change absSumCnt (Val.badLoanShrTy ℓ τ_ref) (Ω.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        have ha : (As.map fun A => listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals).sum = 0 :=
          absSumCnt_eq_zero_of_all_zero_dg fun B hB w hw => by
            have h1 := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref w
            have h2 := absSumCnt_mem_eq_zero_dg hz B hB w hw
            omega
        change absSumCnt (Val.badLoanShrTy ℓ τ_ref) Ω.abs + (As.map fun A => listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals).sum = 0
        rw [hzl₀.2, ha]
      · refine ⟨hzb₀.1, ?_⟩
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) (Ω.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        have ha := absSumCnt_eq_zero_of_all_zero_dg (has_bsr hz)
        dsimp only [absSumCnt] at ha
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) Ω.abs + (As.map fun A => listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) A.vals).sum = 0
        rw [hzb₀.2, ha]
    · have hp : 1 ≤ absSumCnt (Val.countLoanShr ℓ) As := Nat.pos_of_ne_zero hz
      have hfr := ((has_lshr ℓ).2 hp).1
      obtain ⟨τ_c, ha_c, _, has_bsr⟩ := hcanon ℓ
      obtain ⟨hzl_n, hzb_n⟩ := isZeroOf_badShr_of_freshLoan hfr τ_c
      have hvs : ∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0 := fun v hv => by
        cases hcb : v.containsBorrowShrRes ℓ
        · have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c v
          have hz_c := val_countBorrowShrRes_eq_zero_of_false_dg hcb
          omega
        · exfalso; exact hfr (State.containsLoan_of_containsLoanShr (harg_bsr_not_fresh v hv ℓ hcb))
      refine ⟨τ_c, ?_, ?_⟩
      · refine ⟨hzl_n.1, ?_⟩
        change absSumCnt (Val.badLoanShrTy ℓ τ_c) (Ω.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt (Val.badLoanShrTy ℓ τ_c) Ω.abs + absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0
        rw [hzl_n.2, ha_c]
      · refine ⟨hzb_n.1, ?_⟩
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_c) (Ω.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        have ha := absSumCnt_eq_zero_of_all_zero_dg (has_bsr hzb_n hvs)
        dsimp only [absSumCnt] at ha
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_c) Ω.abs + (As.map fun A => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) A.vals).sum = 0
        rw [hzb_n.2, ha]
  exact ⟨hall_abs, hnoMix, hsym, hlm, hbm, hnstk, henv, hshrt⟩

theorem pendingProjWF_of_callDag_assign {Ω_n Ω_abs Ω' : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hinst : InstSigDag Ω_n regions paramTys argVals retTy outlives As v_out)
    (hpend_n : Ω_n.PendingProjWF)
    (hparams_regs : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    (Ω'.set (.unnamed u) v_p).PendingProjWF :=
  pendingProjWF_of_call_assign_nl
    (habs ▸ InstSigDag.preserves_pendingProjWF hinst hpend_n hparams_regs hret_regs)
    hnotAbs hlook hupd hfresh

private theorem pendingProjSlotWF_pushAbsList_no_pending_dg {Ω : State} {As : List RegionAbs}
    (hwf : Ω.PendingProjSlotWF) (hno : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF where
  inSlotNodup A hA := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.inSlotNodup A hΩ
    · have heq : A.pendingProjLoansData = [] := by
        unfold RegionAbs.pendingProjLoansData; rw [List.filterMap_eq_nil_iff]
        intro p hp; have := hno A hAs p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows, AbsProj.pendingProjLoansSlotData?]
      rw [heq]; exact .nil
  outSlotNodup A hA := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.outSlotNodup A hΩ
    · have heq : A.pendingProjBorrowsData = [] := by
        unfold RegionAbs.pendingProjBorrowsData; rw [List.filterMap_eq_nil_iff]
        intro p hp; have := hno A hAs p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?]
      rw [heq]; exact .nil
  pendRegionsNodup ℓ := by
    simp only [State.pushAbsList, List.flatMap_append]
    have heq : (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hAs; rw [List.flatMap_eq_nil_iff]; intro p hp
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      have := hno A hAs p hp.1
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    rw [heq, List.append_nil]
    exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef A hA ℓ τ R hp := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
    · have := hno A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

theorem InstSigDag.preserves_pendingProjSlotWF_cond {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hwf_pp : Ω.PendingProjWF) (hwf : Ω.PendingProjSlotWF)
    (hparams_noRef : nestedInnerRegionsDagOf regions paramTys retTy ≠ [] →
      ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω.abs, B.containsBorrowMut ℓ = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF := by
  by_cases hni : nestedInnerRegionsDagOf regions paramTys retTy = []
  · refine pendingProjSlotWF_pushAbsList_no_pending_dg hwf fun A hA p hp => ?_
    cases hinst with
    | @mk A_in A_out _ _ P_in P_out absIds pipeIds _ _ _ _ _ _ _ _ _ hin _ hout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases List.mem_append.mp hA with hA_fin | hA_st
      · rcases buildDagAbsList_mem_cases hA_fin with ⟨ρ, _, hmem, _⟩ | ⟨ρ, hρ, rfl⟩
        · rw [hni] at hmem; cases hmem
        · dsimp only at hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · exact ProjInputsDag.main_no_pending (hin ρ hρ) p hp_in
          · exact ProjOutputDag.main_no_pending hout ρ p hp_out
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st; cases hp
  · exact InstSigDag.preserves_pendingProjSlotWF hinst hwf_pp hwf (hparams_noRef hni) harg_uniqBor harg_notInAbs

theorem pendingProjSlotWF_of_callDag_assign {Ω_n Ω_abs Ω' : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hinst : InstSigDag Ω_n regions paramTys argVals retTy outlives As v_out)
    (hwf_pp : Ω_n.PendingProjWF) (hslot_n : Ω_n.PendingProjSlotWF)
    (hparams_noRef : nestedInnerRegionsDagOf regions paramTys retTy ≠ [] →
      ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω_n.abs, B.containsBorrowMut ℓ = Bool.false)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hupd : Ω_abs.update h v_out = some Ω') :
    (Ω'.set (.unnamed u) v_p).PendingProjSlotWF := by
  have hslot_abs : Ω_abs.PendingProjSlotWF :=
    habs ▸ InstSigDag.preserves_pendingProjSlotWF_cond hinst hwf_pp hslot_n
      hparams_noRef harg_uniqBor harg_notInAbs
  exact (hslot_abs.of_update hupd).set (.unnamed u) v_p

end CallDagInstWF


/-! ## Section 3: `StateProjWF`, `ExtSymCtxPin`, & Combined Call WF (`InstSigDag.preserves_stateProjWF`, `callSymbolicDag_wf`, `callSymbolicDag_nestedReorgBaseWF`) -/

section CallDagStateProjWF

private def valCountSymB_dg (σ : SymId) : Val → Nat
  | .symB σ' _ => if σ' == σ then 1 else 0
  | .pair a b => valCountSymB_dg σ a + valCountSymB_dg σ b
  | .left a _ | .right a _ | .borrowMut _ a | .loanShr _ a => valCountSymB_dg σ a
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .ignored _ => 0

private theorem valCountSymB_le_countSym_dg (σ : SymId) (v : Val) :
    valCountSymB_dg σ v ≤ v.countSym σ := by
  induction v with
  | symB σ' _ => by_cases he : σ' = σ <;> simp [valCountSymB_dg, Val.countSym, he]
  | sym _ _ => simp [valCountSymB_dg, Val.countSym]
  | pair _ _ iha ihb => simp only [valCountSymB_dg, Val.countSym]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [valCountSymB_dg, Val.countSym]; exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact Nat.le_refl _

private theorem valCountSymB_pos_iff_mem_valAllSymBs_dg {σ : SymId} {v : Val} :
    0 < valCountSymB_dg σ v ↔ σ ∈ valAllSymBs v := by
  induction v with
  | symB σ' _ =>
    simp only [valCountSymB_dg, valAllSymBs, List.mem_singleton]
    by_cases h : σ' = σ
    · subst h; simp
    · simp [beq_false_of_ne h, Ne.symm h]
  | pair _ _ iha ihb =>
    simp only [valCountSymB_dg, valAllSymBs, List.mem_append, Nat.add_pos_iff_pos_or_pos]
    exact or_congr iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [valCountSymB_dg, valAllSymBs] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    simp [valCountSymB_dg, valAllSymBs]

private theorem valHoleAdditive_valCountSymB_dg (σ : SymId) : ValHoleAdditive (valCountSymB_dg σ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := Nat.add_comm _ _
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := Nat.add_comm _ _

private theorem valCountSymB_eq_zero_iff_dg {σ : SymId} {v : Val} :
    valCountSymB_dg σ v = 0 ↔ valContainsSymB σ v = Bool.false := by
  have h1 : (0 < valCountSymB_dg σ v) ↔ valContainsSymB σ v = Bool.true := by
    rw [valCountSymB_pos_iff_mem_valAllSymBs_dg, mem_valAllSymBs_iff]
  cases hc : valContainsSymB σ v
  · simp only [hc, Bool.false_eq_true, iff_false, Nat.not_lt] at h1
    exact ⟨fun _ => rfl, fun _ => Nat.eq_zero_of_le_zero h1⟩
  · simp only [hc, iff_true] at h1
    exact ⟨fun h0 => by omega, fun h => by cases h⟩

private theorem isZeroOf_valCountSymB_iff_not_mem_dg {σ : SymId} {Ω : State} :
    IsZeroOf (valCountSymB_dg σ) Ω ↔ σ ∉ stateValSymBs Ω := by
  rw [mem_stateValSymBs_iff]
  constructor
  · rintro ⟨henv, habs⟩ (⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩)
    · have := valCountSymB_eq_zero_iff_dg.mp (henv id v hg); simp_all
    · have := valCountSymB_eq_zero_iff_dg.mp (absSumCnt_mem_eq_zero_dg habs A hA v hv); simp_all
  · intro hnp
    refine ⟨fun id v hg => valCountSymB_eq_zero_iff_dg.mpr ?_,
        absSumCnt_eq_zero_of_all_zero_dg fun A hA v hv => valCountSymB_eq_zero_iff_dg.mpr ?_⟩
    · cases hc : valContainsSymB σ v with | false => rfl | true => exact False.elim (hnp (.inl ⟨id, v, hg, hc⟩))
    · cases hc : valContainsSymB σ v with | false => rfl | true => exact False.elim (hnp (.inr ⟨A, hA, v, hv, hc⟩))

private theorem val_update_symBWithTy_imp_dg {σ : SymId} {τ : Ty} {w : Val}
    {v : Val} {vh : ValHole} {u v' : Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v')
    (hc : valContainsSymBWithTy v σ τ = Bool.true) :
    valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact .inr hc
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      · obtain ⟨v₀', hu₀, rfl⟩ := hu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hl hu₀ h0).imp_left .inl
        · exact .inl (.inr h1)
      · obtain ⟨v₁', hu₁, rfl⟩ := hu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact .inl (.inl h0)
        · exact (ih₁ hl hu₁ h1).imp_left .inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact .inr hc
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      obtain ⟨v₀', hu₀, rfl⟩ := hu
      simpa [valContainsSymBWithTy] using ih (v' := v₀') hl hu₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact .inr hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hl <;> cases hl

private theorem val_containsSym_of_update_dg {σ : SymId}
    {v : Val} {vh : ValHole} {w v' : Val}
    (hu : v.update vh w = some v') (hc : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu; subst hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
      · obtain ⟨v₀', hu₀, rfl⟩ := hu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hu₀ h0).imp_left .inl
        · exact .inl (.inr h1)
      · obtain ⟨v₁', hu₁, rfl⟩ := hu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact .inl (.inl h0)
        · exact (ih₁ hu₁ h1).imp_left .inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu; subst hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
      obtain ⟨v₀', hu₀, rfl⟩ := hu
      exact ih hu₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu; subst hu; exact .inr hc
    · rw [Val.update_prepend] at hu; cases δ₀ <;> simp only at hu <;> cases hu

private theorem val_update_containsSym_imp_dg {σ : SymId} {w : Val} (hw : w.containsSym σ = Bool.false) :
    ∀ {vh : ValHole} {v v' : Val},
      v.update vh w = some v' → v'.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  intro vh v v' hu hc
  rcases val_containsSym_of_update_dg hu hc with h0 | h1
  · exact h0
  · rw [hw] at h1; cases h1

private theorem copyVal_proj_props_dg {m : SymMode} {Ω : State} {v v' : Val}
    (hc : CopyVal m Ω v v') :
    (∀ σ, valCountSymB_dg σ v' = 0) ∧
    (∀ σ τ, valContainsSymBWithTy v' σ τ = Bool.false) ∧
    (∀ σ, ¬ Ω.FreshSym σ → v'.containsSym σ = Bool.false) := by
  induction hc with
  | scalar _ | rawPtr _ _ _ | sharedBorrow _ _ => exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ => by simp [valCountSymB_dg, ih₀.1 σ, ih₁.1 σ],
      fun σ τ => by simp [valContainsSymBWithTy, ih₀.2.1 σ τ, ih₁.2.1 σ τ],
      fun σ hnfr => by simp [Val.containsSym, ih₀.2.2 σ hnfr, ih₁.2.2 σ hnfr]⟩
  | @sym σ _ _ _ hfr _ =>
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun s hnfr => ?_⟩
    simp only [Val.containsSym, beq_eq_false_iff_ne]
    exact fun he => hnfr (he.symm ▸ hfr)

private theorem val_countSym_holeAdditive_dg (σ : SymId) : ValHoleAdditive (Val.countSym σ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := Nat.add_comm _ _
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := Nat.add_comm _ _

private theorem atMostOneSym_isZeroOf_move_dg {σ : SymId} {Ω Ω' : State} {h : Hole} {u : Val} {τ_bot : Ty}
    (hu : Ω.AtMostOneSym σ) (huniq : h.UniqueAbsIn Ω) (hna : h.insideAbs = Bool.false)
    (hl : Ω.lookup h = some u) (hup : Ω.update h (.bot τ_bot) = some Ω')
    (hpos : 1 ≤ valCountSymB_dg σ u) :
    IsZeroOf (valCountSymB_dg σ) Ω' := by
  have ham := (atMostOneSym_iff).mp hu
  obtain ⟨id₀, v₀, v₀', hg₀, rfl, hle, hbal⟩ :=
    (state_update_hole_balance (val_countSym_holeAdditive_dg σ) hl hup huniq).1 hna
  have hle₁ := ham.1 id₀ v₀ hg₀
  have huc := valCountSymB_le_countSym_dg σ u
  have hbot : (Val.bot τ_bot).countSym σ = 0 := rfl
  have hv₀' : v₀'.countSym σ = 0 := by omega
  have hv₀_pos : 1 ≤ v₀.countSym σ := by omega
  refine ⟨fun id' w hg' => ?_, absSumCnt_eq_zero_of_all_zero_dg fun A hA w hw => ?_⟩
  · have hwc : w.countSym σ = 0 := by
      by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact hv₀'
      · rw [State.set_ne _ _ he] at hg'; exact ham.2.1 id₀ id' v₀ w (Ne.symm he) hg₀ hg' hv₀_pos
    have := valCountSymB_le_countSym_dg σ w; omega
  · have ha₀ : absSumCnt (Val.countSym σ) Ω.abs = 0 := by
      apply Classical.byContradiction; intro hne
      exact ham.2.2.2 ⟨⟨id₀, v₀, hg₀, hv₀_pos⟩, Nat.pos_of_ne_zero hne⟩
    have := valCountSymB_le_countSym_dg σ w
    have := absSumCnt_mem_eq_zero_dg ha₀ A hA w hw; omega

private theorem evalOp_preserves_allUnique_uniqueSym_dg {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueSym) (heval : EvalOp m Ω op v Ω') :
    Ω'.AllUniqueAbs ∧ Ω'.UniqueSym := by
  induction heval with
  | copy _ _ | const _ => exact ⟨hall, huniq⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hall huniq
  | pair h₀ h₁ _ ih₀ ih₁ => have ⟨ha₁, hu₁⟩ := ih₀ hall huniq; exact ih₁ ha₁ hu₁
  | @move Ω_c Ω_c' p h u hr hl _ hu =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have huniq_abs := hall.uniqueAbsIn h
    have habs : Ω_c'.abs = Ω_c.abs := State.update_abs_eq_of_not_insideAbs hna hu
    refine ⟨by simpa [State.AllUniqueAbs, habs] using hall, fun σ => ?_⟩
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniq σ)).of_hole_update_le (val_countSym_holeAdditive_dg σ) hl hu
      huniq_abs (Nat.zero_le _)

private theorem evalOp_proj_props_dg {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueSym) (heval : EvalOp m Ω op v Ω') :
    Ω'.abs = Ω.abs ∧
    (∀ σ, (σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧
      (σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω ∧ σ ∉ stateValSymBs Ω') ∧
      valCountSymB_dg σ v ≤ 1) ∧
    (∀ σ τ, (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v σ τ = Bool.true) ↔
      stateContainsSymBWithTy Ω σ τ) ∧
    (∀ σ, ¬ Ω.FreshSym σ → ¬ Ω.containsValsSym σ →
      ¬ Ω'.containsValsSym σ ∧ v.containsSym σ = Bool.false) := by
  induction heval with
  | @move Ω_c Ω_c' p h u hr hl _ hu =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have huniq_abs := hall.uniqueAbsIn h
    have habs : Ω_c'.abs = Ω_c.abs := State.update_abs_eq_of_not_insideAbs hna hu
    obtain ⟨id₀, v₀, v₀', vh, hid₀, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
    refine ⟨habs, fun σ => ⟨fun hm => ?_, ⟨fun hm => ?_, ?_⟩⟩, fun σ τ => ?_, fun σ _ hnv => ?_⟩
    · apply Classical.byContradiction; intro hnp
      have hz := isZeroOf_valCountSymB_iff_not_mem_dg.mpr hnp
      apply (isZeroOf_valCountSymB_iff_not_mem_dg.mp ?_) hm
      obtain ⟨id_b, v_b, v_b', hg_b, hΩ_b, hle, _⟩ :=
        (state_update_hole_balance (valHoleAdditive_valCountSymB_dg σ) hl hu huniq_abs).1 hna
      have hbot : valCountSymB_dg σ (.bot p.ty) = 0 := rfl
      have hzb' : valCountSymB_dg σ v_b' = 0 := by have := hz.1 id_b v_b hg_b; omega
      refine ⟨fun id' w hg' => ?_, by simpa [State.set_abs] using hz.2⟩
      rw [hΩ_b] at hg'
      by_cases he : id' = id_b
      · rw [he, State.set_self] at hg'; cases hg'; exact hzb'
      · rw [State.set_ne _ _ he] at hg'; exact hz.1 id' w hg'
    · refine ⟨mem_stateValSymBs_of_lookup hl (mem_valAllSymBs_iff.mp hm), ?_⟩
      rw [← isZeroOf_valCountSymB_iff_not_mem_dg]
      exact atMostOneSym_isZeroOf_move_dg (huniq σ) huniq_abs hna hl hu
        (valCountSymB_pos_iff_mem_valAllSymBs_dg.mpr hm)
    · have := (state_update_hole_balance (val_countSym_holeAdditive_dg σ) hl hu huniq_abs).1 hna
      rcases this with ⟨id_b, v_b, _, hg_b, _, hle, _⟩
      have h1 := ((atMostOneSym_iff).mp (huniq σ)).1 id_b v_b hg_b
      have h2 := valCountSymB_le_countSym_dg σ u
      have hbot : (Val.bot p.ty).countSym σ = 0 := rfl
      omega
    · constructor
      · rintro ((⟨id', w, hg', hct⟩ | ⟨A, hA, w, hw, hct⟩) | hcu)
        · by_cases he : id' = id₀
          · rw [he, State.set_self] at hg'; cases hg'
            rcases valContainsSymBWithTy_of_update hvu hct with h0 | hbot
            · exact .inl ⟨id₀, v₀, hid₀, h0⟩
            · cases hbot
          · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', w, hg', hct⟩
        · exact .inr ⟨A, hA, w, hw, hct⟩
        · exact .inl ⟨id₀, v₀, hid₀, valContainsSymBWithTy_of_lookup hvl hcu⟩
      · rintro (⟨id', w, hg', hct⟩ | ⟨A, hA, w, hw, hct⟩)
        · by_cases he : id' = id₀
          · rw [he, hid₀] at hg'; cases hg'
            rcases val_update_symBWithTy_imp_dg hvl hvu hct with hv' | hu'
            · exact .inl (.inl ⟨id₀, v₀', State.set_self .., hv'⟩)
            · exact .inr hu'
          · exact .inl (.inl ⟨id', w, by simpa [State.set_ne _ _ he] using hg', hct⟩)
        · exact .inl (.inr ⟨A, hA, w, hw, hct⟩)
    · refine ⟨fun hc => hnv ?_, ?_⟩
      · rcases hc with ⟨id', w, hg', hcw⟩ | ⟨A, hA, hAc⟩
        · by_cases he : id' = id₀
          · rw [he, State.set_self] at hg'; cases hg'
            exact .inl ⟨id₀, v₀, hid₀, val_update_containsSym_imp_dg (w := .bot p.ty) rfl hvu hcw⟩
          · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', w, hg', hcw⟩
        · exact .inr ⟨A, hA, hAc⟩
      · cases hc : u.containsSym σ with
        | false => rfl
        | true => exfalso; exact hnv (.inl ⟨id₀, v₀, hid₀, Val.containsSym_of_lookup hvl hc⟩)
  | @copy _ _ _ _ _ hc =>
    obtain ⟨h1, h2, h4⟩ := copyVal_proj_props_dg hc
    exact ⟨rfl, fun σ => ⟨id, fun hm => absurd (valCountSymB_pos_iff_mem_valAllSymBs_dg.mpr hm) (by rw [h1 σ]; omega),
      by rw [h1 σ]; exact Nat.zero_le _⟩, fun σ τ => by simp [h2 σ τ], fun σ hnfr hnv => ⟨hnv, h4 σ hnfr⟩⟩
  | const _ =>
    exact ⟨rfl, fun _ => ⟨id, fun hm => by simp [valAllSymBs] at hm, Nat.zero_le _⟩,
      fun _ _ => by simp [valContainsSymBWithTy], fun _ _ hnv => ⟨hnv, rfl⟩⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hall huniq
  | @pair _ _ _ _ _ v₀p v₁p h₀ h₁ _ ih₀ ih₁ =>
    have hΩ₁ := evalOp_preserves_allUnique_uniqueSym_dg hall huniq h₀
    rcases ih₀ hall huniq with ⟨habs₀, hsb₀, hiff₀, hnv₀⟩
    rcases ih₁ hΩ₁.1 hΩ₁.2 with ⟨habs₁, hsb₁, hiff₁, hnv₁⟩
    refine ⟨habs₁.trans habs₀, fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => ?_, ?_⟩,
      fun σ τ => ?_, fun σ hnfr hnv => ?_⟩
    · simp only [valAllSymBs, List.mem_append] at hm
      rcases hm with hm₀ | hm₁
      · obtain ⟨hm_in, hnot_mid⟩ := (hsb₀ σ).2.1 hm₀
        exact ⟨hm_in, fun hm₂ => hnot_mid ((hsb₁ σ).1 hm₂)⟩
      · obtain ⟨hm_mid, hnot_fin⟩ := (hsb₁ σ).2.1 hm₁
        exact ⟨(hsb₀ σ).1 hm_mid, hnot_fin⟩
    · simp only [valCountSymB_dg]
      have hle₀ := (hsb₀ σ).2.2; have hle₁ := (hsb₁ σ).2.2
      by_cases hp : 0 < valCountSymB_dg σ v₀p
      · have hnot_mid := ((hsb₀ σ).2.1 (valCountSymB_pos_iff_mem_valAllSymBs_dg.mp hp)).2
        have hz₁ : valCountSymB_dg σ v₁p = 0 :=
          Classical.byContradiction fun hne => hnot_mid ((hsb₁ σ).2.1 (valCountSymB_pos_iff_mem_valAllSymBs_dg.mp (Nat.pos_of_ne_zero hne))).1
        omega
      · omega
    · simp only [valContainsSymBWithTy, Bool.or_eq_true]
      exact ⟨fun h => by
          rcases h with h | h0 | h1
          · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inl h)))
          · exact (hiff₀ σ τ).mp (.inr h0)
          · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inr h1))),
        fun h => by
          rcases (hiff₀ σ τ).mpr h with h' | h0
          · rcases (hiff₁ σ τ).mpr h' with h'' | h1
            · exact .inl h''
            · exact .inr (.inr h1)
          · exact .inr (.inl h0)⟩
    · obtain ⟨hnv_mid, hc₀⟩ := hnv₀ σ hnfr hnv
      obtain ⟨hnv_fin, hc₁⟩ := hnv₁ σ (fun hfr => hnfr (fun hc => hfr (by
        rcases hc with hvals | ⟨A, hA, hp⟩
        · exact absurd (.inl hvals) hnv
        · simp only [RegionAbs.containsSym, Bool.or_eq_true] at hp
          rcases hp with hv | hp
          · exact absurd (.inr ⟨A, hA, hv⟩) hnv
          · exact .inr ⟨A, habs₀ ▸ hA, by simp [RegionAbs.containsSym, hp]⟩))) hnv_mid
      exact ⟨hnv_fin, by simp [Val.containsSym, hc₀, hc₁]⟩

private theorem evalArgs_proj_props_dg {m : SymMode} :
    ∀ {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val},
      Ω₀.AllUniqueAbs → Ω₀.UniqueSym → EvalArgs m Ω₀ args argVals Ω_n →
      Ω_n.abs = Ω₀.abs ∧ Ω_n.AllUniqueAbs ∧ Ω_n.UniqueSym ∧
      (∀ σ, (σ ∈ stateValSymBs Ω_n → σ ∈ stateValSymBs Ω₀) ∧
        (∀ v ∈ argVals, σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω₀ ∧ σ ∉ stateValSymBs Ω_n) ∧
        (argVals.map (valCountSymB_dg σ)).sum ≤ 1) ∧
      (∀ σ τ, Iff (stateContainsSymBWithTy Ω_n σ τ ∨ ∃ v ∈ argVals, valContainsSymBWithTy v σ τ = Bool.true)
        (stateContainsSymBWithTy Ω₀ σ τ)) ∧
      (∀ σ, ¬ Ω₀.FreshSym σ → ¬ Ω₀.containsValsSym σ →
        ¬ Ω_n.containsValsSym σ ∧ ∀ v ∈ argVals, v.containsSym σ = Bool.false)
  | _, _, _, _, hall, huniq, .nil _ =>
    ⟨rfl, hall, huniq, fun _ => ⟨id, ⟨(fun _ hv => by cases hv), by simp⟩⟩,
     fun _ _ => ⟨(by rintro (h | ⟨_, hv, _⟩); exact h; cases hv), .inl⟩,
     fun _ _ hnv => ⟨hnv, (fun _ hv => by cases hv)⟩⟩
  | _, _, _, _, hall, huniq, .cons (Ω₁ := Ω_mid) (v := v₀_a) h₀ hrest => by
    have ⟨hall₁, huniq₁⟩ := evalOp_preserves_allUnique_uniqueSym_dg hall huniq h₀
    obtain ⟨habs₀, hsb₀, hiff₀, hnv₀⟩ := evalOp_proj_props_dg hall huniq h₀
    obtain ⟨habs₁, hall_n, huniq_n, hsb₁, hiff₁, hnv₁⟩ := evalArgs_proj_props_dg hall₁ huniq₁ hrest
    refine ⟨habs₁.trans habs₀, hall_n, huniq_n, fun σ => ?_, fun σ τ => ?_, fun σ hnfr hnv => ?_⟩
    · refine ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun w hw hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | htl
        · obtain ⟨h0, hn1⟩ := (hsb₀ σ).2.1 hm
          exact ⟨h0, fun hn => hn1 ((hsb₁ σ).1 hn)⟩
        · obtain ⟨h1, hn⟩ := (hsb₁ σ).2.1 w htl hm
          exact ⟨(hsb₀ σ).1 h1, hn⟩
      · simp only [List.map_cons, List.sum_cons]
        have hle₀ := (hsb₀ σ).2.2; have hle_tl := (hsb₁ σ).2.2
        by_cases hp : 0 < valCountSymB_dg σ v₀_a
        · have hnot₁ := ((hsb₀ σ).2.1 (valCountSymB_pos_iff_mem_valAllSymBs_dg.mp hp)).2
          have hz_tl : ∀ vs : List Val, (∀ x ∈ vs, σ ∉ valAllSymBs x) → (vs.map (valCountSymB_dg σ)).sum = 0 := by
            intro vs hvs; induction vs with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              have hx : valCountSymB_dg σ x = 0 :=
                Nat.eq_zero_of_not_pos fun h => hvs x (.head _) (valCountSymB_pos_iff_mem_valAllSymBs_dg.mp h)
              have htl := ih fun y hy => hvs y (.tail _ hy); omega
          have hzero := hz_tl _ fun x hx hm_x => hnot₁ ((hsb₁ σ).2.1 x hx hm_x).1; omega
        · omega
    · constructor
      · rintro (hn | ⟨w, hw, hcw⟩)
        · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inl hn)))
        · rcases List.mem_cons.mp hw with rfl | htl
          · exact (hiff₀ σ τ).mp (.inr hcw)
          · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inr ⟨w, htl, hcw⟩)))
      · intro h0
        rcases (hiff₀ σ τ).mpr h0 with h₁ | hcw₀
        · rcases (hiff₁ σ τ).mpr h₁ with hn | ⟨w, hw, hcw⟩
          · exact .inl hn
          · exact .inr ⟨w, .tail _ hw, hcw⟩
        · exact .inr ⟨_, .head _, hcw₀⟩
    · have hnfr₁ : ¬ Ω_mid.FreshSym σ := fun hfr => hnfr (fun hc => hfr (by
        rcases hc with hvals | ⟨A, hA, hAc⟩
        · exact absurd (.inl hvals) hnv
        · simp only [RegionAbs.containsSym, Bool.or_eq_true] at hAc
          rcases hAc with hv | hp
          · exact absurd (.inr ⟨A, hA, hv⟩) hnv
          · exact .inr ⟨A, habs₀ ▸ hA, by simp [RegionAbs.containsSym, hp]⟩))
      obtain ⟨hnv₁_val, hc₀⟩ := hnv₀ σ hnfr hnv
      obtain ⟨hnv_n, hc_tl⟩ := hnv₁ σ hnfr₁ hnv₁_val
      refine ⟨hnv_n, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | htl
      · exact hc₀
      · exact hc_tl w htl

private theorem projInputDag_projs_eq_nil_of_canUnfoldShared {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.canUnfoldShared = Bool.true → ProjInputDag Ω r Bool.false v τ dir nest projs pipe → projs = []
  | _, _, _, _, _, _, _, .ignore _ | _, _, _, _, _, _, _, .shared _
  | _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _ | _, _, _, _, _, _, _, .«mut» _ => rfl
  | _, _, _, _, _, _, hc, .pair h₀ h₁ => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [projInputDag_projs_eq_nil_of_canUnfoldShared hc.1 h₀,
      projInputDag_projs_eq_nil_of_canUnfoldShared hc.2 h₁]
  | _, _, _, _, _, _, hc, .sumLeft _ _ _ | _, _, _, _, _, _, hc, .sumRight _ _ _
  | _, _, _, _, _, _, hc, .mutNested _ _ _ _ => by simp [Ty.canUnfoldShared] at hc
  | _, _, _, _, _, _, _, .sharedNested _ hunf _ _ hinner =>
    projInputDag_projs_eq_nil_of_canUnfoldShared hunf hinner
  | _, τ_s, _, _, _, _, hc, .symProj _ _ _ hhead _ => by
    cases τ_s <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem projInputDag_noMut_info {Ω : State} {r : RegionVar} {allowAny : Bool}
    {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hcond : τ.hasMutBorrows = Bool.false)
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    (∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB_dg σ v) ∧
    (∀ σ, (projs.countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB_dg σ v) := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ =>
    exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | sharedNested _ hunf _ _ hinner =>
    rw [projInputDag_projs_eq_nil_of_canUnfoldShared hunf hinner]
    exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | pair _ _ ih₀ ih₁ =>
    have h01 := ih₀ (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.1)
    have h23 := ih₁ (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.2)
    refine ⟨fun p hp => ?_, fun σ => ?_⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨σ, τ', rfl, hc⟩ := h01.1 p hp₀
        exact ⟨σ, τ', rfl, by simp [valCountSymB_dg]; omega⟩
      · obtain ⟨σ, τ', rfl, hc⟩ := h23.1 p hp₁
        exact ⟨σ, τ', rfl, by simp [valCountSymB_dg]; omega⟩
    · simp only [List.countP_append, valCountSymB_dg]; have := h01.2 σ; have := h23.2 σ; omega
  | sumLeft _ _ _ ih => exact ih (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.1)
  | sumRight _ _ _ ih => exact ih (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.2)
  | mutNested _ _ _ _ _ => cases hcond
  | @symProj _ σ τ_sv τ _ _ _ _ _ | @symProjInner σ τ_sv τ _ _ _ _ =>
    refine ⟨fun p hp => ?_, fun σ' => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, by simp [valCountSymB_dg]⟩
    · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
        Bool.true_and, valCountSymB_dg]
      by_cases he : σ = σ' <;> simp [he]

private theorem projInputDag_plain_projs_eq_nil {Ω : State} {r : RegionVar} {allowAny : Bool} :
    ∀ {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      v.isPlainVal = Bool.true → ProjInputDag Ω r allowAny v τ dir nest projs pipe → projs = []
  | _, _, _, _, _, _, _, .ignore _ => rfl
  | _, _, _, _, _, _, hpl, .shared _ | _, _, _, _, _, _, hpl, .sharedOpaque _ _ _ _ _
  | _, _, _, _, _, _, hpl, .sharedNested _ _ _ _ _ | _, _, _, _, _, _, hpl, .«mut» _
  | _, _, _, _, _, _, hpl, .mutNested _ _ _ _ | _, _, _, _, _, _, hpl, .symProj _ _ _ _ _
  | _, _, _, _, _, _, hpl, .symProjInner _ _ _ _ => by simp [Val.isPlainVal] at hpl
  | _, _, _, _, _, _, hpl, .pair h₀ h₁ => by
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [projInputDag_plain_projs_eq_nil hpl.1 h₀, projInputDag_plain_projs_eq_nil hpl.2 h₁]
  | _, _, _, _, _, _, hpl, .sumLeft h₀ _ _ => by
    dsimp [Val.isPlainVal] at hpl
    exact projInputDag_plain_projs_eq_nil hpl h₀
  | _, _, _, _, _, _, hpl, .sumRight h₀ _ _ => by
    dsimp [Val.isPlainVal] at hpl
    exact projInputDag_plain_projs_eq_nil hpl h₀

private theorem projInputDag_projs_info {Ω : State} {regions : List RegionVar} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty}
    {dir nest : List Val} {projs pipe : List AbsProj}
    (hnsum : τ.noNestedMutInSumDag = Bool.true)
    (hwt : WellTypedArgDag Ω regions allowAny v τ)
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    (∀ (p : AbsProj), p ∈ projs →
      ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB_dg σ v) ∧
    (∀ σ, (projs.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB_dg σ v) := by
  revert hnsum hwt
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ =>
    intro _ _; exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | sharedNested _ hunf _ _ hinner =>
    intro _ _
    rw [projInputDag_projs_eq_nil_of_canUnfoldShared hunf hinner]
    exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | pair h₀ h₁ ih₀ ih₁ =>
    intro hnsum hwt
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true] at hnsum
    cases hwt with
    | symbolic _ hpl _ _ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
      rw [projInputDag_plain_projs_eq_nil hpl.1 h₀, projInputDag_plain_projs_eq_nil hpl.2 h₁]
      exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
    | pair hw₀ hw₁ =>
      have ⟨h0, h1⟩ := ih₀ hnsum.1 hw₀
      have ⟨h2, h3⟩ := ih₁ hnsum.2 hw₁
      refine ⟨fun p hp => ?_, fun σ => ?_⟩
      · rcases List.mem_append.mp hp with hp₀ | hp₁
        · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
          exact ⟨σ, τ', rfl, by simp [valCountSymB_dg]; omega⟩
        · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
          exact ⟨σ, τ', rfl, by simp [valCountSymB_dg]; omega⟩
      · simp only [List.countP_append, valCountSymB_dg]; have := h1 σ; have := h3 σ; omega
  | sumLeft h₀ _ _ _ =>
    intro hnsum _
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    simpa [valCountSymB_dg] using projInputDag_noMut_info hnsum.1.2 h₀
  | sumRight h₁ _ _ _ =>
    intro hnsum _
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    simpa [valCountSymB_dg] using projInputDag_noMut_info hnsum.2 h₁
  | @mutNested _ _ v_in ρ' τ_in _ _ _ _ hbor _ _ _ ih =>
    intro hnsum hwt
    have hns_in : τ_in.noNestedMutInSumDag = Bool.true := by
      simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true] at hnsum; exact hnsum.2
    have hwt_in : WellTypedArgDag Ω regions Bool.true v_in τ_in := by
      cases hwt with
      | symbolic hnb _ _ _ => simp [Ty.hasBorrows] at hnb
      | «mut» _ hnb _ _ _ => simp [hbor] at hnb
      | staticMut hnb _ _ _ _ _ _ _ => simp [hbor] at hnb
      | mutNested _ _ _ _ hw_in => exact hw_in
    have ⟨h0, h1⟩ := ih hns_in hwt_in
    by_cases he : (r == ρ') = Bool.true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun p hp => ?_, fun σ => ?_⟩
      · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp
        exact ⟨σ, τ', rfl, by simpa [valCountSymB_dg] using hc⟩
      · simpa [valCountSymB_dg] using h1 σ
  | @symProj _ σ τ_sv τ _ _ _ _ _ | @symProjInner σ τ_sv τ _ _ _ _ =>
    intro _ _
    refine ⟨fun p hp => ?_, fun σ' => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, by simp [valCountSymB_dg]⟩
    · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
        Bool.true_and, valCountSymB_dg]
      by_cases he : σ = σ' <;> simp [he]

private theorem projInputsDag_symWFInfo {Ω : State} {regions : List RegionVar}
    {argVals : List Val} {paramTys : List Ty}
    {A_in_dir A_in_nest : RegionVar → List Val} {A_in_projs P_in : RegionVar → List AbsProj}
    (hnsum : ∀ τ ∈ paramTys, τ.noNestedMutInSumDag = Bool.true)
    (hwt : WellTypedArgsDag Ω regions argVals paramTys)
    (hin : ∀ r ∈ regions,
      ProjInputsDag Ω r argVals paramTys (A_in_dir r) (A_in_nest r) (A_in_projs r) (P_in r)) :
    (∀ r ∈ regions, ∀ w ∈ A_in_dir r ++ A_in_nest r, ∀ σ τ,
      valContainsSymBWithTy w σ τ = Bool.false ∧
      valContainsAnySymWithTy w σ τ = Bool.false ∧
      w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w) ∧
    (∀ r ∈ regions, ∀ p ∈ A_in_projs r,
      ∃ σ τ, p = .projBorrows σ τ [r] ∧ 1 ≤ (argVals.map (valCountSymB_dg σ)).sum) ∧
    (∀ r ∈ regions, ∀ σ,
      ((A_in_projs r).countP fun p => p.isProjBorrows && (p.symId == σ)) ≤
        (argVals.map (valCountSymB_dg σ)).sum) := by
  have aux : ∀ r vs τs dir nest projs pipe,
      (∀ τ ∈ τs, τ.noNestedMutInSumDag = Bool.true) →
      WellTypedArgsDag Ω regions vs τs →
      ProjInputsDag Ω r vs τs dir nest projs pipe →
      (∀ (p : AbsProj), p ∈ projs →
        ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ (vs.map (valCountSymB_dg σ)).sum) ∧
      (∀ σ, (projs.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ (vs.map (valCountSymB_dg σ)).sum) := by
    intro r vs τs dir nest projs pipe hns' hwt' h
    induction h with
    | nil => exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
    | cons hh _ ih =>
      cases hwt' with
      | cons hw_hd hw_tl =>
        obtain ⟨h2, h3⟩ := projInputDag_projs_info (hns' _ (.head _)) hw_hd hh
        obtain ⟨h4, h5⟩ := ih (fun τ hτ => hns' τ (.tail _ hτ)) hw_tl
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp1
            exact ⟨σ, τ', rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := h4 p hp2
            exact ⟨σ, τ', rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
        · simp only [List.countP_append, List.map_cons, List.sum_cons]
          have := h3 σ; have := h5 σ; omega
  refine ⟨fun r hr w hw σ τ => ?_, fun r hr => (aux r argVals paramTys _ _ _ _ hnsum hwt (hin r hr)).1,
    fun r hr => (aux r argVals paramTys _ _ _ _ hnsum hwt (hin r hr)).2⟩
  rcases projInputsDag_vals_kinds (hin r hr) w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;>
    exact ⟨rfl, rfl, rfl, fun hm => by simp [valAllSymBs] at hm⟩

private theorem tyRefRegionsMatch_refl_dg (R : List RegionVar) (τ : Ty) : tyRefRegionsMatch R τ τ := by
  induction τ <;> simp [tyRefRegionsMatch, *]

private theorem valContainsSymBWithTy_imp_containsSym_dg {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' _ => simp only [valContainsSymBWithTy, Val.containsSym, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact h.1.symm
  | pair _ _ ih₀ ih₁ => simp only [valContainsSymBWithTy, Val.containsSym, Bool.or_eq_true] at h ⊢; exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [valContainsSymBWithTy, Val.containsSym] at h ⊢; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => simp [valContainsSymBWithTy] at h

private theorem val_containsAnySymWithTy_imp_containsSym_dg {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsAnySymWithTy v σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' _ | symB σ' _ => simp only [valContainsAnySymWithTy, Val.containsSym, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact h.1.symm
  | pair _ _ ih₀ ih₁ => simp only [valContainsAnySymWithTy, Val.containsSym, Bool.or_eq_true] at h ⊢; exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [valContainsAnySymWithTy, Val.containsSym] at h ⊢; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [valContainsAnySymWithTy] at h

private theorem valContainsSymB_imp_containsSym_dg {v : Val} {σ : SymId}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' _ => simp only [valContainsSymB, Val.containsSym, beq_iff_eq] at h ⊢; exact h
  | pair _ _ ih₀ ih₁ => simp only [valContainsSymB, Val.containsSym, Bool.or_eq_true] at h ⊢; exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [valContainsSymB, Val.containsSym] at h ⊢; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => simp [valContainsSymB] at h

private theorem val_mkSym_containsSymBWithTy_dg {σ₀ σ : SymId} {τ₀ τ : Ty}
    (h : valContainsSymBWithTy (Val.mkSym σ₀ τ₀) σ τ = Bool.true) :
    σ = σ₀ ∧ τ = τ₀ ∧ τ₀.hasBorrows = Bool.true := by
  unfold Val.mkSym at h
  cases hb : τ₀.hasBorrows
  · simp [hb, valContainsSymBWithTy] at h
  · simp only [hb, ↓reduceIte, valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.symm, h.2.symm, rfl⟩

private theorem projOutSymDagWFInfo_pair_of_disj {Ω : State}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    (hdisj : ∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMapDag.containsSym A₀ σ) →
      v₁.containsSym σ = Bool.false ∧ ¬ AbsMapDag.containsSym A₁ σ)
    (h₀ : (∀ σ τ, valContainsSymBWithTy v₀ σ τ = Bool.true → Ω.FreshSym σ) ∧
      (∀ σ τ₁ τ₂, valContainsSymBWithTy v₀ σ τ₁ = Bool.true →
        valContainsSymBWithTy v₀ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ σ τ, valContainsSymBWithTy v₀ σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
      (∀ r w σ τ, w ∈ (A₀ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
        Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        ∀ τ', valContainsSymBWithTy v₀ σ τ' = Bool.false ∧
          ∀ r' (p : AbsProj), p ∈ (A₀ r').2 → p.symId ≠ σ) ∧
      (∀ r₁ w₁ σ τ₁, w₁ ∈ (A₀ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
        ∀ r₂ w₂ τ₂, w₂ ∈ (A₀ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ r (p : AbsProj), p ∈ (A₀ r).2 →
        ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
          (∀ τ_sv, valContainsSymBWithTy v₀ σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
      (∀ r σ, ((A₀ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1))
    (h₁ : (∀ σ τ, valContainsSymBWithTy v₁ σ τ = Bool.true → Ω.FreshSym σ) ∧
      (∀ σ τ₁ τ₂, valContainsSymBWithTy v₁ σ τ₁ = Bool.true →
        valContainsSymBWithTy v₁ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ σ τ, valContainsSymBWithTy v₁ σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
      (∀ r w σ τ, w ∈ (A₁ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
        Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        ∀ τ', valContainsSymBWithTy v₁ σ τ' = Bool.false ∧
          ∀ r' (p : AbsProj), p ∈ (A₁ r').2 → p.symId ≠ σ) ∧
      (∀ r₁ w₁ σ τ₁, w₁ ∈ (A₁ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
        ∀ r₂ w₂ τ₂, w₂ ∈ (A₁ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ r (p : AbsProj), p ∈ (A₁ r).2 →
        ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
          (∀ τ_sv, valContainsSymBWithTy v₁ σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
      (∀ r σ, ((A₁ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1)) :
    (∀ σ τ, valContainsSymBWithTy (.pair v₀ v₁) σ τ = Bool.true → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, valContainsSymBWithTy (.pair v₀ v₁) σ τ₁ = Bool.true →
      valContainsSymBWithTy (.pair v₀ v₁) σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ σ τ, valContainsSymBWithTy (.pair v₀ v₁) σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A₀ r).1 ++ (A₁ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
      ∀ τ', valContainsSymBWithTy (.pair v₀ v₁) σ τ' = Bool.false ∧
        ∀ r' (p : AbsProj), p ∈ (A₀ r').2 ++ (A₁ r').2 → p.symId ≠ σ) ∧
    (∀ r₁ w₁ σ τ₁, w₁ ∈ (A₀ r₁).1 ++ (A₁ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      ∀ r₂ w₂ τ₂, w₂ ∈ (A₀ r₂).1 ++ (A₁ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ r (p : AbsProj), p ∈ (A₀ r).2 ++ (A₁ r).2 →
      ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        (∀ τ_sv, valContainsSymBWithTy (.pair v₀ v₁) σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
    (∀ r σ, (((A₀ r).2 ++ (A₁ r).2).countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1) := by
  obtain ⟨h₀_inValFresh, h₀_inValUnique, h₀_inValNoRefInRef, h₀_absValFresh, h₀_absValUnique,
    h₀_projsSpec, h₀_projsAtMostOne⟩ := h₀
  obtain ⟨h₁_inValFresh, h₁_inValUnique, h₁_inValNoRefInRef, h₁_absValFresh, h₁_absValUnique,
    h₁_projsSpec, h₁_projsAtMostOne⟩ := h₁
  have hv₀_no_v₁ : ∀ σ τ_sv τ₁, valContainsSymBWithTy v₀ σ τ_sv = Bool.true →
      valContainsSymBWithTy v₁ σ τ₁ = Bool.true → False := fun σ τ_sv τ₁ h0 h1 => by
    have := (hdisj σ (.inl (valContainsSymBWithTy_imp_containsSym_dg h0))).1
    rw [valContainsSymBWithTy_imp_containsSym_dg h1] at this; cases this
  have hA₀w_no_v₁ : ∀ r w σ τ τ', w ∈ (A₀ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      valContainsSymBWithTy v₁ σ τ' = Bool.true → False := fun r w σ τ τ' hw hcw hcv => by
    have := (hdisj σ (.inr ⟨r, .inl ⟨w, hw, valContainsSymBWithTy_imp_containsSym_dg hcw⟩⟩)).1
    rw [valContainsSymBWithTy_imp_containsSym_dg hcv] at this; cases this
  have hA₀w_no_A₁w : ∀ r₁ w₁ r₂ w₂ σ τ₁ τ₂, w₁ ∈ (A₀ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      w₂ ∈ (A₁ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → False := fun r₁ w₁ r₂ w₂ σ τ₁ τ₂ hw₁ hcw₁ hw₂ hcw₂ =>
    (hdisj σ (.inr ⟨r₁, .inl ⟨w₁, hw₁, valContainsSymBWithTy_imp_containsSym_dg hcw₁⟩⟩)).2
      ⟨r₂, .inl ⟨w₂, hw₂, valContainsSymBWithTy_imp_containsSym_dg hcw₂⟩⟩
  have hA₀p_no_A₁ : ∀ r₁ σ τ (p : AbsProj), p ∈ (A₀ r₁).2 → p = .projLoans σ τ [r₁] →
      ¬ AbsMapDag.containsSym A₁ σ := fun r₁ σ τ p hp hpeq =>
    (hdisj σ (.inr ⟨r₁, .inr ⟨_, hp, by simp [hpeq, AbsProj.containsSym]⟩⟩)).2
  have hA₀p_no_v₁ : ∀ r₁ σ τ τ_sv (p : AbsProj), p ∈ (A₀ r₁).2 → p = .projLoans σ τ [r₁] →
      valContainsSymBWithTy v₁ σ τ_sv = Bool.true → False := fun r₁ σ τ τ_sv p hp hpeq hcv => by
    have := (hdisj σ (.inr ⟨r₁, .inr ⟨_, hp, by simp [hpeq, AbsProj.containsSym]⟩⟩)).1
    rw [valContainsSymBWithTy_imp_containsSym_dg hcv] at this; cases this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ τ hc
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
    rcases hc with h | h
    · exact h₀_inValFresh σ τ h
    · exact h₁_inValFresh σ τ h
  · intro σ τ₁ τ₂ hc1 hc2
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc1 hc2
    rcases hc1 with h01 | h11 <;> rcases hc2 with h02 | h12
    · exact h₀_inValUnique σ τ₁ τ₂ h01 h02
    · exact False.elim (hv₀_no_v₁ σ τ₁ τ₂ h01 h12)
    · exact False.elim (hv₀_no_v₁ σ τ₂ τ₁ h02 h11)
    · exact h₁_inValUnique σ τ₁ τ₂ h11 h12
  · intro σ τ hc
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
    rcases hc with h | h
    · exact h₀_inValNoRefInRef σ τ h
    · exact h₁_inValNoRefInRef σ τ h
  · intro r w σ τ hw hcw
    rcases List.mem_append.mp hw with hw0 | hw1
    · obtain ⟨hfr, hnr, hspec⟩ := h₀_absValFresh r w σ τ hw0 hcw
      refine ⟨hfr, hnr, fun τ' => ⟨?_, fun r' p hp => ?_⟩⟩
      · simp only [valContainsSymBWithTy, Bool.or_eq_false_iff]
        refine ⟨(hspec τ').1, Bool.eq_false_iff.mpr fun hc => hA₀w_no_v₁ r w σ τ τ' hw0 hcw hc⟩
      · rcases List.mem_append.mp hp with hp0 | hp1
        · exact (hspec τ').2 r' p hp0
        · intro heq
          obtain ⟨σ', τ', rfl, _⟩ := h₁_projsSpec r' p hp1
          simp only [AbsProj.symId] at heq; subst heq
          exact (hdisj σ' (.inr ⟨r, .inl ⟨w, hw0, valContainsSymBWithTy_imp_containsSym_dg hcw⟩⟩)).2
            ⟨r', .inr ⟨_, hp1, by simp [AbsProj.containsSym]⟩⟩
    · obtain ⟨hfr, hnr, hspec⟩ := h₁_absValFresh r w σ τ hw1 hcw
      refine ⟨hfr, hnr, fun τ' => ⟨?_, fun r' p hp => ?_⟩⟩
      · simp only [valContainsSymBWithTy, Bool.or_eq_false_iff]
        refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, (hspec τ').1⟩
        exact (hdisj σ (.inl (valContainsSymBWithTy_imp_containsSym_dg hc))).2
          ⟨r, .inl ⟨w, hw1, valContainsSymBWithTy_imp_containsSym_dg hcw⟩⟩
      · rcases List.mem_append.mp hp with hp0 | hp1
        · intro heq
          obtain ⟨σ', τ', rfl, _⟩ := h₀_projsSpec r' p hp0
          simp only [AbsProj.symId] at heq; subst heq
          exact hA₀p_no_A₁ r' σ' τ' _ hp0 rfl ⟨r, .inl ⟨w, hw1, valContainsSymBWithTy_imp_containsSym_dg hcw⟩⟩
        · exact (hspec τ').2 r' p hp1
  · intro r₁ w₁ σ τ₁ hw₁ hcw₁ r₂ w₂ τ₂ hw₂ hcw₂
    rcases List.mem_append.mp hw₁ with hw10 | hw11 <;> rcases List.mem_append.mp hw₂ with hw20 | hw21
    · exact h₀_absValUnique r₁ w₁ σ τ₁ hw10 hcw₁ r₂ w₂ τ₂ hw20 hcw₂
    · exact False.elim (hA₀w_no_A₁w r₁ w₁ r₂ w₂ σ τ₁ τ₂ hw10 hcw₁ hw21 hcw₂)
    · exact False.elim (hA₀w_no_A₁w r₂ w₂ r₁ w₁ σ τ₂ τ₁ hw20 hcw₂ hw11 hcw₁)
    · exact h₁_absValUnique r₁ w₁ σ τ₁ hw11 hcw₁ r₂ w₂ τ₂ hw21 hcw₂
  · intro r p hp
    rcases List.mem_append.mp hp with hp0 | hp1
    · obtain ⟨σ, τ, rfl, hfr, hnr, hmatch⟩ := h₀_projsSpec r p hp0
      refine ⟨σ, τ, rfl, hfr, hnr, fun τ_sv hcv => ?_⟩
      simp only [valContainsSymBWithTy, Bool.or_eq_true] at hcv
      rcases hcv with hc0 | hc1
      · exact hmatch τ_sv hc0
      · exact False.elim (hA₀p_no_v₁ r σ τ τ_sv _ hp0 rfl hc1)
    · obtain ⟨σ, τ, rfl, hfr, hnr, hmatch⟩ := h₁_projsSpec r p hp1
      refine ⟨σ, τ, rfl, hfr, hnr, fun τ_sv hcv => ?_⟩
      simp only [valContainsSymBWithTy, Bool.or_eq_true] at hcv
      rcases hcv with hc0 | hc1
      · exact False.elim ((hdisj σ (.inl (valContainsSymBWithTy_imp_containsSym_dg hc0))).2
          ⟨r, .inr ⟨_, hp1, by simp [AbsProj.containsSym]⟩⟩)
      · exact hmatch τ_sv hc1
  · intro r σ
    simp only [List.countP_append]
    by_cases h0 : ((A₀ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) = 0
    · rw [h0, Nat.zero_add]; exact h₁_projsAtMostOne r σ
    · have hpos : 0 < (A₀ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ) := Nat.pos_of_ne_zero h0
      rw [List.countP_pos_iff] at hpos
      obtain ⟨p, hp, hpred⟩ := hpos
      obtain ⟨σ', τ', rfl, _⟩ := h₀_projsSpec r p hp
      simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hpred
      rw [hpred] at hp
      have hno1 : ((A₁ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) = 0 := by
        rw [List.countP_eq_zero]
        intro p' hp' hpred'
        obtain ⟨σ'', τ'', rfl, _⟩ := h₁_projsSpec r p' hp'
        simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hpred'
        rw [hpred'] at hp'
        exact hA₀p_no_A₁ r σ τ' _ hp rfl ⟨r, .inr ⟨_, hp', by simp [AbsProj.containsSym]⟩⟩
      rw [hno1, Nat.add_zero]; exact h₀_projsAtMostOne r σ

private theorem projOutputDag_canUnfoldShared_noSymB_noProjs {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      τ.canUnfoldShared = Bool.true → ProjOutputDag Ω τ v A P →
      (∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.false) ∧
      (∀ r w σ τ', w ∈ (A r).1 → valContainsSymBWithTy w σ τ' = Bool.false) ∧
      (∀ r, (A r).2 = []) := by
  intro τ v A P hc h
  induction h with
  | symbolic _ _ => exact ⟨(fun _ _ => rfl), (fun _ _ _ _ hw => by cases hw), (fun _ => rfl)⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    obtain ⟨v0, a0, p0⟩ := ih₀ hc.1; obtain ⟨v1, a1, p1⟩ := ih₁ hc.2
    refine ⟨fun σ τ' => by simp [valContainsSymBWithTy, v0 σ τ', v1 σ τ'],
      fun r w σ τ' hw => ?_, fun r => by simp [p0 r, p1 r]⟩
    rcases List.mem_append.mp hw with hw0 | hw1
    · exact a0 r w σ τ' hw0
    · exact a1 r w σ τ' hw1
  | @shared ρ τ_sub σ₀ _ _ _ _ _ hnoTopRef =>
    dsimp only [Ty.canUnfoldShared] at hc
    have hnb : τ_sub.hasBorrows = Bool.false := by rw [Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hc, hnoTopRef]
    refine ⟨fun _ _ => rfl, fun r w σ τ' hw => ?_, fun _ => rfl⟩
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw; simp [valContainsSymBWithTy, Val.mkSym, hnb]
    · cases hw
  | @sharedUnfold ρ _ _ v_in A_in _ _ hunf _ _ _ ih =>
    obtain ⟨v0, a0, p0⟩ := ih hunf
    refine ⟨fun _ _ => rfl, fun r w σ τ' hw => ?_, p0⟩
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l; exact v0 σ τ'
      · cases hw_l
    · exact a0 r w σ τ' hw_in
  | «mut» _ _ _ | refMutNested _ _ _ _ _ _ => simp [Ty.canUnfoldShared] at hc
  | @symProj τ_s _ _ _ _ hhead _ =>
    cases τ_s <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem projOutputDag_symWFInfo {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v_out A_out P_out) :
    (∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, valContainsSymBWithTy v_out σ τ₁ = Bool.true →
      valContainsSymBWithTy v_out σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A_out r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
      ∀ τ', valContainsSymBWithTy v_out σ τ' = Bool.false ∧
        ∀ r' (p : AbsProj), p ∈ (A_out r').2 → p.symId ≠ σ) ∧
    (∀ r₁ w₁ σ τ₁, w₁ ∈ (A_out r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      ∀ r₂ w₂ τ₂, w₂ ∈ (A_out r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ r (p : AbsProj), p ∈ (A_out r).2 →
      ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        (∀ τ_sv, valContainsSymBWithTy v_out σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
    (∀ r σ, ((A_out r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1) := by
  induction h with
  | symbolic _ _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [valContainsSymBWithTy]
  | pair _ _ hdisj ih₀ ih₁ =>
    exact projOutSymDagWFInfo_pair_of_disj
      (fun σ h => ⟨(hdisj.1 σ (h.imp id .inl)).1, (hdisj.1 σ (h.imp id .inl)).2.1⟩) ih₀ ih₁
  | @shared ρ τ σ ℓ _ hfresh _ hnr _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · intro r w σ' τ' hw hcw
      by_cases hc : (r == ρ) = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp only [valContainsSymBWithTy] at hcw
        obtain ⟨rfl, rfl, _⟩ := val_mkSym_containsSymBWithTy_dg hcw
        exact ⟨hfresh, by rw [tyNoRefInRef_eq]; exact hnr,
          fun τ'' => ⟨by simp [valContainsSymBWithTy], fun r' p hp => by cases hp⟩⟩
      · cases hw
    · intro r₁ w₁ σ' τ₁ hw₁ hcw₁ r₂ w₂ τ₂ hw₂ hcw₂
      by_cases hc₁ : (r₁ == ρ) = Bool.true <;> simp only [hc₁, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₁
      · by_cases hc₂ : (r₂ == ρ) = Bool.true <;> simp only [hc₂, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₂
        · rw [hw₁] at hcw₁; rw [hw₂] at hcw₂; simp only [valContainsSymBWithTy] at hcw₁ hcw₂
          exact (val_mkSym_containsSymBWithTy_dg hcw₁).2.1.trans (val_mkSym_containsSymBWithTy_dg hcw₂).2.1.symm
        · cases hw₂
      · cases hw₁
    · intro r p hp; cases hp
    · intro r σ'; simp
  | @sharedUnfold ρ τ ℓ v_in A_in _ _ hunf _ _ _ =>
    obtain ⟨hv_no, ha_no, hp_nil⟩ := projOutputDag_canUnfoldShared_noSymB_noProjs hunf ‹_›
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · intro r w σ' τ' hw hcw
      rcases List.mem_append.mp hw with hw_l | hw_in
      · split at hw_l
        · simp only [List.mem_singleton] at hw_l; subst hw_l; simp only [valContainsSymBWithTy] at hcw
          rw [hv_no σ' τ'] at hcw; cases hcw
        · cases hw_l
      · rw [ha_no r w σ' τ' hw_in] at hcw; cases hcw
    · intro r₁ w₁ σ' τ₁ hw₁ hcw₁
      rcases List.mem_append.mp hw₁ with hw_l | hw_in
      · split at hw_l
        · simp only [List.mem_singleton] at hw_l; subst hw_l; simp only [valContainsSymBWithTy] at hcw₁
          rw [hv_no σ' τ₁] at hcw₁; cases hcw₁
        · cases hw_l
      · rw [ha_no r₁ w₁ σ' τ₁ hw_in] at hcw₁; cases hcw₁
    · intro r p hp; rw [hp_nil r] at hp; cases hp
    · intro r σ'; simp [hp_nil r]
  | @«mut» ρ τ σ ℓ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · intro r w _ _ hw hcw
      by_cases hc : (r == ρ) = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp [valContainsSymBWithTy] at hcw
      · cases hw
    · intro r₁ w₁ _ _ hw₁ hcw₁ r₂ w₂ τ₂ _ _
      by_cases hc : (r₁ == ρ) = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₁
      · subst hw₁; simp [valContainsSymBWithTy] at hcw₁
      · cases hw₁
    · intro r p hp; cases hp
    · intro r σ'; simp
  | @refMutNested ρ' τ_in ℓ σ _ _ _ _ hfresh hnr =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ' τ' hc; simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, _⟩; exact hfresh
    · intro σ' τ₁ τ₂ hc1 hc2; simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc1 hc2; exact hc1.2.symm.trans hc2.2
    · intro σ' τ' hc; simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2, tyNoRefInRef_eq]; exact hnr
    · intro r w _ _ hw hcw
      by_cases hc : (r == ρ') = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp [valContainsSymBWithTy] at hcw
      · cases hw
    · intro r₁ w₁ _ _ hw₁ hcw₁ _ _ _ _ _
      by_cases hc : (r₁ == ρ') = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₁
      · subst hw₁; simp [valContainsSymBWithTy] at hcw₁
      · cases hw₁
    · intro r p hp
      by_cases hc : Ty.containsRegion r τ_in = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hp
      · subst hp
        refine ⟨σ, τ_in, rfl, hfresh, by rw [tyNoRefInRef_eq]; exact hnr, fun τ_sv hcv => ?_⟩
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rw [hcv.2]; exact ⟨EqUpToRegions.refl _, tyRefRegionsMatch_refl_dg [r] _⟩
      · cases hp
    · intro r σ'
      by_cases hc : Ty.containsRegion r τ_in = Bool.true <;> simp [hc, AbsProj.isProjLoans, AbsProj.symId]
      by_cases he : σ = σ' <;> simp [he]
  | @symProj τ σ _ _ hfresh _ hnr =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ' τ' hc; simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, _⟩; exact hfresh
    · intro σ' τ₁ τ₂ hc1 hc2; simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc1 hc2; exact hc1.2.symm.trans hc2.2
    · intro σ' τ' hc; simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2, tyNoRefInRef_eq]; exact hnr
    · intro r w _ _ hw; by_cases hc : Ty.containsRegion r τ = Bool.true <;> simp [hc] at hw
    · intro r₁ w₁ _ _ hw₁; by_cases hc : Ty.containsRegion r₁ τ = Bool.true <;> simp [hc] at hw₁
    · intro r p hp
      by_cases hc : Ty.containsRegion r τ = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hp
      · subst hp
        refine ⟨σ, τ, rfl, hfresh, by rw [tyNoRefInRef_eq]; exact hnr, fun τ_sv hcv => ?_⟩
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rw [hcv.2]; exact ⟨EqUpToRegions.refl _, tyRefRegionsMatch_refl_dg [r] _⟩
      · cases hp
    · intro r σ'
      by_cases hc : Ty.containsRegion r τ = Bool.true <;> simp [hc, AbsProj.isProjLoans, AbsProj.symId]
      by_cases he : σ = σ' <;> simp [he]

private theorem val_activeLoansMutData_countP_le_dg (ℓ : Loan) (v : Val) :
    (v.activeLoansMutData.countP fun p => p.1 == ℓ) ≤ v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' τ =>
    simp only [Val.activeLoansMutData, List.countP_cons, List.countP_nil, Val.countLoanMut]
    by_cases he : ℓ' = ℓ <;> simp [he]
  | pair _ _ ih₀ ih₁ => simp only [Val.activeLoansMutData, List.countP_append, Val.countLoanMut]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeLoansMutData, Val.countLoanMut] using ih
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => exact Nat.zero_le _

private theorem val_activeBorrowsMutData_countP_le_dg (ℓ : Loan) (v : Val) :
    (v.activeBorrowsMutData.countP fun p => p.1 == ℓ) ≤ v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' v' =>
    simp only [Val.activeBorrowsMutData, List.countP_cons, List.countP_nil, Val.countBorrowMut]
    by_cases he : ℓ' = ℓ <;> simp [he]
  | pair _ _ ih₀ ih₁ => simp only [Val.activeBorrowsMutData, List.countP_append, Val.countBorrowMut]; omega
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeBorrowsMutData, Val.countBorrowMut] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => exact Nat.zero_le _

private theorem list_countP_flatMap_le_dg {α β : Type _} (f : α → List β) (p : β → Bool) (cnt : α → Nat)
    (hle : ∀ a, (f a).countP p ≤ cnt a) :
    ∀ xs : List α, ((xs.flatMap f).countP p) ≤ (xs.map cnt).sum
  | [] => Nat.zero_le _
  | x :: xs => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
    have hx := hle x; have hxs := list_countP_flatMap_le_dg f p cnt hle xs; omega

private theorem list_nodup_of_key_countP_le_one_dg {α κ β : Type _} [BEq κ] [LawfulBEq κ]
    (f : α → κ × β) :
    ∀ {xs : List α}, (∀ k, (xs.countP fun x => (f x).1 == k) ≤ 1) →
      (xs.map f).Nodup
  | [], _ => .nil
  | x :: xs, hle => by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, list_nodup_of_key_countP_le_one_dg f fun k => by
      have := hle k; simp only [List.countP_cons] at this; omega⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have hx := hle (f x).1
    simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte] at hx
    have hpos : 0 < xs.countP fun z => (f z).1 == (f x).1 :=
      List.countP_pos_iff.mpr ⟨y, hy, by rw [hfy]; simp⟩
    omega

private theorem projPartitionOk_not_fresh_dg {Ω : State} {inProjs : List AbsProj}
    (hpart : InstSig.projPartitionOk Ω inProjs = Bool.true)
    {σ : SymId} {τ' : Ty} {R' : List RegionVar} (hm : AbsProj.projBorrows σ τ' R' ∈ inProjs) :
    ¬ Ω.FreshSym σ :=
  InstSig.projPartitionOk_not_fresh hpart hm

private theorem state_set_update_sym_props_dg {Ω_n Ω_abs Ω' : State}
    {As : List RegionAbs} {h : Hole} {v_p v_out : Val} {u : Unnamed}
    (hall_fin : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω') :
    let Ω_fin := Ω'.set (.unnamed u) v_p
    Ω_fin.abs = Ω_n.abs ++ As ∧
    (∀ σ, σ ∈ stateValSymBs Ω_fin → σ ∈ stateValSymBs Ω_n ∨ σ ∈ valAllSymBs v_out ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymB σ w = Bool.true) ∧
    (∀ σ τ, stateContainsSymBWithTy Ω_fin σ τ → stateContainsSymBWithTy Ω_n σ τ ∨
      valContainsSymBWithTy v_out σ τ = Bool.true ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymBWithTy w σ τ = Bool.true) ∧
    (∀ σ, Ω_fin.containsValsSym σ → Ω_n.containsValsSym σ ∨ v_out.containsSym σ = Bool.true ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, w.containsSym σ = Bool.true) := by
  intro Ω_fin
  have habs' : Ω'.abs = Ω_abs.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  have habs_fin : Ω_fin.abs = Ω_n.abs ++ As := by change Ω'.abs = _; rw [habs', habs]; rfl
  have hall_abs : Ω_abs.AllUniqueAbs := by change (Ω_abs.abs.map RegionAbs.absId).Nodup; rw [← habs']; exact hall_fin
  have hmem_abs_split : ∀ {σ}, σ ∈ stateValSymBs Ω_abs →
      σ ∈ stateValSymBs Ω_n ∨ ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymB σ w = Bool.true := fun hm => by
    rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · left; rw [mem_stateValSymBs_iff]; left; refine ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; rw [mem_stateValSymBs_iff]; right; exact ⟨A, hΩ, w, hw, hc⟩
      · right; exact ⟨A, hAs, w, hw, hc⟩
  have hsymB_abs_split : ∀ {σ τ}, stateContainsSymBWithTy Ω_abs σ τ →
      stateContainsSymBWithTy Ω_n σ τ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymBWithTy w σ τ = Bool.true := fun hm => by
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · left; refine .inl ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; exact .inr ⟨A, hΩ, w, hw, hc⟩
      · right; exact ⟨A, hAs, w, hw, hc⟩
  have hval_abs_split : ∀ {σ}, Ω_abs.containsValsSym σ →
      Ω_n.containsValsSym σ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, w.containsSym σ = Bool.true := fun hm => by
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, hcs⟩
    · left; refine .inl ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcs
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; exact .inr ⟨A, hΩ, List.any_eq_true.mpr ⟨w, hw, hcw⟩⟩
      · right; exact ⟨A, hAs, w, hw, hcw⟩
  refine ⟨habs_fin, fun σ hm => ?_, fun σ τ hm => ?_, fun σ hm => ?_⟩
  · rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hmem_abs_split (mem_stateValSymBs_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases mem_stateValSymBs_of_update hall_abs hupd ((mem_stateValSymBs_iff).mpr (.inl ⟨id, v, hg, hc⟩)) with h0 | h1
        · exact (hmem_abs_split h0).imp_right .inr
        · exact .inr (.inl h1)
    · rw [State.set_abs] at hA
      rcases mem_stateValSymBs_of_update hall_abs hupd ((mem_stateValSymBs_iff).mpr (.inr ⟨A, hA, w, hw, hc⟩)) with h0 | h1
      · exact (hmem_abs_split h0).imp_right .inr
      · exact .inr (.inl h1)
  · rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hsymB_abs_split (stateContainsSymBWithTy_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases stateContainsSymBWithTy_of_update hall_abs hupd (.inl ⟨id, v, hg, hc⟩) with h0 | h1
        · exact (hsymB_abs_split h0).imp_right .inr
        · exact .inr (.inl h1)
    · rw [State.set_abs] at hA
      rcases stateContainsSymBWithTy_of_update hall_abs hupd (.inr ⟨A, hA, w, hw, hc⟩) with h0 | h1
      · exact (hsymB_abs_split h0).imp_right .inr
      · exact .inr (.inl h1)
  · rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, hcs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hval_abs_split (EnvStateITree.containsValsSym_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases EnvStateITree.containsValsSym_of_update hupd (.inl ⟨id, v, hg, hc⟩) with h0 | h1
        · exact .inr (.inl h0)
        · exact (hval_abs_split h1).imp_right .inr
    · rw [State.set_abs] at hA
      rcases EnvStateITree.containsValsSym_of_update hupd (.inr ⟨A, hA, hcs⟩) with h0 | h1
      · exact .inr (.inl h0)
      · exact (hval_abs_split h1).imp_right .inr

private theorem list_countP_le_one_eq_dg {α : Type _} (p : α → Bool) :
    ∀ {xs : List α}, xs.countP p ≤ 1 →
      ∀ {a b}, a ∈ xs → b ∈ xs → p a = Bool.true → p b = Bool.true → a = b := by
  intro xs; induction xs with
  | nil => intro _ _ _ ha; cases ha
  | cons x xs ih =>
    intro hc a b ha hb hpa hpb
    simp only [List.countP_cons] at hc
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · simp only [hpa, ↓reduceIte] at hc
      have hpos : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩; omega
    · simp only [hpb, ↓reduceIte] at hc
      have hpos : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩; omega
    · exact ih (by omega) ha' hb' hpa hpb

private theorem absList_countP_sum_le_one_eq_dg (p : AbsProj → Bool) :
    ∀ {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup →
      (xs.map fun A => A.projs.countP p).sum ≤ 1 →
      ∀ {A₁ A₂ : RegionAbs} {q₁ q₂ : AbsProj},
        A₁ ∈ xs → A₂ ∈ xs → q₁ ∈ A₁.projs → q₂ ∈ A₂.projs →
        p q₁ = Bool.true → p q₂ = Bool.true →
        A₁.absId = A₂.absId ∧ q₁ = q₂ := by
  intro xs; induction xs with
  | nil => intro _ _ _ _ _ _ ha; cases ha
  | cons A xs ih =>
    intro hnd hsum A₁ A₂ q₁ q₂ hA₁ hA₂ hq₁ hq₂ hp₁ hp₂
    simp only [List.map_cons, List.nodup_cons, List.sum_cons] at hnd hsum
    rcases List.mem_cons.mp hA₁ with rfl | hA₁' <;> rcases List.mem_cons.mp hA₂ with rfl | hA₂'
    · exact ⟨rfl, list_countP_le_one_eq_dg p (by omega) hq₁ hq₂ hp₁ hp₂⟩
    · have h1 : 0 < A₁.projs.countP p := List.countP_pos_iff.mpr ⟨q₁, hq₁, hp₁⟩
      have h2 : 0 < (xs.map fun B => B.projs.countP p).sum :=
        list_sum_map_pos_of_mem_pos_dg hA₂' (List.countP_pos_iff.mpr ⟨q₂, hq₂, hp₂⟩)
      omega
    · have h1 : 0 < (xs.map fun B => B.projs.countP p).sum :=
        list_sum_map_pos_of_mem_pos_dg hA₁' (List.countP_pos_iff.mpr ⟨q₁, hq₁, hp₁⟩)
      have h2 : 0 < A₂.projs.countP p := List.countP_pos_iff.mpr ⟨q₂, hq₂, hp₂⟩
      omega
    · exact ih hnd.2 (by omega) hA₁' hA₂' hq₁ hq₂ hp₁ hp₂

private theorem list_sum_map_countP_eq_countP_flatMap_dg {α β : Type _} (g : α → List β) (p : β → Bool) :
    ∀ xs : List α, (xs.map fun x => (g x).countP p).sum = (xs.flatMap g).countP p
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.countP_append,
      list_sum_map_countP_eq_countP_flatMap_dg g p xs]

private theorem state_not_freshSym_of_proj_dg {Ω : State} {A : RegionAbs} {p : AbsProj} {σ : SymId}
    (hA : A ∈ Ω.abs) (hp : p ∈ A.projs) (hs : p.containsSym σ = Bool.true) :
    ¬ Ω.FreshSym σ := fun hfr =>
  hfr (.inr ⟨A, hA, by simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨p, hp, hs⟩⟩)

private theorem state_not_freshSym_of_symB_dg {Ω : State} {σ : SymId} {τ : Ty}
    (h : stateContainsSymBWithTy Ω σ τ) : ¬ Ω.FreshSym σ := fun hfr => by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact hfr (.inl ⟨id, v, hg, valContainsSymBWithTy_imp_containsSym_dg hc⟩)
  · exact hfr (.inr ⟨A, hA, by simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨v, hv, valContainsSymBWithTy_imp_containsSym_dg hc⟩⟩)

private theorem state_not_freshSym_of_stateValSymBs_dg {Ω : State} {σ : SymId}
    (h : σ ∈ stateValSymBs Ω) : ¬ Ω.FreshSym σ := fun hfr => by
  rw [mem_stateValSymBs_iff] at h
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact hfr (.inl ⟨id, v, hg, valContainsSymB_imp_containsSym_dg hc⟩)
  · exact hfr (.inr ⟨A, hA, by simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨v, hv, valContainsSymB_imp_containsSym_dg hc⟩⟩)

private theorem buildDagAbsList_countP_sum_dg
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (P_in P_out : RegionVar → List AbsProj) (A_in A_out : RegionVar → List Val × List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) (p : AbsProj → Bool) :
    (∀ r ∈ regions, ((P_in r ++ P_out r).countP p) = 0) →
    ((buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives (fun _ => [])
        (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
        (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) pipeChildTys outerEdgeTys outlEdgeTys noPureShr).map
        fun (A : RegionAbs) => A.projs.countP p).sum =
      (regions.map fun r => ((A_in r).2 ++ (A_out r).2).countP p).sum := by
  intro hp
  have aux : ∀ xs : List RegionVar, (∀ r ∈ xs, ((P_in r ++ P_out r).countP p) = 0) →
      ((xs.flatMap fun ρ =>
        let mainPairs := absIds.zip regions
        let pipePairs := pipeIds.zip nestedInner
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
        let outlEdgesOut :=
          (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
        let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
          (lookupDagAbsId? mainPairs)
        if nestedInner.contains ρ then
          let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
          let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
            (lookupDagAbsId? mainPairs)
          [ { absId := id_pipe, regions := [ρ], vals := [], projs := P_in ρ ++ P_out ρ,
              waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
            { absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := (A_in ρ).2 ++ (A_out ρ).2,
              waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
        else
          [ { absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := (A_in ρ).2 ++ (A_out ρ).2,
              waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]).map
        fun (A : RegionAbs) => A.projs.countP p).sum =
      (xs.map fun r => ((A_in r).2 ++ (A_out r).2).countP p).sum := fun xs hxs => by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      have hpend := hxs r (.head _)
      have ihr := ih (fun r' hr' => hxs r' (.tail _ hr'))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ihr ⊢
      rw [ihr]; by_cases hc : nestedInner.contains r <;>
        simp only [hc, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, Nat.add_zero, hpend, Nat.zero_add]
  exact aux regions hp

private theorem buildDagAbsList_projLoans_sublist_dg
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (P_in P_out : RegionVar → List AbsProj) (A_in A_out : RegionVar → List Val × List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) (f_l : AbsProj → Bool) :
    (∀ r ∈ regions, ((A_in r).2.filter f_l).flatMap AbsProj.regions = []) →
    (∀ r ∈ regions, ((P_in r ++ P_out r).filter f_l).flatMap AbsProj.regions = []) →
    List.Sublist
      ((buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives (fun _ => [])
          (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
          (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) pipeChildTys outerEdgeTys outlEdgeTys noPureShr).flatMap
          fun (A : RegionAbs) => (A.projs.filter f_l).flatMap AbsProj.regions)
      (regions.flatMap fun r => (((A_out r).2).filter f_l).flatMap AbsProj.regions) := by
  intro h_in h_pipe
  have aux : ∀ xs : List RegionVar,
      (∀ r ∈ xs, ((A_in r).2.filter f_l).flatMap AbsProj.regions = []) →
      (∀ r ∈ xs, ((P_in r ++ P_out r).filter f_l).flatMap AbsProj.regions = []) →
      List.Sublist
        ((xs.flatMap fun ρ =>
          let mainPairs := absIds.zip regions
          let pipePairs := pipeIds.zip nestedInner
          let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
          let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
          let outlEdgesOut :=
            (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
              fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
          let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
            (lookupDagAbsId? mainPairs)
          if nestedInner.contains ρ then
            let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
            let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
              (lookupDagAbsId? mainPairs)
            [ { absId := id_pipe, regions := [ρ], vals := [], projs := P_in ρ ++ P_out ρ,
                waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
              { absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := (A_in ρ).2 ++ (A_out ρ).2,
                waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
          else
            [ { absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := (A_in ρ).2 ++ (A_out ρ).2,
                waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]).flatMap
          fun (A : RegionAbs) => (A.projs.filter f_l).flatMap AbsProj.regions)
        (xs.flatMap fun r => (((A_out r).2).filter f_l).flatMap AbsProj.regions) := by
    intro xs h1 h2
    induction xs with
    | nil => exact .slnil
    | cons r rs ih =>
      have h1r := h1 r (.head _); have h2r := h2 r (.head _)
      simp only [List.filter_append, List.flatMap_append] at h2r
      have ihr := ih (fun r' hr' => h1 r' (.tail _ hr')) (fun r' hr' => h2 r' (.tail _ hr'))
      simp only [List.flatMap_cons]
      by_cases hc : nestedInner.contains r <;> simp only [hc, ↓reduceIte, Bool.false_eq_true,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.filter_append]
      · rw [h2r, h1r, List.nil_append, List.nil_append]; exact List.Sublist.append (.refl _) ihr
      · rw [h1r, List.nil_append]; exact List.Sublist.append (.refl _) ihr
  exact aux regions h_in h_pipe

private theorem stateProjWF_core_dg {Ω_n Ω_fin : State}
    {regions : List RegionVar} {paramTys : List Ty} {argVals : List Val}
    {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hproj_n : StateProjWF Ω_n)
    (hinst : InstSigDag Ω_n regions paramTys argVals retTy outlives As v_out)
    (_hall_fin : Ω_fin.AllUniqueAbs)
    (hlm_fin : Ω_fin.UniqueLoanMut)
    (hbm_fin : Ω_fin.UniqueBorrowMut)
    (hargs_sb : ∀ σ, (argVals.map (valCountSymB_dg σ)).sum ≤ 1 ∧
      (∀ v ∈ argVals, σ ∈ valAllSymBs v → σ ∉ stateValSymBs Ω_n))
    (hfin_abs : Ω_fin.abs = Ω_n.abs ++ As)
    (hfin_sb : ∀ σ, σ ∈ stateValSymBs Ω_fin → σ ∈ stateValSymBs Ω_n ∨ σ ∈ valAllSymBs v_out ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymB σ w = Bool.true)
    (hfin_symB : ∀ σ τ, stateContainsSymBWithTy Ω_fin σ τ → stateContainsSymBWithTy Ω_n σ τ ∨
      valContainsSymBWithTy v_out σ τ = Bool.true ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymBWithTy w σ τ = Bool.true) :
    StateProjWF Ω_fin := by
  cases hinst with
  | @mk A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ hdag _ hnd _ _ _ _
      htyped hin hA_in hout _ _ hpart _ hwsDag _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId _ _ hnoStaticReg _ hretShape =>
    let regions' := regions ++ [staticRegion]
    have hnoStaticMem : staticRegion ∉ regions := fun hm => by
      have hc := List.contains_iff_mem.mpr hm; rw [hnoStaticReg] at hc; cases hc
    let A_in' : RegionVar → List Val × List AbsProj := fun r => if regions.contains r then A_in r else ([], [])
    have hA_out_st_p : (A_out staticRegion).2 = [] := (hout.staticRegion_spec hretShape).1
    have hnsum := (wellShapedDagSig_unfold_ne hdag hwsDag).2.2.1
    obtain ⟨hin_vals_noSym, hin_projs_cases₀, hin_pb_cnt_le₀⟩ := projInputsDag_symWFInfo hnsum htyped hin
    have hin_vals_noSym' : ∀ r ∈ regions', ∀ w ∈ (A_in' r).1, ∀ σ τ,
        valContainsSymBWithTy w σ τ = Bool.false ∧
        valContainsAnySymWithTy w σ τ = Bool.false ∧
        w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w := by
      intro r hr w hw σ τ
      rcases List.mem_append.mp hr with hr_reg | hr_st
      · dsimp only [A_in'] at hw; simp only [List.contains_iff_mem.mpr hr_reg, ↓reduceIte, hA_in r hr_reg] at hw
        exact hin_vals_noSym r hr_reg w hw σ τ
      · rw [List.mem_singleton.mp hr_st] at hw; dsimp only [A_in'] at hw; simp [hnoStaticMem] at hw
    have hin_projs_cases : ∀ r ∈ regions', ∀ p ∈ (A_in' r).2,
        ∃ σ τ, p = .projBorrows σ τ [r] ∧ 1 ≤ (argVals.map (valCountSymB_dg σ)).sum := by
      intro r hr p hp
      rcases List.mem_append.mp hr with hr_reg | hr_st
      · dsimp only [A_in'] at hp; simp only [List.contains_iff_mem.mpr hr_reg, ↓reduceIte] at hp
        exact hin_projs_cases₀ r hr_reg p hp
      · rw [List.mem_singleton.mp hr_st] at hp; dsimp only [A_in'] at hp; simp [hnoStaticMem] at hp
    have hin_pb_cnt_le : ∀ r ∈ regions', ∀ σ,
        ((A_in' r).2.countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ (argVals.map (valCountSymB_dg σ)).sum := by
      intro r hr σ
      rcases List.mem_append.mp hr with hr_reg | hr_st
      · dsimp only [A_in']; simp only [List.contains_iff_mem.mpr hr_reg, ↓reduceIte]
        exact hin_pb_cnt_le₀ r hr_reg σ
      · rw [List.mem_singleton.mp hr_st]; dsimp only [A_in']; simp [hnoStaticMem]
    have hout_sym : (∀ σ, v_out.containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
        (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω_n.FreshSym σ) :=
      ⟨fun σ hc => hout.freshSym_of_containsSym_val σ hc,
       fun r w σ hw hcw => hout.freshSym_of_containsSym_abs σ (.inl ⟨r, .inl ⟨w, hw, hcw⟩⟩)⟩
    obtain ⟨_, _, hout_inValNoRefInRef, hout_absValFresh, _, hout_projsSpec, hout_projsAtMostOne⟩ :=
      projOutputDag_symWFInfo hout
    have hpipe_in : ∀ r ∈ regions, ∀ p ∈ P_in r, p.isPendingProjLoans = Bool.true :=
      fun r hr => (hin r hr).pipe_pendingProjLoans_only
    have hpipe_out : ∀ r p, p ∈ P_out r → p.isPendingProjBorrows = Bool.true :=
      fun r => hout.pendingProjBorrows_only r
    have hAs_shape : ∀ A ∈ buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys paramTys retTy) outlives (fun _ => [])
        (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
        (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
        mkStaticOutAbs staticId (A_out staticRegion).1,
        (A.vals = [] ∧ ∀ p ∈ A.projs, p.isProjLoans = Bool.false ∧ p.isProjBorrows = Bool.false) ∨
        (∃ r ∈ regions', A.vals = (A_in' r).1 ++ (A_out r).1 ∧ A.projs = (A_in' r).2 ++ (A_out r).2 ∧ A.regions = [r]) := by
      intro A hA
      rcases List.mem_append.mp hA with hA_fin | hA_st
      · rcases buildDagAbsList_mem_cases hA_fin with ⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩
        · left; refine ⟨rfl, fun p hp => ?_⟩
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have hpl := hpipe_in r hr p hp_in
            cases p <;> simp [AbsProj.isPendingProjLoans] at hpl <;> simp [AbsProj.isProjLoans, AbsProj.isProjBorrows]
          · have hpb := hpipe_out r p hp_out
            cases p <;> simp [AbsProj.isPendingProjBorrows] at hpb <;> simp [AbsProj.isProjLoans, AbsProj.isProjBorrows]
        · right; refine ⟨r, List.mem_append_left _ hr, ?_, ?_, rfl⟩ <;>
            (dsimp only [A_in']; simp [hr])
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
        right; refine ⟨staticRegion, List.mem_append_right _ List.mem_cons_self, ?_, ?_, rfl⟩
        · dsimp only [A_in']; simp [hnoStaticMem]
        · dsimp only [A_in']; simp [hnoStaticMem, hA_out_st_p]
    have hAs_projLoans_regions : ∀ σ, List.Sublist
        (((buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
            (outerRegionsOfInnerDagTys paramTys retTy) outlives (fun _ => [])
            (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
            (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) pipeChildTys outerEdgeTys outlEdgeTys noPureShr) ++
            mkStaticOutAbs staticId (A_out staticRegion).1).flatMap
            fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
        (regions.flatMap fun r => (((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      intro σ
      rw [List.flatMap_append]
      have hst_nil : ((mkStaticOutAbs staticId (A_out staticRegion).1).flatMap
          fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro A hA; obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA; rfl
      rw [hst_nil, List.append_nil]
      let f_l : AbsProj → Bool := fun p => p.isProjLoans && (p.symId == σ)
      refine buildDagAbsList_projLoans_sublist_dg _ _ _ _ _ _ P_in P_out A_in A_out pipeChildTys outerEdgeTys outlEdgeTys noPureShr f_l
        (fun r hr => by
          rw [List.flatMap_eq_nil_iff]; intro q hq
          have hqm := List.mem_filter.mp hq
          obtain ⟨_, _, rfl, _⟩ := hin_projs_cases₀ r hr q hqm.1
          simp [f_l, AbsProj.isProjLoans] at hqm)
        (fun r hr => by
          rw [List.flatMap_eq_nil_iff]; intro q hq
          have hqm := List.mem_filter.mp hq
          rcases List.mem_append.mp hqm.1 with h1 | h2
          · have hpl := hpipe_in r hr q h1
            cases q <;> simp [AbsProj.isPendingProjLoans] at hpl <;> simp [f_l, AbsProj.isProjLoans] at hqm
          · have hpb := hpipe_out r q h2
            cases q <;> simp [AbsProj.isPendingProjBorrows] at hpb <;> simp [f_l, AbsProj.isProjLoans] at hqm)
    have has_val_noSym : ∀ (A : RegionAbs), A ∈ buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys paramTys retTy) outlives (fun _ => [])
        (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
        (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
        mkStaticOutAbs staticId (A_out staticRegion).1 →
        ∀ w ∈ A.vals, ∀ σ τ,
        (valContainsSymBWithTy w σ τ = Bool.true → Ω_n.FreshSym σ) ∧
        (valContainsAnySymWithTy w σ τ = Bool.true → Ω_n.FreshSym σ) ∧
        (valContainsSymB σ w = Bool.true → Ω_n.FreshSym σ) ∧
        (w.containsSym σ = Bool.true → Ω_n.FreshSym σ) := by
      intro A hA w hw σ τ
      rcases hAs_shape A hA with ⟨hvnil, _⟩ | ⟨r, hr, hvals, _⟩
      · rw [hvnil] at hw; cases hw
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with hw_in | hw_out
        · have hno := hin_vals_noSym' r hr w hw_in σ τ
          exact ⟨(fun h => by rw [hno.1] at h; cases h), (fun h => by rw [hno.2.1] at h; cases h),
            fun h => False.elim (hno.2.2.2 ((mem_valAllSymBs_iff).mpr h)),
            fun h => by rw [hno.2.2.1] at h; cases h⟩
        · exact ⟨fun h => hout_sym.2 r w σ hw_out (valContainsSymBWithTy_imp_containsSym_dg h),
            fun h => hout_sym.2 r w σ hw_out (val_containsAnySymWithTy_imp_containsSym_dg h),
            fun h => hout_sym.2 r w σ hw_out (valContainsSymB_imp_containsSym_dg h),
            fun h => hout_sym.2 r w σ hw_out h⟩
    have hmem_inProjs : ∀ {A : RegionAbs} {p : AbsProj}, A ∈ buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys paramTys retTy) outlives (fun _ => [])
        (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
        (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
        mkStaticOutAbs staticId (A_out staticRegion).1 → p ∈ A.projs →
        p.isProjBorrows = Bool.true →
        ∃ r ∈ regions', p ∈ (A_in' r).2 ∧ p ∈ regions.flatMap (fun ρ => (A_in ρ).2) := by
      intro A p hA hp hpb
      rcases hAs_shape A hA with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
      · rw [(hp_no p hp).2] at hpb; cases hpb
      · rw [hprojs] at hp
        rcases List.mem_append.mp hp with hp_in | hp_out
        · refine ⟨r, hr, hp_in, ?_⟩
          rcases List.mem_append.mp hr with hr_reg | hr_st
          · dsimp only [A_in'] at hp_in; simp only [List.contains_iff_mem.mpr hr_reg, ↓reduceIte] at hp_in
            exact List.mem_flatMap.mpr ⟨r, hr_reg, hp_in⟩
          · rw [List.mem_singleton.mp hr_st] at hp_in; dsimp only [A_in'] at hp_in; simp [hnoStaticMem] at hp_in
        · obtain ⟨σ', τ', rfl, _⟩ := hout_projsSpec r p hp_out; cases hpb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. inSlotNodup
      intro A hA; rw [hfin_abs] at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hproj_n.inSlotNodup A hΩ
      · have hnd_lm : (A.loansMutData.map fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)).Nodup := by
          apply list_nodup_of_key_countP_le_one_dg (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))
          intro k; cases k with
          | loan ℓ =>
            have h1 : (A.loansMutData.countP fun x => (SlotKey.loan x.1 == SlotKey.loan ℓ)) =
                A.loansMutData.countP fun x => x.1 == ℓ := by
              congr 1; funext x; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, SlotKey.loan.injEq]
            rw [h1]
            have h2 := list_countP_flatMap_le_dg Val.activeLoansMutData _ (Val.countLoanMut ℓ)
              (val_activeLoansMutData_countP_le_dg ℓ) A.vals
            have h3 := (atMostOneLoanMut_iff.mp (hlm_fin ℓ)).2.2.1
            unfold absSumCnt at h3
            have hA_fin : A ∈ Ω_fin.abs := by rw [hfin_abs]; exact List.mem_append.mpr (.inr hAs)
            have h4 := list_le_sum_of_mem (ns := Ω_fin.abs.map fun B => listSumCnt (Val.countLoanMut ℓ) B.vals)
              (List.mem_map.mpr ⟨A, hA_fin, rfl⟩)
            dsimp only [RegionAbs.loansMutData] at ⊢
            dsimp only [listSumCnt] at h3 h4
            omega
          | symProj _ _ | pending _ _ | childOut _ _ _ =>
            refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun x _ => ?_)) (Nat.zero_le _)
            simp [beq_iff_eq]
        have hnd_pl : A.projLoansData.Nodup := by
          rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
          · have hnil : A.projLoansData = [] := by
              unfold RegionAbs.projLoansData; rw [List.filterMap_eq_nil_iff]
              intro q hq; obtain ⟨hnL, _⟩ := hp_no q hq
              cases q <;> simp [AbsProj.isProjLoans] at hnL <;> simp [AbsProj.projLoansSlotData?]
            rw [hnil]; exact .nil
          · have hle1 : ∀ σ, (A.projs.countP fun q => q.isProjLoans && (q.symId == σ)) ≤ 1 := fun σ => by
              rw [hprojs, List.countP_append]
              have h0 : ((A_in' r).2.countP fun q => q.isProjLoans && (q.symId == σ)) = 0 := by
                rw [List.countP_eq_zero]; intro q hq hqp
                obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hq
                simp [AbsProj.isProjLoans] at hqp
              rw [h0, Nat.zero_add]; exact hout_projsAtMostOne r σ
            unfold RegionAbs.projLoansData
            let xs : List AbsProj := A.projs.filter fun q => q.projLoansSlotData?.isSome
            have heq_map : A.projs.filterMap AbsProj.projLoansSlotData? =
                xs.map (fun q => match q.projLoansSlotData? with | some x => x | none => (.loan 0, .bool)) := by
              dsimp [xs]; induction A.projs with
              | nil => rfl
              | cons q qs ih => simp only [List.filterMap_cons, List.filter_cons]; cases hq : q.projLoansSlotData? <;> simp [hq, ih]
            have hcnt : ∀ k, (xs.countP fun q => match q.projLoansSlotData? with | some x => x.1 == k | none => false) ≤ 1 := fun k => by
              cases k with
              | loan _ | pending _ _ | childOut _ _ _ =>
                refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun q _ => ?_)) (Nat.zero_le _)
                cases q with
                | projLoans σ τ R => simp only [AbsProj.projLoansSlotData?]; cases giveBackDataTy? R τ <;> simp [beq_iff_eq]
                | _ => simp [AbsProj.projLoansSlotData?]
              | symProj σ R =>
                have hle_q : xs.countP
                    (fun q => match q.projLoansSlotData? with | some x => x.1 == .symProj σ R | none => false) ≤
                    A.projs.countP (fun q => q.isProjLoans && (q.symId == σ)) := by
                  dsimp [xs]; induction A.projs with
                  | nil => exact Nat.le_refl _
                  | cons q qs ih =>
                    simp only [List.filter_cons]; cases hq : q.projLoansSlotData? with
                    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.countP_cons]; omega
                    | some x =>
                      simp only [Option.isSome_some, ↓reduceIte, List.countP_cons, hq]
                      have himp : (x.1 == .symProj σ R) = Bool.true →
                          (q.isProjLoans && (q.symId == σ)) = Bool.true := fun hx => by
                        cases q with
                        | projLoans σ' τ' R' =>
                          simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
                          obtain ⟨dty, _, rfl⟩ := hq; simp only [beq_iff_eq] at hx; cases hx
                          simp [AbsProj.isProjLoans, AbsProj.symId]
                        | _ => simp [AbsProj.projLoansSlotData?] at hq
                      split <;> split <;> try omega
                      next h1 h2 => exfalso; exact h2 (himp h1)
                exact Nat.le_trans hle_q (hle1 σ)
            rw [heq_map]
            exact list_nodup_of_key_countP_le_one_dg _ fun k => by
              have hle := hcnt k
              have hcongr :
                  (xs.countP fun x => (match x.projLoansSlotData? with | some x => x | none => (.loan 0, .bool)).1 == k) =
                  (xs.countP fun q => match q.projLoansSlotData? with | some x => x.1 == k | none => false) :=
                List.countP_congr fun q hq => by
                  have hsome : q.projLoansSlotData?.isSome = true := (List.mem_filter.mp hq).2
                  cases hqo : q.projLoansSlotData? with | none => simp [hqo] at hsome | some x => simp
              rw [hcongr]; exact hle
        exact List.nodup_append.mpr ⟨hnd_lm, hnd_pl, fun x hx₁ x' hx₂ heq => by
          subst heq
          obtain ⟨⟨ℓ, τ⟩, _, h1⟩ := List.mem_map.mp hx₁
          obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hx₂
          cases q <;> simp [AbsProj.projLoansSlotData?] at hq
          obtain ⟨_, _, h2⟩ := hq; rw [← h1] at h2; cases h2⟩
    · -- 2. outSlotNodup
      intro A hA; rw [hfin_abs] at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hproj_n.outSlotNodup A hΩ
      · have hnd_bm : (A.borrowsMutData.map fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)).Nodup := by
          apply list_nodup_of_key_countP_le_one_dg (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))
          intro k; cases k with
          | loan ℓ =>
            have h1 : (A.borrowsMutData.countP fun x => (SlotKey.loan x.1 == SlotKey.loan ℓ)) =
                A.borrowsMutData.countP fun x => x.1 == ℓ := by
              congr 1; funext x; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, SlotKey.loan.injEq]
            rw [h1]
            have h2 := list_countP_flatMap_le_dg Val.activeBorrowsMutData _ (Val.countBorrowMut ℓ)
              (val_activeBorrowsMutData_countP_le_dg ℓ) A.vals
            have h3 := (atMostOneBorrowMut_iff.mp (hbm_fin ℓ)).2.2.1
            unfold absSumCnt at h3
            have hA_fin : A ∈ Ω_fin.abs := by rw [hfin_abs]; exact List.mem_append.mpr (.inr hAs)
            have h4 := list_le_sum_of_mem (ns := Ω_fin.abs.map fun B => listSumCnt (Val.countBorrowMut ℓ) B.vals)
              (List.mem_map.mpr ⟨A, hA_fin, rfl⟩)
            dsimp only [RegionAbs.borrowsMutData] at ⊢
            dsimp only [listSumCnt] at h3 h4
            omega
          | symProj _ _ | pending _ _ | childOut _ _ _ =>
            refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun x _ => ?_)) (Nat.zero_le _)
            simp [beq_iff_eq]
        have hnd_pb : A.projBorrowsData.Nodup := by
          rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
          · have hnil : A.projBorrowsData = [] := by
              unfold RegionAbs.projBorrowsData; rw [List.filterMap_eq_nil_iff]
              intro q hq; obtain ⟨_, hnB⟩ := hp_no q hq
              cases q <;> simp [AbsProj.isProjBorrows] at hnB <;> simp [AbsProj.projBorrowsSlotData?]
            rw [hnil]; exact .nil
          · have hle1 : ∀ σ, (A.projs.countP fun q => q.isProjBorrows && (q.symId == σ)) ≤ 1 := fun σ => by
              rw [hprojs, List.countP_append]
              have h0 : ((A_out r).2.countP fun q => q.isProjBorrows && (q.symId == σ)) = 0 := by
                rw [List.countP_eq_zero]; intro q hq hqp
                obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q hq
                simp [AbsProj.isProjBorrows] at hqp
              rw [h0, Nat.add_zero]
              exact Nat.le_trans (hin_pb_cnt_le r hr σ) (hargs_sb σ).1
            unfold RegionAbs.projBorrowsData
            let xs : List AbsProj := A.projs.filter fun q => q.projBorrowsSlotData?.isSome
            have heq_map : A.projs.filterMap AbsProj.projBorrowsSlotData? =
                xs.map (fun q => match q.projBorrowsSlotData? with | some x => x | none => (.loan 0, .bool)) := by
              dsimp [xs]; induction A.projs with
              | nil => rfl
              | cons q qs ih => simp only [List.filterMap_cons, List.filter_cons]; cases hq : q.projBorrowsSlotData? <;> simp [hq, ih]
            have hcnt : ∀ k, (xs.countP fun q => match q.projBorrowsSlotData? with | some x => x.1 == k | none => false) ≤ 1 := fun k => by
              cases k with
              | loan _ | pending _ _ | childOut _ _ _ =>
                refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun q _ => ?_)) (Nat.zero_le _)
                cases q with
                | projBorrows σ τ R => simp only [AbsProj.projBorrowsSlotData?]; cases giveBackDataTy? R τ <;> simp [beq_iff_eq]
                | _ => simp [AbsProj.projBorrowsSlotData?]
              | symProj σ R =>
                have hle_q : xs.countP
                    (fun q => match q.projBorrowsSlotData? with | some x => x.1 == .symProj σ R | none => false) ≤
                    A.projs.countP (fun q => q.isProjBorrows && (q.symId == σ)) := by
                  dsimp [xs]; induction A.projs with
                  | nil => exact Nat.le_refl _
                  | cons q qs ih =>
                    simp only [List.filter_cons]; cases hq : q.projBorrowsSlotData? with
                    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.countP_cons]; omega
                    | some x =>
                      simp only [Option.isSome_some, ↓reduceIte, List.countP_cons, hq]
                      have himp : (x.1 == .symProj σ R) = Bool.true →
                          (q.isProjBorrows && (q.symId == σ)) = Bool.true := fun hx => by
                        cases q with
                        | projBorrows σ' τ' R' =>
                          simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hq
                          obtain ⟨dty, _, rfl⟩ := hq; simp only [beq_iff_eq] at hx; cases hx
                          simp [AbsProj.isProjBorrows, AbsProj.symId]
                        | _ => simp [AbsProj.projBorrowsSlotData?] at hq
                      split <;> split <;> try omega
                      next h1 h2 => exfalso; exact h2 (himp h1)
                exact Nat.le_trans hle_q (hle1 σ)
            rw [heq_map]
            exact list_nodup_of_key_countP_le_one_dg _ fun k => by
              have hle := hcnt k
              have hcongr :
                  (xs.countP fun x => (match x.projBorrowsSlotData? with | some x => x | none => (.loan 0, .bool)).1 == k) =
                  (xs.countP fun q => match q.projBorrowsSlotData? with | some x => x.1 == k | none => false) :=
                List.countP_congr fun q hq => by
                  have hsome : q.projBorrowsSlotData?.isSome = true := (List.mem_filter.mp hq).2
                  cases hqo : q.projBorrowsSlotData? with | none => simp [hqo] at hsome | some x => simp
              rw [hcongr]; exact hle
        exact List.nodup_append.mpr ⟨hnd_bm, hnd_pb, fun x hx₁ x' hx₂ heq => by
          subst heq
          obtain ⟨⟨ℓ, τ⟩, _, h1⟩ := List.mem_map.mp hx₁
          obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hx₂
          cases q <;> simp [AbsProj.projBorrowsSlotData?] at hq
          obtain ⟨_, _, h2⟩ := hq; rw [← h1] at h2; cases h2⟩
    · -- 3. noProjBorrowsInValSymBs
      intro A hA σ τ R hpb hm_sb
      rw [hfin_abs] at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · have hnfr : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_dg hΩ hpb (by simp [AbsProj.containsSym])
        rcases hfin_sb σ hm_sb with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
        · exact hproj_n.noProjBorrowsInValSymBs A hΩ σ τ R hpb h_n
        · exact hnfr (hout_sym.1 σ (valContainsSymB_imp_containsSym_dg (mem_valAllSymBs_iff.mp h_vo)))
        · exact hnfr ((has_val_noSym B hB w hw σ .bool).2.2.1 hcw)
      · obtain ⟨r, hr, hpb_in, hinP⟩ := hmem_inProjs hAs hpb rfl
        have hnfr : ¬ Ω_n.FreshSym σ := projPartitionOk_not_fresh_dg hpart hinP
        have hnsb_n : σ ∉ stateValSymBs Ω_n := by
          obtain ⟨σ', τ', heq, hpos⟩ := hin_projs_cases r hr (.projBorrows σ τ R) hpb_in
          cases heq
          obtain ⟨v, hv, hpos_v⟩ := exists_mem_of_sum_map_pos_dg hpos
          exact (hargs_sb σ).2 v hv (valCountSymB_pos_iff_mem_valAllSymBs_dg.mp hpos_v)
        rcases hfin_sb σ hm_sb with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
        · exact hnsb_n h_n
        · exact hnfr (hout_sym.1 σ (valContainsSymB_imp_containsSym_dg (mem_valAllSymBs_iff.mp h_vo)))
        · exact hnfr ((has_val_noSym B hB w hw σ .bool).2.2.1 hcw)
    · -- 4. projLoansEqUpToRegions
      intro A hA σ τ hst τ' R hpl
      rw [hfin_abs] at hA
      have hst_cases := hfin_symB σ τ hst
      have hpl_cases : (A ∈ Ω_n.abs) ∨ (∃ r ∈ regions', .projLoans σ τ' R ∈ (A_out r).2) := by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact .inl hΩ
        · rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
          · exact False.elim (by have := (hp_no _ hpl).1; simp [AbsProj.isProjLoans] at this)
          · rw [hprojs] at hpl
            rcases List.mem_append.mp hpl with h_in | h_out
            · exfalso; obtain ⟨_, _, hc, _⟩ := hin_projs_cases r hr _ h_in; cases hc
            · exact .inr ⟨r, hr, h_out⟩
      rcases hpl_cases with hA_n | ⟨r, _, hpl_out⟩
      · have hnfr : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_dg hA_n hpl (by simp [AbsProj.containsSym])
        rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
        · exact hproj_n.projLoansEqUpToRegions A hA_n σ τ hsb_n τ' R hpl
        · exact False.elim (hnfr (hout_sym.1 σ (valContainsSymBWithTy_imp_containsSym_dg hvo)))
        · exact False.elim (hnfr ((has_val_noSym B hB w hw σ τ).1 hcw))
      · obtain ⟨σ', τ'', heq_pl, hfr, _, hmatch⟩ := hout_projsSpec r (.projLoans σ τ' R) hpl_out
        cases heq_pl
        rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
        · exact False.elim (state_not_freshSym_of_symB_dg hsb_n hfr)
        · exact (hmatch τ hvo).1
        · rcases hAs_shape B hB with ⟨hvnil, _⟩ | ⟨r_b, hr_b, hvals_b, _⟩
          · rw [hvnil] at hw; cases hw
          · rw [hvals_b] at hw
            rcases List.mem_append.mp hw with hw_in | hw_out
            · have := (hin_vals_noSym' r_b hr_b w hw_in σ τ).1; rw [this] at hcw; cases hcw
            · exact False.elim ((hout_absValFresh r_b w σ τ hw_out hcw).2.2 τ |>.2 r _ hpl_out rfl)
    · -- 5. projLoansRefRegionMatch
      intro A hA σ τ hst τ' R hpl
      rw [hfin_abs] at hA
      have hst_cases := hfin_symB σ τ hst
      have hpl_cases : (A ∈ Ω_n.abs) ∨ (∃ r ∈ regions', .projLoans σ τ' R ∈ (A_out r).2) := by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact .inl hΩ
        · rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
          · exact False.elim (by have := (hp_no _ hpl).1; simp [AbsProj.isProjLoans] at this)
          · rw [hprojs] at hpl
            rcases List.mem_append.mp hpl with h_in | h_out
            · exfalso; obtain ⟨_, _, hc, _⟩ := hin_projs_cases r hr _ h_in; cases hc
            · exact .inr ⟨r, hr, h_out⟩
      rcases hpl_cases with hA_n | ⟨r, _, hpl_out⟩
      · have hnfr : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_dg hA_n hpl (by simp [AbsProj.containsSym])
        rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
        · exact hproj_n.projLoansRefRegionMatch A hA_n σ τ hsb_n τ' R hpl
        · exact False.elim (hnfr (hout_sym.1 σ (valContainsSymBWithTy_imp_containsSym_dg hvo)))
        · exact False.elim (hnfr ((has_val_noSym B hB w hw σ τ).1 hcw))
      · obtain ⟨σ', τ'', heq_pl, hfr, _, hmatch⟩ := hout_projsSpec r (.projLoans σ τ' R) hpl_out
        cases heq_pl
        rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
        · exact False.elim (state_not_freshSym_of_symB_dg hsb_n hfr)
        · exact (hmatch τ hvo).2
        · rcases hAs_shape B hB with ⟨hvnil, _⟩ | ⟨r_b, hr_b, hvals_b, _⟩
          · rw [hvnil] at hw; cases hw
          · rw [hvals_b] at hw
            rcases List.mem_append.mp hw with hw_in | hw_out
            · have := (hin_vals_noSym' r_b hr_b w hw_in σ τ).1; rw [this] at hcw; cases hcw
            · exact False.elim ((hout_absValFresh r_b w σ τ hw_out hcw).2.2 τ |>.2 r _ hpl_out rfl)
    · -- 6. noRefInRef
      intro σ τ hst
      rcases hfin_symB σ τ hst with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
      · exact hproj_n.noRefInRef σ τ h_n
      · exact hout_inValNoRefInRef σ τ h_vo
      · rcases hAs_shape B hB with ⟨hvnil, _⟩ | ⟨r, hr, hvals, _⟩
        · rw [hvnil] at hw; cases hw
        · rw [hvals] at hw
          rcases List.mem_append.mp hw with hw_in | hw_out
          · have := (hin_vals_noSym' r hr w hw_in σ τ).1; rw [this] at hcw; cases hcw
          · exact (hout_absValFresh r w σ τ hw_out hcw).2.1
    · -- 7. projLoanRegionsNodup
      intro σ
      rw [hfin_abs, List.flatMap_append]
      refine List.nodup_append.mpr ⟨hproj_n.projLoanRegionsNodup σ, ?_, ?_⟩
      · refine (hAs_projLoans_regions σ).nodup ?_
        have h_ind : ∀ (rs : List RegionVar), rs.Nodup →
            (rs.flatMap fun r => (((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup := by
          intro rs hrs_nd
          induction rs with
          | nil => exact .nil
          | cons r rs ih =>
            simp only [List.flatMap_cons]
            obtain ⟨hr_nin, hrs_nd'⟩ := List.nodup_cons.mp hrs_nd
            have hnd_r : ((((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup := by
              have hle1 := hout_projsAtMostOne r σ
              cases hfil : (((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)) with
              | nil => exact .nil
              | cons q qs =>
                have hcnt : ((A_out r).2.filter fun p => p.isProjLoans && (p.symId == σ)).length ≤ 1 := by
                  rw [← List.countP_eq_length_filter]; exact hle1
                rw [hfil, List.length_cons] at hcnt
                have hqs : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hqs
                have hq_mem : q ∈ (A_out r).2 := (List.mem_filter.mp (hfil ▸ List.mem_cons_self)).1
                obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q hq_mem
                simp [AbsProj.regions]
            refine List.nodup_append.mpr ⟨hnd_r, ih hrs_nd', fun x hx₁ y hx₂ heq => ?_⟩
            subst heq
            obtain ⟨q₁, hq₁, hxq₁⟩ := List.mem_flatMap.mp hx₁
            have hq₁_m := List.mem_filter.mp hq₁
            obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q₁ hq₁_m.1
            simp only [AbsProj.regions, List.mem_singleton] at hxq₁; subst hxq₁
            obtain ⟨r', hr', hxr'⟩ := List.mem_flatMap.mp hx₂
            obtain ⟨q₂, hq₂, hxq₂⟩ := List.mem_flatMap.mp hxr'
            have hq₂_m := List.mem_filter.mp hq₂
            obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r' q₂ hq₂_m.1
            simp only [AbsProj.regions, List.mem_singleton] at hxq₂; subst hxq₂
            exact hr_nin hr'
        exact h_ind regions hnd
      · intro r hr₁ y hr₂ heq
        subst heq
        have hr₂' := (hAs_projLoans_regions σ).subset hr₂
        obtain ⟨r_out, _, hr_in⟩ := List.mem_flatMap.mp hr₂'
        obtain ⟨q₂, hq₂, _⟩ := List.mem_flatMap.mp hr_in
        have hq₂_m := List.mem_filter.mp hq₂
        obtain ⟨σ₂, τ₂, rfl, hfr, _⟩ := hout_projsSpec r_out q₂ hq₂_m.1
        have hpred := hq₂_m.2
        simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hpred
        rw [hpred] at hfr
        obtain ⟨A₁, hA₁, hA₁_r⟩ := List.mem_flatMap.mp hr₁
        obtain ⟨q₁, hq₁, _⟩ := List.mem_flatMap.mp hA₁_r
        have hq₁_m := List.mem_filter.mp hq₁
        cases q₁ <;> simp [AbsProj.isProjLoans, AbsProj.symId] at hq₁_m
        rename_i σ₁ τ₁ R₁
        rcases hq₁_m with ⟨hq₁_mem, hσ₁⟩
        rw [hσ₁] at hq₁_mem
        exact state_not_freshSym_of_proj_dg hA₁ hq₁_mem (by simp [AbsProj.containsSym]) hfr

theorem InstSigDag.preserves_stateProjWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hproj : StateProjWF Ω)
    (hall_push : (Ω.pushAbsList As).AllUniqueAbs)
    (hlm_push : (Ω.pushAbsList As).UniqueLoanMut)
    (hbm_push : (Ω.pushAbsList As).UniqueBorrowMut)
    (hargs_sb : ∀ σ, (argVals.map (valCountSymB_dg σ)).sum ≤ 1 ∧
      (∀ v ∈ argVals, σ ∈ valAllSymBs v → σ ∉ stateValSymBs Ω)) :
    StateProjWF (Ω.pushAbsList As) := by
  refine stateProjWF_core_dg hproj hinst hall_push hlm_push hbm_push hargs_sb rfl ?_ ?_
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · left; rw [mem_stateValSymBs_iff]; exact .inl ⟨id, v, hg, hc⟩
    · rcases List.mem_append.mp hA with hΩ | hAs
      · left; rw [mem_stateValSymBs_iff]; exact .inr ⟨A, hΩ, w, hw, hc⟩
      · exact .inr (.inr ⟨A, hAs, w, hw, hc⟩)
  · intro σ τ hm
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · exact .inl (.inl ⟨id, v, hg, hc⟩)
    · rcases List.mem_append.mp hA with hΩ | hAs
      · exact .inl (.inr ⟨A, hΩ, w, hw, hc⟩)
      · exact .inr (.inr ⟨A, hAs, w, hw, hc⟩)

private theorem State.WaitsOnWF.of_abs_eq_dg {Ω₁ Ω₂ : State}
    (heq : Ω₂.abs = Ω₁.abs) (h : Ω₁.WaitsOnWF) : Ω₂.WaitsOnWF :=
  ⟨fun C hC w hw => by obtain ⟨B, hB, hBid⟩ := h.targets_exist C (heq ▸ hC) w hw; exact ⟨B, heq ▸ hB, hBid⟩,
   fun C hC => h.irrefl C (heq ▸ hC),
   fun C hC => h.nodup C (heq ▸ hC),
   let ⟨rank, hr⟩ := h.acyclic; ⟨rank, fun C hC w hw => hr C (heq ▸ hC) w hw⟩⟩

private theorem evalArgs_preserves_badShr_zero_dg {m : SymMode} {ℓ : Loan} {τ_ref : Ty} :
    ∀ {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val},
      Ω₀.AllUniqueAbs → EvalArgs m Ω₀ ops vs Ω₁ →
      IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω₀ → IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω₀ →
      IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω₁ ∧ IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω₁ ∧
      (∀ v ∈ vs, v.badLoanShrTy ℓ τ_ref = 0 ∧ v.badBorrowShrResTy ℓ τ_ref = 0)
  | _, _, _, _, _, .nil _, hzl, hzb => ⟨hzl, hzb, fun _ hv => by cases hv⟩
  | _, _, _, _, hall, .cons h₀ hrest, hzl, hzb => by
    obtain ⟨hzl₁, hzb₁, hvl, hvb⟩ := h₀.preserves_badShr_zero hall hzl hzb
    obtain ⟨hzl₂, hzb₂, hvs⟩ := evalArgs_preserves_badShr_zero_dg (h₀.preserves_allUniqueAbs hall) hrest hzl₁ hzb₁
    refine ⟨hzl₂, hzb₂, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | htl
    · exact ⟨hvl, hvb⟩
    · exact hvs v htl

private theorem evalOp_abs_eq_dg {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) : Ω₁.abs = Ω₀.abs := by
  induction heval with
  | copy _ _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
  | move hr _ _ hu => exact State.update_abs_eq_of_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu

private theorem evalArgs_abs_eq_dg {m : SymMode} :
    ∀ {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}, EvalArgs m Ω₀ ops vs Ω₁ → Ω₁.abs = Ω₀.abs
  | _, _, _, _, .nil _ => rfl
  | _, _, _, _, .cons h₀ hrest => (evalArgs_abs_eq_dg hrest).trans (evalOp_abs_eq_dg h₀)

private theorem argVals_sum_countBorrowMut_eq_zero_of_no_mem_dg (ℓ : Loan) :
    ∀ {vs : List Val}, (¬ ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true) →
      (vs.map (Val.countBorrowMut ℓ)).sum = 0
  | [], _ => rfl
  | v :: vs, harg => by
    have hv : v.countBorrowMut ℓ = 0 := by
      cases hc : v.countBorrowMut ℓ with
      | zero => rfl
      | succ k => exact False.elim (harg ⟨v, .head _, Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega)⟩)
    simp [hv, argVals_sum_countBorrowMut_eq_zero_of_no_mem_dg ℓ fun ⟨w, hw, hwb⟩ => harg ⟨w, .tail _ hw, hwb⟩]

private theorem val_noStackedLoanShr_of_lookup_dg :
    ∀ {vh : ValHole} {v u : Val}, v.noStackedLoanShr = Bool.true → v.lookup vh = some u →
      u.noStackedLoanShr = Bool.true
  | .here, _, _, hn, hl => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hn
  | .step vh δ, v, u, hn, hl => by
    cases hvl : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hvl] at hl
    | some p =>
      have hp := val_noStackedLoanShr_of_lookup_dg hn hvl
      cases δ <;> simp only [Val.lookup, hvl] at hl <;> cases p <;> simp only at hl <;> try contradiction
      · injection hl with hl; subst hl; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp; exact hp.1
      · injection hl with hl; subst hl; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp; exact hp.2
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp; exact hp.2

private theorem val_isEnvVal_of_lookup_dg :
    ∀ {vh : ValHole} {v u : Val}, v.isEnvVal = Bool.true → v.lookup vh = some u →
      u.isEnvVal = Bool.true
  | .here, _, _, hn, hl => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hn
  | .step vh δ, v, u, hn, hl => by
    cases hvl : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hvl] at hl
    | some p =>
      have hp := val_isEnvVal_of_lookup_dg hn hvl
      cases δ <;> simp only [Val.lookup, hvl] at hl <;> cases p <;> simp only at hl <;> try contradiction
      · injection hl with hl; subst hl; simp only [Val.isEnvVal, Bool.and_eq_true] at hp; exact hp.1
      · injection hl with hl; subst hl; simp only [Val.isEnvVal, Bool.and_eq_true] at hp; exact hp.2
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp

theorem callSymbolicDag_wf {m : SymMode} {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {paramTys : List Ty} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hebor₀ : Ω₀.EnvBorrowsHaveLoan) (hsbor₀ : Ω₀.SharedLoansBorrowsHaveLoan)
    (hproj₀ : StateProjWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hslot₀ : Ω₀.PendingProjSlotWF)
    (habs_nr₀ : ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSigDag Ω_n regions paramTys argVals retTy outlives As v_out)
    (hparams_regs : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hparams_noRef : nestedInnerRegionsDagOf regions paramTys retTy ≠ [] →
      ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    let Ω_fin := Ω'.set (.unnamed u) v_p
    PartialStateWF Ω_fin ∧ Ω_fin.UniqueLoanShr ∧ Ω_fin.LoanShrClean ∧
    Ω_fin.EnvBorrowsHaveLoan ∧ Ω_fin.SharedLoansBorrowsHaveLoan ∧
    StateProjWF Ω_fin ∧ Ω_fin.WaitsOnWF ∧ Ω_fin.PendingProjWF ∧
    Ω_fin.PendingProjSlotWF ∧
    (∀ A ∈ Ω_fin.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) := by
  intro Ω_fin
  have hΩ_n := EvalArgs.preserves_partialWF_nl hΩ₀ hargs
  obtain ⟨hall_n, hu_n, hclean_n, _⟩ := hargs.preserves_loanShr hΩ₀.allUniqueAbs hu₀ hclean₀
  obtain ⟨hebor_n, hsbor_n, _, _⟩ := hargs.preserves_borrowsHaveLoan hu₀ hebor₀ hsbor₀
  have hproj_props := evalArgs_proj_props_dg hΩ₀.allUniqueAbs hΩ₀.uniqueSym hargs
  have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwaits₀
  have hpend_n := EvalArgs.preserves_pendingProjWF_nl hargs hpend₀
  obtain ⟨hv_out_lshr, hv_out_lmut, hv_out_env, hv_out_sym, hv_out_bm, hv_out_fbor,
    _, _, _, _, _, has_lshr, hcanon, ha_in_bad_bsr, harg_bsr_not_fresh, _⟩ := InstSigDag.wfInfo hinst hret_regs
  have hargs_bm : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ¬ Ω_n.containsLoanShr ℓ ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧
      (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := by
    intro ℓ ⟨v, hv, hvb⟩
    have hpos : 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum :=
      list_sum_map_pos_of_mem_pos_dg hv (Val.containsBorrowMut_iff_countBorrowMut_pos.mp hvb)
    have hinv := EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ
    rcases hinv.1 with ⟨hz, hle⟩ | ⟨_, hz0⟩
    · exact ⟨fun hs => hinv.2 hpos hs, hz, hle⟩
    · omega
  have hargs_bsr : ∀ ℓ, ∃ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_n ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n ∧
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) := fun ℓ => by
    obtain ⟨τ_ref, hzl₀, hzb₀⟩ := hΩ₀.sharedLoansTyped ℓ
    obtain ⟨hzl_n, hzb_n, hvs⟩ := evalArgs_preserves_badShr_zero_dg hΩ₀.allUniqueAbs hargs hzl₀ hzb₀
    exact ⟨τ_ref, hzl_n, hzb_n, fun v hv => (hvs v hv).2⟩
  have hΩ_abs : PartialStateWF Ω_abs := habs ▸ InstSigDag.preserves_partialStateWF hinst hret_regs hΩ_n hargs_bm hargs_bsr
  have hu_abs : Ω_abs.UniqueLoanShr := habs ▸ InstSigDag.preserves_uniqueLoanShr hinst hret_regs hu_n
  have hclean_abs : Ω_abs.LoanShrClean := habs ▸ InstSigDag.preserves_loanShrClean hinst hret_regs hclean_n
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hnotShr : h.insideSharedValue = Bool.false := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
  have hall_abs := hΩ_abs.allUniqueAbs
  have huniq_abs := hall_abs.uniqueAbsIn h
  have hv_lshr_cnt : ∀ ℓ, v_out.countLoanShr ℓ = 0 := fun ℓ => by
    rw [← treeSum_fLoanShr_eq_countLoanShr_dg]; exact hv_out_lshr ℓ
  have hv_clean := val_badLoanShrClean_eq_zero_of_lshr_zero_dg hv_out_lshr
  obtain ⟨hu_fin, hclean_fin, _⟩ :=
    assign_write_loanShr hall_abs hu_abs hclean_abs hlook hupd hfresh hnotShr hv_lshr_cnt hv_clean
  obtain ⟨hebor_abs, hsbor_abs, _, hv_bor_out⟩ := InstSigDag.preserves_borrowsHaveLoan hinst hret_regs hebor_n hsbor_n
  obtain ⟨hebor_fin, hsbor_fin⟩ :=
    assign_write_borrowsHaveLoan hu_abs (habs ▸ hebor_abs) (habs ▸ hsbor_abs) hlook hupd hfresh hnotAbs (habs ▸ hv_bor_out)
  have hwaits_abs : Ω_abs.WaitsOnWF := habs ▸ InstSigDag.preserves_waitsOnWF hinst hwaits_n
  have hwaits_fin : Ω_fin.WaitsOnWF :=
    State.WaitsOnWF.of_abs_eq_dg (by rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]) hwaits_abs
  have hpend_fin : Ω_fin.PendingProjWF :=
    pendingProjWF_of_callDag_assign hinst hpend_n hparams_regs hret_regs habs hnotAbs hlook hupd hfresh
  have habs_n_eq : Ω_n.abs = Ω₀.abs := evalArgs_abs_eq_dg hargs
  have hslot_n : Ω_n.PendingProjSlotWF := hslot₀.of_abs_projs_eq (by rw [habs_n_eq])
  have hslot_fin : Ω_fin.PendingProjSlotWF :=
    pendingProjSlotWF_of_callDag_assign hinst hpend_n hslot_n hparams_noRef
      (fun ℓ => by
        by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
        · exact (hargs_bm ℓ harg).2.2
        · have hz := argVals_sum_countBorrowMut_eq_zero_of_no_mem_dg ℓ harg
          simpa [listSumCnt] using (by omega : (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1))
      (fun ℓ ⟨v, hv, hbm⟩ B hB => by
        have hz := (hargs_bm ℓ ⟨v, hv, hbm⟩).2.1
        exact Bool.eq_false_iff.mpr fun htrue => by
          obtain ⟨w, hw, hwb⟩ := List.any_eq_true.mp htrue
          have h1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwb
          have := absSumCnt_mem_eq_zero_dg hz.2 B hB w hw; omega)
      habs hupd
  obtain ⟨id₀, v_r, v_r', _, hid₀, hvl, hvu, _⟩ := id_lookup_update_of_insideAbs_false hnotAbs hlook hupd
  have hvp_nstk : v_p.noStackedLoanShr = Bool.true :=
    val_noStackedLoanShr_of_lookup_dg (hΩ_abs.noStackedLoanShr.1 id₀ v_r hid₀) hvl
  have hvp_env : v_p.isEnvVal = Bool.true :=
    val_isEnvVal_of_lookup_dg (by rw [habs] at hid₀; exact hΩ_n.envIsEnvVal id₀ v_r hid₀) hvl
  have hall_fin : Ω_fin.AllUniqueAbs := by
    simpa [Ω_fin, State.AllUniqueAbs, State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd] using hall_abs
  have hnoMix_fin : Ω_fin.NoMixedLoans := fun ℓ hshr => by
    have hshr_abs : Ω_abs.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hp⟩ | ⟨A, hA, w, hw, hp⟩
      · by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hid'; cases hid'; exact State.AnyValTree.of_lookup hlook hp
        · rw [State.set_ne _ _ he] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hp⟩) with h₀ | hvo
          · exact h₀
          · rw [hv_out_lshr ℓ] at hvo; cases hvo
      · rw [State.set_abs] at hA
        rcases State.AnyValTree.of_update hupd (.inr ⟨A, hA, w, hw, hp⟩) with h₀ | hvo
        · exact h₀
        · rw [hv_out_lshr ℓ] at hvo; cases hvo
    obtain ⟨hlm_abs, hbm_abs⟩ := hΩ_abs.noMixedLoans ℓ hshr_abs
    refine ⟨fun h => hlm_abs ?_, fun h => ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hp⟩ | ⟨A, hA, w, hw, hp⟩
      · by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hid'; cases hid'; exact State.AnyValTree.of_lookup hlook hp
        · rw [State.set_ne _ _ he] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hp⟩) with h₀ | hvo
          · exact h₀
          · rw [(hv_out_lmut ℓ).1] at hvo; cases hvo
      · rw [State.set_abs] at hA
        rcases State.AnyValTree.of_update hupd (.inr ⟨A, hA, w, hw, hp⟩) with h₀ | hvo
        · exact h₀
        · rw [(hv_out_lmut ℓ).1] at hvo; cases hvo
    · rw [State.containsBorrowMut_iff_anyValTree] at h
      rcases h with ⟨id', w, hid', hp⟩ | ⟨A, hA, w, hw, hp⟩
      · by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hid'; cases hid'
          exact hbm_abs ((State.containsBorrowMut_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup hlook hp))
        · rw [State.set_ne _ _ he] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hp⟩) with h₀ | hvo
          · exact hbm_abs ((State.containsBorrowMut_iff_anyValTree _ _).mpr h₀)
          · obtain ⟨hfr, ha_nl⟩ := hv_out_fbor ℓ hvo
            rw [habs, State.containsLoanShr_iff_anyValTree] at hshr_abs
            rcases hshr_abs with ⟨i, z, hg, hpz⟩ | ⟨B, hB, z, hz, hpz⟩
            · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hpz⟩)))
            · rcases List.mem_append.mp hB with hΩ | hAs
              · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inr ⟨B, hΩ, z, hz, hpz⟩)))
              · have hc := (Val.containsLoanShr_iff_treeSum_pos ℓ z).mpr hpz
                rw [ha_nl B hAs z hz] at hc; cases hc
      · rw [State.set_abs] at hA
        rcases State.AnyValTree.of_update hupd (.inr ⟨A, hA, w, hw, hp⟩) with h₀ | hvo
        · exact hbm_abs ((State.containsBorrowMut_iff_anyValTree _ _).mpr h₀)
        · obtain ⟨hfr, ha_nl⟩ := hv_out_fbor ℓ hvo
          rw [habs, State.containsLoanShr_iff_anyValTree] at hshr_abs
          rcases hshr_abs with ⟨i, z, hg, hpz⟩ | ⟨B, hB, z, hz, hpz⟩
          · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hpz⟩)))
          · rcases List.mem_append.mp hB with hΩ | hAs
            · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inr ⟨B, hΩ, z, hz, hpz⟩)))
            · have hc := (Val.containsLoanShr_iff_treeSum_pos ℓ z).mpr hpz
              rw [ha_nl B hAs z hz] at hc; cases hc
  have atMostOne_move_zero : ∀ {cnt : Val → Nat}, ValStepAdditive cnt →
      IsZeroOf cnt Ω_abs → cnt v_out ≤ 1 → AtMostOneOf cnt Ω_fin := by
    intro cnt hadd hz hv_le
    have hvp0 : cnt v_p = 0 := by
      obtain ⟨id_b, v_b, _, hid_b, _, hle_b, _⟩ :=
        (state_update_hole_balance hadd.toHoleAdditive hlook hupd huniq_abs).1 hnotAbs
      have := hz.1 id_b v_b hid_b; omega
    exact (AtMostOneOf.of_zero_update hadd hz hlook hupd huniq_abs hv_le).of_set_zero hfresh hvp0
  have hsym_fin : Ω_fin.UniqueSym := fun σ => by
    rw [atMostOneSym_iff]
    by_cases hp : 1 ≤ v_out.countSym σ
    · obtain ⟨hfr, hz_as⟩ := (hv_out_sym σ).2 hp
      have hz_n := isZeroOf_countSym_of_freshSym hfr
      have hz_abs : IsZeroOf (Val.countSym σ) Ω_abs := by
        rw [habs]; refine ⟨hz_n.1, ?_⟩
        change absSumCnt (Val.countSym σ) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt (Val.countSym σ) Ω_n.abs + absSumCnt (Val.countSym σ) As = 0
        rw [hz_n.2, hz_as]
      exact atMostOne_move_zero (valStepAdditive_countSym σ) hz_abs (hv_out_sym σ).1
    · have hz_vo : v_out.countSym σ = 0 := by omega
      exact ((atMostOneSym_iff).mp (hΩ_abs.uniqueSym σ)).of_move_to_set (valStepAdditive_countSym σ)
        hlook hupd huniq_abs hz_vo hfresh (Nat.le_refl _)
  have hlm_fin : Ω_fin.UniqueLoanMut := fun ℓ => by
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ_abs.uniqueLoanMut ℓ)).of_move_to_set (valStepAdditive_countLoanMut ℓ)
      hlook hupd huniq_abs (hv_out_lmut ℓ).2 hfresh (Nat.le_refl _)
  have hbm_fin : Ω_fin.UniqueBorrowMut := fun ℓ => by
    rw [atMostOneBorrowMut_iff]
    by_cases hp : 1 ≤ v_out.countBorrowMut ℓ
    · obtain ⟨hfr, hz_as⟩ := (hv_out_bm ℓ).2 hp
      have hz_n := isZeroOf_countBorrowMut_of_freshLoan hfr
      have hz_abs : IsZeroOf (Val.countBorrowMut ℓ) Ω_abs := by
        rw [habs]; refine ⟨hz_n.1, ?_⟩
        change absSumCnt (Val.countBorrowMut ℓ) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt (Val.countBorrowMut ℓ) Ω_n.abs + absSumCnt (Val.countBorrowMut ℓ) As = 0
        rw [hz_n.2, hz_as]
      exact atMostOne_move_zero (valStepAdditive_countBorrowMut ℓ) hz_abs (hv_out_bm ℓ).1
    · have hz_vo : v_out.countBorrowMut ℓ = 0 := by omega
      exact ((atMostOneBorrowMut_iff).mp (hΩ_abs.uniqueBorrowMut ℓ)).of_move_to_set (valStepAdditive_countBorrowMut ℓ)
        hlook hupd huniq_abs hz_vo hfresh (Nat.le_refl _)
  have hnstk_fin : Ω_fin.NoStackedLoanShr := by
    have h1 := State.NoStackedLoanShr.of_update hΩ_abs.noStackedLoanShr hupd hv_out_env.1
      (.inr fun h' he => by subst he; simp [Hole.insideSharedValue, ValStep.isShared] at hnotShr)
    exact h1.set (.unnamed u) hvp_nstk
  have henv_fin : Ω_fin.EnvIsEnvVal := by
    have h1 := State.EnvIsEnvVal.of_update (by rw [habs]; exact hΩ_n.envIsEnvVal) hupd
      fun _ => hv_out_env.2.1
    exact h1.set (.unnamed u) hvp_env
  have hshrt_fin : Ω_fin.SharedLoansTyped := fun ℓ => by
    have hshrt_abs : ∃ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_abs ∧
        IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_abs ∧ v_out.badBorrowShrResTy ℓ τ_ref = 0 := by
      by_cases hz : absSumCnt (Val.countLoanShr ℓ) As = 0
      · obtain ⟨τ_ref, hzl_n, hzb_n, hvs⟩ := hargs_bsr ℓ
        obtain ⟨has_bsr, hv_bsr⟩ := ha_in_bad_bsr ℓ τ_ref hzb_n hvs
        refine ⟨τ_ref, ?_, ?_, hv_bsr hz⟩
        · rw [habs]; refine ⟨hzl_n.1, ?_⟩
          change absSumCnt (Val.badLoanShrTy ℓ τ_ref) (Ω_n.abs ++ As) = 0
          simp only [absSumCnt, List.map_append, List.sum_append]
          have ha : (As.map fun A => listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals).sum = 0 :=
            absSumCnt_eq_zero_of_all_zero_dg fun B hB w hw => by
              have h1 := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref w
              have h2 := absSumCnt_mem_eq_zero_dg hz B hB w hw
              omega
          change absSumCnt (Val.badLoanShrTy ℓ τ_ref) Ω_n.abs + (As.map fun A => listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals).sum = 0
          rw [hzl_n.2, ha]
        · rw [habs]; refine ⟨hzb_n.1, ?_⟩
          change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) (Ω_n.abs ++ As) = 0
          simp only [absSumCnt, List.map_append, List.sum_append]
          have ha := absSumCnt_eq_zero_of_all_zero_dg (has_bsr hz)
          dsimp only [absSumCnt] at ha
          change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) Ω_n.abs + (As.map fun A => listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) A.vals).sum = 0
          rw [hzb_n.2, ha]
      · have hp : 1 ≤ absSumCnt (Val.countLoanShr ℓ) As := Nat.pos_of_ne_zero hz
        have hfr := ((has_lshr ℓ).2 hp).1
        obtain ⟨τ_c, ha_c, hv_c, has_bsr⟩ := hcanon ℓ
        obtain ⟨hzl_n, hzb_n⟩ := isZeroOf_badShr_of_freshLoan hfr τ_c
        have hvs : ∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0 := fun v hv => by
          cases hcb : v.containsBorrowShrRes ℓ
          · have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c v
            have hz_c := val_countBorrowShrRes_eq_zero_of_false_dg hcb
            omega
          · exfalso; exact hfr (State.containsLoan_of_containsLoanShr (harg_bsr_not_fresh v hv ℓ hcb))
        refine ⟨τ_c, ?_, ?_, hv_c⟩
        · rw [habs]; refine ⟨hzl_n.1, ?_⟩
          change absSumCnt (Val.badLoanShrTy ℓ τ_c) (Ω_n.abs ++ As) = 0
          simp only [absSumCnt, List.map_append, List.sum_append]
          change absSumCnt (Val.badLoanShrTy ℓ τ_c) Ω_n.abs + absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0
          rw [hzl_n.2, ha_c]
        · rw [habs]; refine ⟨hzb_n.1, ?_⟩
          change absSumCnt (Val.badBorrowShrResTy ℓ τ_c) (Ω_n.abs ++ As) = 0
          simp only [absSumCnt, List.map_append, List.sum_append]
          have ha := absSumCnt_eq_zero_of_all_zero_dg (has_bsr hzb_n hvs)
          dsimp only [absSumCnt] at ha
          change absSumCnt (Val.badBorrowShrResTy ℓ τ_c) Ω_n.abs + (As.map fun A => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) A.vals).sum = 0
          rw [hzb_n.2, ha]
    obtain ⟨τ_ref, hzl, hzb, hv_b⟩ := hshrt_abs
    obtain ⟨hf_l, _⟩ := state_update_badLoanShrTy_balance ℓ τ_ref hlook hupd huniq_abs (.inl hnotShr)
    obtain ⟨id_b, v₀_b, _, hid_b, _, hle_l, _⟩ := hf_l hnotAbs
    have hvr_l : v₀_b.badLoanShrTy ℓ τ_ref = 0 := hzl.1 id_b v₀_b hid_b
    have hvp_l : v_p.badLoanShrTy ℓ τ_ref = 0 := by omega
    have hvp_b : v_p.badBorrowShrResTy ℓ τ_ref = 0 := by
      cases hc : v_p.badBorrowShrResTy ℓ τ_ref with
      | zero => rfl
      | succ k =>
        exfalso
        exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq_abs
          (by rw [hc]; omega) hzb
    exact ⟨τ_ref,
      (isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq_abs (.inl hnotShr)
        (by rw [hv_out_env.2.2]; exact Nat.zero_le _)).of_set_zero_general (.unnamed u) hvp_l,
      (hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq_abs
        (by rw [hv_b]; exact Nat.zero_le _)).of_set_zero_general (.unnamed u) hvp_b⟩
  have habs_nr_fin : ∀ A ∈ Ω_fin.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := by
    have habs_fin_eq : Ω_fin.abs = Ω_n.abs ++ As := by
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs]; rfl
    intro A hA w hw
    rw [habs_fin_eq] at hA
    exact InstSigDag.preserves_absNoNestedRef hinst hret_regs (fun B hB => habs_nr₀ B (habs_n_eq ▸ hB)) A hA w hw
  have hproj_n := show StateProjWF Ω_n by
    have hsym_st : ∀ σ τ, StateSymBType Ω_n σ τ → StateSymBType Ω₀ σ τ := fun σ τ hst =>
      (hproj_props.2.2.2.2.1 σ τ).mp (.inl hst)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA; rw [habs_n_eq] at hA; exact hproj₀.inSlotNodup A hA
    · intro A hA; rw [habs_n_eq] at hA; exact hproj₀.outSlotNodup A hA
    · intro A hA σ τ R hpb hmem; rw [habs_n_eq] at hA
      exact hproj₀.noProjBorrowsInValSymBs A hA σ τ R hpb ((hproj_props.2.2.2.1 σ).1 hmem)
    · intro A hA σ τ hst τ' R hpl; rw [habs_n_eq] at hA
      exact hproj₀.projLoansEqUpToRegions A hA σ τ (hsym_st σ τ hst) τ' R hpl
    · intro A hA σ τ hst τ' R hpl; rw [habs_n_eq] at hA
      exact hproj₀.projLoansRefRegionMatch A hA σ τ (hsym_st σ τ hst) τ' R hpl
    · intro σ τ hst; exact hproj₀.noRefInRef σ τ (hsym_st σ τ hst)
    · intro σ; rw [habs_n_eq]; exact hproj₀.projLoanRegionsNodup σ
  have ⟨hfin_abs, hfin_sb, hfin_symB, _⟩ :=
    state_set_update_sym_props_dg hall_fin habs hnotAbs hlook hupd
  have hproj_fin : StateProjWF Ω_fin :=
    stateProjWF_core_dg hproj_n hinst hall_fin hlm_fin hbm_fin
      (fun σ => ⟨(hproj_props.2.2.2.1 σ).2.2, fun v hv hm => ((hproj_props.2.2.2.1 σ).2.1 v hv hm).2⟩)
      hfin_abs hfin_sb hfin_symB
  exact ⟨⟨hall_fin, hnoMix_fin, hsym_fin, hlm_fin, hbm_fin, hnstk_fin, henv_fin, hshrt_fin⟩,
    hu_fin, hclean_fin, hebor_fin, hsbor_fin, hproj_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin⟩

theorem callSymbolicDag_nestedReorgBaseWF {Eff : LeanDev.ITree.Effect}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ₀ ρ_out : SemEnv Eff}
    {fd : FunDecl} {args : List Operand} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hwf₀ : NestedReorgBaseWF Ω₀ ρ₀)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out)
    (hparams_regs : ∀ τ ∈ fd.params.map Prod.snd, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ fd.regions)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hparams_noRef : fd.nestedInnerRegionsDag ≠ [] →
      ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (_hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none)
    (hsymWT : StateSymWT (Ω'.set (.unnamed u) v_p) ρ_out) :
    NestedReorgBaseWF (Ω'.set (.unnamed u) v_p) ρ_out := by
  have ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hproj_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin⟩ :=
    callSymbolicDag_wf hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.envBorrowsHaveLoan
      hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
      hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hargs hinst hparams_regs hret_regs
      hparams_noRef habs hres hlook hupd hfresh
  have hstatic_fin : (Ω'.set (.unnamed u) v_p).StaticRegionsWF := by
    have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hwf₀.staticRegionsWF)
    exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _
  exact ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hsymWT, hproj_fin, hwaits_fin,
    hpend_fin, hslot_fin, habs_nr_fin, hstatic_fin⟩

theorem extSymCtxPin_of_callSymbolicDag {m : SymMode} {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {paramTys : List Ty} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed} {S_sym_ext S_sym S_sym' : SymCtx}
    (hΩ₀ : PartialStateWF Ω₀)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSigDag Ω_n regions paramTys argVals retTy outlives As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hall_fin : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω₀)
    (hS_sym' : ∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) := by
  have hp := evalArgs_proj_props_dg hΩ₀.allUniqueAbs hΩ₀.uniqueSym hargs
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  obtain ⟨habs_fin, _, _, hfin_vals⟩ := state_set_update_sym_props_dg hall_fin habs hnotAbs hlook hupd
  intro σ sr hσ_ext
  obtain ⟨⟨A_pb, hA_pb, τ_pb, R_pb, hmem_pb⟩, hno_pl₀, hno_vals₀, hS_σ⟩ := hpin σ sr hσ_ext
  have hnfr₀ : ¬ Ω₀.FreshSym σ := state_not_freshSym_of_proj_dg hA_pb hmem_pb (by simp [AbsProj.containsSym])
  have hnfr_n : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_dg (hp.1 ▸ hA_pb) hmem_pb (by simp [AbsProj.containsSym])
  have hno_vals_n : ¬ Ω_n.containsValsSym σ := (hp.2.2.2.2.2 σ hnfr₀ hno_vals₀).1
  cases hinst with
  | @mk A_in A_out _ _ P_in P_out absIds pipeIds _ hdag _ _ _ _ _ _
      htyped hin hA_in hout _ _ _ _ hwsDag _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId _ _ _ _ _ =>
    have hnsum := (wellShapedDagSig_unfold_ne hdag hwsDag).2.2.1
    obtain ⟨hin_vals_noSym, hin_projs_cases, _⟩ := projInputsDag_symWFInfo hnsum htyped hin
    have hout_sym : (∀ σ, v_out.containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
        (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω_n.FreshSym σ) :=
      ⟨fun σ hc => hout.freshSym_of_containsSym_val σ hc,
       fun r w σ hw hcw => hout.freshSym_of_containsSym_abs σ (.inl ⟨r, .inl ⟨w, hw, hcw⟩⟩)⟩
    obtain ⟨_, _, _, _, _, hout_projsSpec, _⟩ := projOutputDag_symWFInfo hout
    have hpipe_in : ∀ r ∈ regions, ∀ p ∈ P_in r, p.isPendingProjLoans = Bool.true :=
      fun r hr => (hin r hr).pipe_pendingProjLoans_only
    have hpipe_out : ∀ r p, p ∈ P_out r → p.isPendingProjBorrows = Bool.true :=
      fun r => hout.pendingProjBorrows_only r
    refine ⟨⟨A_pb, ?_, τ_pb, R_pb, hmem_pb⟩, ?_, ?_, (hS_sym' σ hnfr_n).trans hS_σ⟩
    · rw [habs_fin]; exact List.mem_append.mpr (.inl (hp.1 ▸ hA_pb))
    · intro A hA q hq hpl heq
      rw [habs_fin] at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hno_pl₀ A (hp.1 ▸ hΩ) q hq hpl heq
      · rcases List.mem_append.mp hAs with hAs_fin | hAs_st
        · rcases buildDagAbsList_mem_cases hAs_fin with ⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩
          · rcases List.mem_append.mp hq with h1 | h2
            · have := hpipe_in r hr q h1
              cases q <;> simp [AbsProj.isPendingProjLoans] at this <;> simp [AbsProj.isProjLoans] at hpl
            · have := hpipe_out r q h2
              cases q <;> simp [AbsProj.isPendingProjBorrows] at this <;> simp [AbsProj.isProjLoans] at hpl
          · rcases List.mem_append.mp hq with hq_in | hq_out
            · obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hq_in
              simp [AbsProj.isProjLoans] at hpl
            · obtain ⟨σ', τ', rfl, hfr, _⟩ := hout_projsSpec r q hq_out
              simp only [AbsProj.symId] at heq; subst heq
              exact hnfr_n hfr
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs_st; cases hq
    · intro hcv
      rcases hfin_vals σ hcv with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
      · exact hno_vals_n h_n
      · exact hnfr_n (hout_sym.1 σ h_vo)
      · rcases List.mem_append.mp hB with hB_fin | hB_st
        · rcases buildDagAbsList_mem_cases hB_fin with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
          · cases hw
          · dsimp only at hw; rw [hA_in r hr] at hw
            rcases List.mem_append.mp hw with hw_in | hw_out
            · have := (hin_vals_noSym r hr w hw_in σ .bool).2.2.1; rw [this] at hcw; cases hcw
            · exact hnfr_n (hout_sym.2 r w σ hw_out hcw)
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hB_st
          exact hnfr_n (hout_sym.2 staticRegion w σ hw hcw)

end CallDagStateProjWF

/-! ## Section 4: `bindCallBacksDagAux` Totality for `buildDagAbsList` -/

section CallDagBindBacks

theorem bindCallBacksDagAux_exists_of_buildDagAbsList {Eff : LeanDev.ITree.Effect}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (As : List RegionAbs)
    (hAs_eq : As = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr)
    (backs : List (BackClosure Eff)) (ρ_in : SemEnv Eff)
    (hlen_b : backs.length = fd.regions.length +
      (fd.regions.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length) :
    ∃ ρ_out, bindCallBacksDagAux fd fd.regions As backs ρ_in = some ρ_out := by
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
        (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
      let outlEdgesOut :=
        (fd.regions.filter (fun r_long =>
          (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
      let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives ρ).filterMap
        (lookupDagAbsId? mainPairs)
      if fd.nestedInnerRegionsDag.contains ρ then
        let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
        let pipeWaits := ((outerOf ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
          (lookupDagAbsId? mainPairs)
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
            waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
      else
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ_cur : SemEnv Eff),
      bs.length = rs.length + (rs.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length →
      ∃ ρ_out, bindCallBacksDagAux fd rs (mkList rs) bs ρ_cur = some ρ_out := by
    intro rs
    induction rs with
    | nil =>
      intro bs ρ_cur hb
      cases bs with
      | nil => exact ⟨ρ_cur, rfl⟩
      | cons _ _ => simp at hb
    | cons r rs ih =>
      intro bs ρ_cur hb
      by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
      · have hge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hb; omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hge
        · simp at hge
        · simp only [bindCallBacksDagAux, mkList, List.flatMap_cons, hni, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine ih rest _ ?_
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hb
          omega
      · have hnf : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rcases bs with _ | ⟨bm, rest⟩
        · simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hb
          omega
        · simp only [bindCallBacksDagAux, mkList, List.flatMap_cons, hnf, Bool.false_eq_true,
            ↓reduceIte, List.singleton_append]
          refine ih rest _ ?_
          simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hb
          omega
  rw [hAs_eq]
  exact hgo fd.regions backs ρ_in hlen_b

end CallDagBindBacks

end LeanDev.LLBCSharp.IrisWP
