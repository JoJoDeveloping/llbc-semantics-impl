import LeanDev.LLBCSharp.IrisWP.StateRelSoundMergeParentChildBase

/-!
# Stage 1b `mergeParentChildWaits` State-Level Soundness (`StateRelSoundMergeParentChild`)

Standalone companion proving `stateRel_mergeParentChildWaits_sound`: state-level soundness
over `OwnStateNested` for `LLBCSharp.StateRelITree.mergeParentChildWaits`
(`synthesizeMergeParentChildITree`), returning `∃ ctx' ρ' fracsAbsReq' fracsAbsOut', ...`
and preserving `WaitsOnWF` and `PendingProjWF`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section MergeParentChildSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Pure & Permutation Helpers -/

private theorem not_mem_waitsOn_of_waitsReachable_false {Ω : State} {A₁ A₀ : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.absId = some A₁)
    (hnoReach : Ω.waitsReachable A₁.absId A₀.absId = Bool.false) :
    A₀.absId ∉ A₁.waitsOn := by
  intro hmem
  have hlen : 0 < Ω.abs.length := List.length_pos_of_mem (List.mem_of_find?_eq_some hA₁)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  have hreach := hnoReach
  dsimp only [LLBCSharp.State.waitsReachable] at hreach
  rw [hk] at hreach
  dsimp only [LLBCSharp.State.waitsReachableAux] at hreach
  dsimp only [LLBCSharp.State.findAbs?] at hA₁
  rw [hA₁] at hreach
  simp at hreach
  exact hreach.1 hmem

private theorem MergeAbs.containsBorrowShrRes_cancel_imp_loanShr {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h1 : A₁.containsBorrowShrRes ℓ = Bool.true)
    (hA : A.containsBorrowShrRes ℓ = Bool.false) :
    A₀.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    rw [Bool.eq_false_iff] at hA; exfalso; apply hA
    simpa only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true] using Or.inr h1
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
      simpa only [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowShrRes, Bool.or_false] using h1
    simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using ih h1' hA
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ hl₀ hvals₁ _ ih =>
    by_cases heq : ℓ = ℓ_c
    · subst heq; exact List.any_eq_true.mpr ⟨.loanShr ℓ v, hl₀, by simp [LLBCSharp.Val.containsLoanShr]⟩
    · have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
        simpa only [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals₁, List.any_append,
          List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowShrRes, beq_false_of_ne heq,
          Bool.false_or, Bool.or_false] using h1
      exact ih h1' hA
  | projCancel _ _ _ _ _ ih => exact ih h1 hA

private theorem MergeAbs.containsTopBorrowShrRes_cancel_imp_loanShr {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h1 : A₁.containsTopBorrowShrRes ℓ = Bool.true)
    (hA : A.containsTopBorrowShrRes ℓ = Bool.false) :
    A₀.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    rw [Bool.eq_false_iff] at hA; exfalso; apply hA
    simpa only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, List.any_append, Bool.or_eq_true] using Or.inr h1
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsTopBorrowShrRes ℓ = Bool.true := by
      simpa only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hvals₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsTopBorrowShrRes, Bool.or_false] using h1
    simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using ih h1' hA
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ hl₀ hvals₁ _ ih =>
    by_cases heq : ℓ = ℓ_c
    · subst heq; exact List.any_eq_true.mpr ⟨.loanShr ℓ v, hl₀, by simp [LLBCSharp.Val.containsLoanShr]⟩
    · have h1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsTopBorrowShrRes ℓ = Bool.true := by
        simpa only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hvals₁, List.any_append,
          List.any_cons, List.any_nil, LLBCSharp.Val.containsTopBorrowShrRes,
          beq_false_of_ne (Ne.symm heq), Bool.false_or, Bool.or_false] using h1
      exact ih h1' hA
  | projCancel _ _ _ _ _ ih => exact ih h1 hA

private theorem MergeAbs.containsBorrowShrRes_left_or_right_of_no_loanShr {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (hnls₀ : A₀.containsLoanShr ℓ = Bool.false)
    (h1 : A₁.containsBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true := by
  cases hA : A.containsBorrowShrRes ℓ
  · have := MergeAbs.containsBorrowShrRes_cancel_imp_loanShr hm h1 hA
    rw [hnls₀] at this; cases this
  · rfl

private theorem MergeAbs.containsBorrowMut_left_or_right {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (hnlm₀ : A₀.containsLoanMut ℓ = Bool.false) :
    (A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true) →
    A.containsBorrowMut ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    intro h; simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]; exact h
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro h
    have hne : ℓ ≠ ℓ_c := fun heq => by
      subst heq; rw [Bool.eq_false_iff] at hnlm₀; apply hnlm₀
      simp [LLBCSharp.RegionAbs.containsLoanMut, hvals₀, LLBCSharp.Val.containsLoanMut]
    have hnlm₀' : ({ A₀' with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.false := by
      rw [Bool.eq_false_iff]; intro h'; rw [Bool.eq_false_iff] at hnlm₀; apply hnlm₀
      simp only [LLBCSharp.RegionAbs.containsLoanMut, hvals₀, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsLoanMut, Bool.or_false, Bool.or_eq_true] at h' ⊢
      rcases h' with hp | hs
      · exact .inl (.inl hp)
      · exact .inr hs
    apply ih hnlm₀'
    rcases h with h0 | h1
    · left; simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₀, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowMut, Bool.or_false] using h0
    · right; simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowMut, beq_false_of_ne hne,
        Bool.or_false, Bool.false_or] using h1
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    intro h; apply ih hnlm₀
    rcases h with h0 | h1
    · exact .inl h0
    · right; simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.Val.containsBorrowMut, Bool.or_false] using h1
  | projCancel _ _ _ _ _ ih => exact ih hnlm₀

private theorem MergeAbs.containsProjsLoan_of {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan} :
    (A₀.containsProjsLoan ℓ = Bool.true ∨ A₁.containsProjsLoan ℓ = Bool.true) →
    A.containsProjsLoan ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    intro h; simp only [LLBCSharp.RegionAbs.containsProjsLoan, List.any_append, Bool.or_eq_true]; exact h
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | projCancel hp₀ hp₁ _ _ _ ih =>
    intro h; apply ih
    rcases h with h0 | h1
    · left; simpa only [LLBCSharp.RegionAbs.containsProjsLoan, hp₀, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.AbsProj.containsLoan, Bool.or_false] using h0
    · right; simpa only [LLBCSharp.RegionAbs.containsProjsLoan, hp₁, List.any_append,
        List.any_cons, List.any_nil, LLBCSharp.AbsProj.containsLoan, Bool.or_false] using h1

private theorem MergeAbs.vals_symBs_perm' {A₀ A₁ A : RegionAbs} (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    (A.vals.flatMap valAllSymBs).Perm (A₀.vals.flatMap valAllSymBs ++ A₁.vals.flatMap valAllSymBs) := by
  induction hm with
  | union => simp [List.flatMap_append]
  | mutCancel hvals₀ hvals₁ _ ih =>
    simpa only [hvals₀, hvals₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      valAllSymBs, List.append_nil] using ih
  | sharedCancel _ hvals₁ _ ih =>
    simpa only [hvals₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      valAllSymBs, List.append_nil] using ih
  | projCancel _ _ _ _ _ ih => exact ih

private theorem val_containsBorrowMut_pos {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (h : v.containsBorrowMut ℓ = Bool.true) : 0 < v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' _ ih =>
    simp only [LLBCSharp.Val.containsBorrowMut, LLBCSharp.Val.countBorrowMut, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with rfl | h
    · simp; omega
    · have := ih h; split <;> omega
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsBorrowMut, LLBCSharp.Val.countBorrowMut, Bool.or_eq_true] at h ⊢
    rcases h with h0 | h1
    · have := ih₀ h0; omega
    · have := ih₁ h1; omega
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [LLBCSharp.Val.containsBorrowMut] at h

private theorem val_containsLoanShr_pos {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (h : v.containsLoanShr ℓ = Bool.true) : 0 < v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' _ ih =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with rfl | h
    · simp; omega
    · have := ih h; split <;> omega
  | borrowMut _ _ ih | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true] at h ⊢
    rcases h with h0 | h1
    · have := ih₀ h0; omega
    · have := ih₁ h1; omega
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [LLBCSharp.Val.containsLoanShr] at h

private theorem mem_le_sum {α : Type _} {f : α → Nat} {xs : List α} {v : α}
    (hv : v ∈ xs) : f v ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hv
  | cons _ _ ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp
    · have := ih hv'; simp; omega

private theorem list_sum_add_of_nodup {α : Type _} (f : α → Nat) {xs : List α} {a b : α}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    f a + f b ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · have := mem_le_sum (f := f) hb'; simp; omega
    · have := mem_le_sum (f := f) ha'; simp; omega
    · have := ih hnd' ha' hb'; simp; omega

private theorem regionAbs_containsBorrowMut_pos {B : LLBCSharp.RegionAbs} {ℓ : LLBCSharp.Loan}
    (h : B.containsBorrowMut ℓ = Bool.true) : 0 < B.countBorrowMut ℓ := by
  obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp h
  exact Nat.lt_of_lt_of_le (val_containsBorrowMut_pos hcv) (mem_le_sum (f := fun w => w.countBorrowMut ℓ) hv)

private theorem regionAbs_listSumCnt_loanShr_pos {B : LLBCSharp.RegionAbs} {ℓ : LLBCSharp.Loan}
    (h : B.containsLoanShr ℓ = Bool.true) :
    0 < LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) B.vals := by
  obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp h
  exact Nat.lt_of_lt_of_le (val_containsLoanShr_pos hcv) (mem_le_sum (f := fun w => w.countLoanShr ℓ) hv)

private theorem abs_containsLoanShr_pos {Ω : LLBCSharp.State} {B : LLBCSharp.RegionAbs} {ℓ : LLBCSharp.Loan}
    (hB : B ∈ Ω.abs) (hc : B.containsLoanShr ℓ = Bool.true) :
    0 < LLBCSharp.absSumCnt (LLBCSharp.Val.countLoanShr ℓ) Ω.abs :=
  Nat.lt_of_lt_of_le (regionAbs_listSumCnt_loanShr_pos hc)
    (mem_le_sum (f := fun C : RegionAbs => LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) C.vals) hB)

private theorem abs_containsLoanShr_disj {Ω : LLBCSharp.State}
    (hu : Ω.UniqueLoanShr) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ Ω.abs) (hB : B ∈ Ω.abs) (hne : A.absId ≠ B.absId) {ℓ : LLBCSharp.Loan}
    (hcA : A.containsLoanShr ℓ = Bool.true) : B.containsLoanShr ℓ = Bool.false := by
  rw [Bool.eq_false_iff]; intro hcB
  have hndA : Ω.abs.Nodup := List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd
  have hsum := list_sum_add_of_nodup (fun X : RegionAbs => LLBCSharp.listSumCnt (LLBCSharp.Val.countLoanShr ℓ) X.vals)
    hndA hA hB (fun h => hne (congrArg LLBCSharp.RegionAbs.absId h))
  have hpA := regionAbs_listSumCnt_loanShr_pos hcA
  have hpB := regionAbs_listSumCnt_loanShr_pos hcB
  have hamo := (hu ℓ).2.2.1; dsimp only [LLBCSharp.absSumCnt] at hamo; omega

private theorem MergeAbs.containsBorrowMut_false_of_cancel {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan} :
    A₀.containsBorrowMut ℓ = Bool.false → A₁.countBorrowMut ℓ ≤ 1 →
    A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
    A.containsBorrowMut ℓ = Bool.false := by
  induction hm with
  | union =>
    intro _ _ hlm0 hlma
    rw [Bool.eq_false_iff] at hlma; exfalso; apply hlma
    simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_append, Bool.or_eq_true]; exact .inl hlm0
  | @mutCancel A₀' A₁' A' ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ hm' ih =>
    intro hbm0 hcb1 hlm0 hlma
    have hbm0' : ({ A₀' with vals := pre₀ ++ suf₀ } : RegionAbs).containsBorrowMut ℓ = Bool.false := by
      simpa only [LLBCSharp.RegionAbs.containsBorrowMut, hvals₀, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsBorrowMut, Bool.or_false] using hbm0
    by_cases heq : ℓ = ℓ_c
    · subst heq
      have hbm1_eq : A₁'.countBorrowMut ℓ = 1 + ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ := by
        simp [LLBCSharp.RegionAbs.countBorrowMut, hvals₁, LLBCSharp.Val.countBorrowMut]; omega
      have hbm1_0 : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ = 0 := by omega
      have hbm1' : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowMut ℓ = Bool.false := by
        rw [Bool.eq_false_iff]; intro h; have := regionAbs_containsBorrowMut_pos h; omega
      rw [Bool.eq_false_iff]; intro hbmA
      obtain ⟨w, hw, hbw⟩ := List.any_eq_true.mp hbmA
      rcases LLBCSharp.MergeAbs.vals_subset hm' hw with h0 | h1
      · rw [Bool.eq_false_iff] at hbm0'; exact hbm0' (List.any_eq_true.mpr ⟨w, h0, hbw⟩)
      · rw [Bool.eq_false_iff] at hbm1'; exact hbm1' (List.any_eq_true.mpr ⟨w, h1, hbw⟩)
    · have hle : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ ≤ A₁'.countBorrowMut ℓ := by
        simp only [LLBCSharp.RegionAbs.countBorrowMut, hvals₁,
          List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
      have hlm0' : ({ A₀' with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.true := by
        simpa only [LLBCSharp.RegionAbs.containsLoanMut, hvals₀, List.any_append, List.any_cons,
          List.any_nil, LLBCSharp.Val.containsLoanMut, beq_false_of_ne heq, Bool.false_or, Bool.or_false] using hlm0
      exact ih hbm0' (Nat.le_trans hle hcb1) hlm0' hlma
  | @sharedCancel A₀' A₁' A' ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    intro hbm0 hcb1 hlm0 hlma
    have hle : ({ A₁' with vals := pre₁ ++ suf₁ } : RegionAbs).countBorrowMut ℓ ≤ A₁'.countBorrowMut ℓ := by
      simp only [LLBCSharp.RegionAbs.countBorrowMut, hvals₁,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
    exact ih hbm0 (Nat.le_trans hle hcb1) hlm0 hlma
  | projCancel _ _ _ _ _ ih => exact ih

private theorem MergeAbs.proj_sub_perm {A₀ A₁ A : RegionAbs} (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    (∃ d₀ u₀ d₁ u₁, A₀.projLoansData.Perm (d₀ ++ u₀) ∧ A₁.projLoansData.Perm (d₁ ++ u₁) ∧ A.projLoansData.Perm (u₀ ++ u₁)) ∧
    (∃ d₀ u₀ d₁ u₁, A₀.projBorrowsData.Perm (d₀ ++ u₀) ∧ A₁.projBorrowsData.Perm (d₁ ++ u₁) ∧ A.projBorrowsData.Perm (u₀ ++ u₁)) := by
  induction hm with
  | union A₀' A₁' _ _ =>
    exact ⟨⟨[], A₀'.projLoansData, [], A₁'.projLoansData, .refl _, .refl _, by simp [LLBCSharp.RegionAbs.projLoansData]⟩,
      ⟨[], A₀'.projBorrowsData, [], A₁'.projBorrowsData, .refl _, .refl _, by simp [LLBCSharp.RegionAbs.projBorrowsData]⟩⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel A₀' A₁' A' σ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ _ ih =>
    obtain ⟨⟨dl0, ul0, dl1, ul1, hpl0, hpl1, hplA⟩, ⟨db0, ub0, db1, ub1, hpb0, hpb1, hpbA⟩⟩ := ih
    refine ⟨?_, ?_⟩
    · have h0 : A₀'.projLoansData.Perm ((LLBCSharp.AbsProj.projLoans σ τ₀ R₀).projLoansSlotData?.toList ++
          ({ A₀' with projs := pre₀ ++ suf₀ } : RegionAbs).projLoansData) := by
        simp only [LLBCSharp.RegionAbs.projLoansData, hprojs₀, List.filterMap_append, List.filterMap_cons]
        cases LLBCSharp.AbsProj.projLoansSlotData? (.projLoans σ τ₀ R₀) with
        | none => simp
        | some s => simp only [Option.toList_some, List.singleton_append, List.append_assoc]; exact List.perm_middle
      have h1 : A₁'.projLoansData = ({ A₁' with projs := pre₁ ++ suf₁ } : RegionAbs).projLoansData := by
        simp [LLBCSharp.RegionAbs.projLoansData, hprojs₁,
          show LLBCSharp.AbsProj.projLoansSlotData? (.projBorrows σ τ₁ R₁) = none from rfl]
      refine ⟨(LLBCSharp.AbsProj.projLoans σ τ₀ R₀).projLoansSlotData?.toList ++ dl0, ul0, dl1, ul1, ?_, h1 ▸ hpl1, hplA⟩
      rw [List.append_assoc]; exact h0.trans (hpl0.append_left _)
    · have h0 : A₀'.projBorrowsData = ({ A₀' with projs := pre₀ ++ suf₀ } : RegionAbs).projBorrowsData := by
        simp [LLBCSharp.RegionAbs.projBorrowsData, hprojs₀,
          show LLBCSharp.AbsProj.projBorrowsSlotData? (.projLoans σ τ₀ R₀) = none from rfl]
      have h1 : A₁'.projBorrowsData.Perm ((LLBCSharp.AbsProj.projBorrows σ τ₁ R₁).projBorrowsSlotData?.toList ++
          ({ A₁' with projs := pre₁ ++ suf₁ } : RegionAbs).projBorrowsData) := by
        simp only [LLBCSharp.RegionAbs.projBorrowsData, hprojs₁, List.filterMap_append, List.filterMap_cons]
        cases LLBCSharp.AbsProj.projBorrowsSlotData? (.projBorrows σ τ₁ R₁) with
        | none => simp
        | some s => simp only [Option.toList_some, List.singleton_append, List.append_assoc]; exact List.perm_middle
      refine ⟨db0, ub0, (LLBCSharp.AbsProj.projBorrows σ τ₁ R₁).projBorrowsSlotData?.toList ++ db1, ub1, h0 ▸ hpb0, ?_, hpbA⟩
      rw [List.append_assoc]; exact h1.trans (hpb1.append_left _)

private theorem val_activeLoansMutData_eq (v : LLBCSharp.Val) :
    v.activeLoansMutData = (activeLoanMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeLoansMutData, activeLoanMutTys, *]

private theorem val_activeBorrowsMutData_eq (v : LLBCSharp.Val) :
    v.activeBorrowsMutData = (activeBorrowMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeBorrowsMutData, activeBorrowMutTys, *]

private theorem mergeAbs_inSlotData_nodup {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) (hnd₀ : A₀.inSlotData.Nodup) (hnd₁ : A₁.inSlotData.Nodup)
    (hdlm : ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1)
    (hdisjPL : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1) : A.inSlotData.Nodup := by
  let f : LLBCSharp.Loan × LLBCSharp.Ty → LLBCSharp.SlotKey × DataTy := fun (ℓ, τ) => (.loan ℓ, LLBCSharp.eraseTyData τ)
  have hlm_eq : ∀ X : RegionAbs, X.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) = (regionAbsLoanMutTys X).map f := by
    intro X; simp only [LLBCSharp.RegionAbs.loansMutData, regionAbsLoanMutTys, List.map_flatMap]
    congr 1; funext v; rw [val_activeLoansMutData_eq, List.map_map]; rfl
  obtain ⟨hnd_lm0, hnd_pl0, _⟩ := List.nodup_append.mp hnd₀
  obtain ⟨hnd_lm1, hnd_pl1, _⟩ := List.nodup_append.mp hnd₁
  rw [hlm_eq] at hnd_lm0 hnd_lm1
  obtain ⟨_, lm₀_rem, _, _, hp_l0, _, hp_lA⟩ := MergeAbs.slot_decomp hm
  have hnd_lmA : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).Nodup := by
    rw [hlm_eq]; refine (hp_lA.map f).nodup_iff.mpr ?_; rw [List.map_append]
    have hnd_rem : (lm₀_rem.map f).Nodup :=
      (List.nodup_append.mp (by rw [← List.map_append]; exact (hp_l0.map f).nodup_iff.mp hnd_lm0)).1
    refine List.nodup_append.mpr ⟨hnd_rem, hnd_lm1, fun p hp q hq heq => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp; obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact hdlm p' (hp_l0.symm.subset (List.mem_append_left _ hp')) q' hq'
      (by dsimp only [f] at heq; injection (congrArg Prod.fst heq))
  obtain ⟨⟨_, _, _, _, hpu0, hpu1, hpuA⟩, _⟩ := MergeAbs.proj_sub_perm hm
  have hnd_plA : A.projLoansData.Nodup := by
    refine hpuA.nodup_iff.mpr (List.nodup_append.mpr
      ⟨(List.nodup_append.mp (hpu0.nodup_iff.mp hnd_pl0)).2.1,
       (List.nodup_append.mp (hpu1.nodup_iff.mp hnd_pl1)).2.1, fun p hp q hq heq =>
        hdisjPL p (hpu0.symm.subset (List.mem_append_right _ hp)) q (hpu1.symm.subset (List.mem_append_right _ hq)) (congrArg Prod.fst heq)⟩)
  refine List.nodup_append.mpr ⟨hnd_lmA, hnd_plA, fun p hp q hq heq => ?_⟩
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp; obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  cases r <;> simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr; rcases hr with ⟨_, _, rfl⟩; cases heq

private theorem mergeAbs_outSlotData_nodup {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) (hnd₀ : A₀.outSlotData.Nodup) (hnd₁ : A₁.outSlotData.Nodup)
    (hdbm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1)
    (hdisjPB : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1) : A.outSlotData.Nodup := by
  let f : LLBCSharp.Loan × LLBCSharp.Ty → LLBCSharp.SlotKey × DataTy := fun (ℓ, τ) => (.loan ℓ, LLBCSharp.eraseTyData τ)
  have hbm_eq : ∀ X : RegionAbs, X.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) = (regionAbsBorrowMutTys X).map f := by
    intro X; simp only [LLBCSharp.RegionAbs.borrowsMutData, regionAbsBorrowMutTys, List.map_flatMap]
    congr 1; funext v; rw [val_activeBorrowsMutData_eq, List.map_map]; rfl
  obtain ⟨hnd_bm0, hnd_pb0, _⟩ := List.nodup_append.mp hnd₀
  obtain ⟨hnd_bm1, hnd_pb1, _⟩ := List.nodup_append.mp hnd₁
  rw [hbm_eq] at hnd_bm0 hnd_bm1
  obtain ⟨bm₁_rem, _, _, hp_b1, _, hp_bA, _⟩ := MergeAbs.slot_decomp hm
  have hnd_bmA : (A.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).Nodup := by
    rw [hbm_eq]; refine (hp_bA.map f).nodup_iff.mpr ?_; rw [List.map_append]
    have hnd_rem : (bm₁_rem.map f).Nodup :=
      (List.nodup_append.mp (by rw [← List.map_append]; exact (hp_b1.map f).nodup_iff.mp hnd_bm1)).1
    refine List.nodup_append.mpr ⟨hnd_bm0, hnd_rem, fun p hp q hq heq => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp; obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact hdbm p' hp' q' (hp_b1.symm.subset (List.mem_append_left _ hq'))
      (by dsimp only [f] at heq; injection (congrArg Prod.fst heq))
  obtain ⟨_, ⟨_, _, _, _, hpu0, hpu1, hpuA⟩⟩ := MergeAbs.proj_sub_perm hm
  have hnd_pbA : A.projBorrowsData.Nodup := by
    refine hpuA.nodup_iff.mpr (List.nodup_append.mpr
      ⟨(List.nodup_append.mp (hpu0.nodup_iff.mp hnd_pb0)).2.1,
       (List.nodup_append.mp (hpu1.nodup_iff.mp hnd_pb1)).2.1, fun p hp q hq heq =>
        hdisjPB p (hpu0.symm.subset (List.mem_append_right _ hp)) q (hpu1.symm.subset (List.mem_append_right _ hq)) (congrArg Prod.fst heq)⟩)
  refine List.nodup_append.mpr ⟨hnd_bmA, hnd_pbA, fun p hp q hq heq => ?_⟩
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp; obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  cases r <;> simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr; rcases hr with ⟨_, _, rfl⟩; cases heq

private theorem allInSlotData_nodup_of (edgeChildTys : AbsId → AbsId → List DataTy) {A : RegionAbs}
    (h_in : A.inSlotData.Nodup) (h_ppl : A.pendingProjLoansData.Nodup) (h_w : A.waitsOn.Nodup) :
    (A.allInSlotData edgeChildTys).Nodup := by
  dsimp only [LLBCSharp.RegionAbs.allInSlotData]
  exact List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨h_in, h_ppl, fun _ hp1 _ hp2 heq => pendingProjLoansData_not_inSlotData A (heq ▸ hp2) hp1⟩,
      nodup_childOutSlotData edgeChildTys A.absId h_w,
      fun _ hp1 _ hp2 heq => childOutSlotData_not_pre edgeChildTys A (heq ▸ hp2) hp1⟩

private theorem allOutSlotData_nodup_of {A : RegionAbs}
    (h_out : A.outSlotData.Nodup) (h_ppb : A.pendingProjBorrowsData.Nodup) : A.allOutSlotData.Nodup := by
  refine List.nodup_append.mpr ⟨h_out, h_ppb, fun _ hp _ hq heq => ?_⟩
  subst heq; obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
  cases r <;> simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr; rcases hr with ⟨_, _, rfl⟩
  rcases List.mem_append.mp hp with hp_bm | hp_pb
  · obtain ⟨⟨_, _⟩, _, h1⟩ := List.mem_map.mp hp_bm; cases h1
  · obtain ⟨r', _, hr'⟩ := List.mem_filterMap.mp hp_pb; cases r' <;> simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr'

private theorem abs_disj_loansMut_of_unique {Ω : LLBCSharp.State}
    (hulm : Ω.UniqueLoanMut) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {A₀ A₁ : RegionAbs} (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : LLBCSharp.Val, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := fun v => by
    induction v <;> simp_all [activeLoanMutTys, LLBCSharp.Val.countLoanMut, List.count_append] <;> split <;> simp_all [eq_comm]
  have hvs : ∀ vs : List LLBCSharp.Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
      (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
    induction vs with | nil => simp | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
  have hc0 : 1 ≤ A₀.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [show regionAbsLoanMutTys A₀ = A₀.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hc1 : 1 ≤ A₁.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)
    rw [show regionAbsLoanMutTys A₁ = A₁.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hsum := list_sum_add_of_nodup (fun B : RegionAbs => B.countLoanMut ℓ)
    (List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd) hA₀ hA₁
    (fun h => hne (congrArg LLBCSharp.RegionAbs.absId h))
  have hle := (hulm ℓ).2.2.1; change (Ω.abs.map fun B => B.countLoanMut ℓ).sum ≤ 1 at hle; omega

private theorem abs_disj_borrowsMut_of_unique {Ω : LLBCSharp.State}
    (hubm : Ω.UniqueBorrowMut) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {A₀ A₁ : RegionAbs} (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : LLBCSharp.Val, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := fun v => by
    induction v with
    | borrowMut ℓ' z ih => simp only [activeBorrowMutTys, LLBCSharp.Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons, List.count_nil, Nat.zero_add]; split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ => simp only [activeBorrowMutTys, List.map_append, List.count_append, LLBCSharp.Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, LLBCSharp.Val.countBorrowMut]
  have hvs : ∀ vs : List LLBCSharp.Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
      (vs.map (LLBCSharp.Val.countBorrowMut ℓ)).sum := fun vs => by
    induction vs with | nil => simp | cons v vs ih => simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]; have := hcv v; omega
  have hc0 := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)) (hvs A₀.vals)
  have hc1 := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)) (hvs A₁.vals)
  have hsum := list_sum_add_of_nodup (fun B : RegionAbs => B.countBorrowMut ℓ)
    (List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd) hA₀ hA₁
    (fun h => hne (congrArg LLBCSharp.RegionAbs.absId h))
  have hle := (hubm ℓ).2.2.1; change (Ω.abs.map fun B => B.countBorrowMut ℓ).sum ≤ 1 at hle
  dsimp only [LLBCSharp.RegionAbs.countBorrowMut, LLBCSharp.listSumCnt] at hsum hle; omega

/-! ## Section 2: `HandoffEdge` Remapping & `countP` Helpers -/

private def remapParentEdge (a_new a₀ a₁ : AbsId) (e : HandoffEdge GF) : Option (HandoffEdge GF) :=
  if e.prodId == a₁ then none
  else some
    { prodId := if e.prodId == a₀ then a_new else e.prodId
      consId := if e.consId == a₀ || e.consId == a₁ then a_new else e.consId
      pred := e.pred
      shrPred := e.shrPred }

private theorem edgesExtraOuts_remapParentEdge_other (a_new a₀ a₁ cid : AbsId)
    (hneA : cid ≠ a_new) (hne0 : cid ≠ a₀) (hne1 : cid ≠ a₁) (edges : List (HandoffEdge GF)) :
    edgesExtraOuts (edges.filterMap (remapParentEdge a_new a₀ a₁)) cid =
      (edgesExtraOuts edges cid).map (fun p =>
        (if p.1 == a₀ || p.1 == a₁ then a_new else p.1, p.2)) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.filterMap_cons]; dsimp only [edgesExtraOuts] at ih ⊢; rw [List.filter_cons]
    by_cases hp1 : e.prodId = a₁
    · simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, beq_false_of_ne (hp1 ▸ hne1.symm), Bool.false_eq_true]; exact ih
    · simp only [remapParentEdge, beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hp0 : e.prodId = a₀
      · simp only [beq_iff_eq.mpr hp0, ↓reduceIte, beq_false_of_ne hneA.symm, beq_false_of_ne (hp0 ▸ hne0.symm), Bool.false_eq_true]; exact ih
      · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
        by_cases hec : (e.prodId == cid) = Bool.true
        · simp only [hec, ↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih
        · simp only [Bool.eq_false_iff.mpr hec, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem edgesExtraIns_remapParentEdge_other (a_new a₀ a₁ cid : AbsId)
    (hneA : cid ≠ a_new) (hne0 : cid ≠ a₀) (hne1 : cid ≠ a₁) {edges : List (HandoffEdge GF)}
    (hno1 : ∀ e ∈ edges, e.consId = cid → e.prodId ≠ a₁) :
    edgesExtraIns (edges.filterMap (remapParentEdge a_new a₀ a₁)) cid =
      (edgesExtraIns edges cid).map (remapParentExtraIn a_new a₀) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun x hx => hno1 x (List.mem_cons_of_mem _ hx)
    rw [List.filterMap_cons]; dsimp only [edgesExtraIns] at ih' ⊢; rw [List.filter_cons]
    by_cases hp1 : e.prodId = a₁
    · have hne_c : e.consId ≠ cid := fun hc => hno1 e List.mem_cons_self hc hp1
      simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, beq_false_of_ne hne_c, Bool.false_eq_true]; exact ih'
    · simp only [remapParentEdge, beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hc0 : e.consId = a₀
      · simp only [beq_iff_eq.mpr hc0, Bool.true_or, ↓reduceIte, beq_false_of_ne hneA.symm,
          beq_false_of_ne (hc0 ▸ hne0.symm), Bool.false_eq_true]; exact ih'
      · by_cases hc1 : e.consId = a₁
        · simp only [beq_false_of_ne hc0, beq_iff_eq.mpr hc1, Bool.false_or, ↓reduceIte,
            beq_false_of_ne hneA.symm, beq_false_of_ne (hc1 ▸ hne1.symm), Bool.false_eq_true]; exact ih'
        · have hc_f : (e.consId == a₀ || e.consId == a₁) = Bool.false := by simp [beq_false_of_ne hc0, beq_false_of_ne hc1]
          simp only [hc_f, Bool.false_eq_true, ↓reduceIte]
          by_cases hec : (e.consId == cid) = Bool.true
          · simp only [hec, ↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih'
          · simp only [Bool.eq_false_iff.mpr hec, Bool.false_eq_true, ↓reduceIte]; exact ih'

private theorem edgesExtraOuts_remapParentEdge_new (a_new a₀ a₁ : AbsId) (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, e.prodId ≠ a₀ → e.prodId ≠ a₁ → e.prodId ≠ a_new)
    (hno0 : ∀ e ∈ edges, e.prodId = a₀ → e.consId ≠ a₀ ∧ e.consId ≠ a₁) :
    edgesExtraOuts (edges.filterMap (remapParentEdge a_new a₀ a₁)) a_new = edgesExtraOuts edges a₀ := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx)) (fun x hx => hno0 x (List.mem_cons_of_mem _ hx))
    rw [List.filterMap_cons]; dsimp only [edgesExtraOuts] at ih' ⊢; rw [List.filter_cons]
    by_cases hp1 : e.prodId = a₁
    · simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, beq_false_of_ne (hp1 ▸ hne01.symm), Bool.false_eq_true]; exact ih'
    · simp only [remapParentEdge, beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hp0 : e.prodId = a₀
      · have hc := hno0 e List.mem_cons_self hp0
        have hc_f : (e.consId == a₀ || e.consId == a₁) = Bool.false := by simp [beq_false_of_ne hc.1, beq_false_of_ne hc.2]
        simp only [beq_iff_eq.mpr hp0, beq_self_eq_true, hc_f, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact congrArg (_ :: ·) ih'
      · simp only [beq_false_of_ne hp0, beq_false_of_ne (hneA e List.mem_cons_self hp0 hp1), Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem edgesExtraIns_remapParentEdge_new (a_new a₀ a₁ : AbsId) (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, e.consId ≠ a₀ → e.consId ≠ a₁ → e.consId ≠ a_new)
    (hno_in0 : ∀ e ∈ edges, e.consId = a₀ → e.prodId ≠ a₀)
    (hno_in1 : ∀ e ∈ edges, e.consId = a₁ → e.prodId ≠ a₀ ∧ e.prodId ≠ a₁) :
    (edgesExtraIns (edges.filterMap (remapParentEdge a_new a₀ a₁)) a_new).Perm
      ((edgesExtraIns edges a₀).filter (fun p => p.1 != a₁) ++ edgesExtraIns edges a₁) := by
  induction edges with
  | nil => simp [edgesExtraIns]
  | cons e es ih =>
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hno_in0 x (List.mem_cons_of_mem _ hx)) (fun x hx => hno_in1 x (List.mem_cons_of_mem _ hx))
    rw [List.filterMap_cons]; dsimp only [edgesExtraIns] at ih' ⊢; rw [List.filter_cons, List.filter_cons]
    by_cases hp1 : e.prodId = a₁
    · simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte]
      by_cases hc0 : e.consId = a₀
      · simp only [beq_iff_eq.mpr hc0, beq_false_of_ne (hc0 ▸ hne01), ↓reduceIte,
          Bool.false_eq_true, List.map_cons, List.filter_cons, hp1, bne_self_eq_false]; exact ih'
      · by_cases hc1 : e.consId = a₁
        · exact absurd hp1 (hno_in1 e List.mem_cons_self hc1).2
        · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]; exact ih'
    · simp only [remapParentEdge, beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hc0 : e.consId = a₀
      · simp only [beq_iff_eq.mpr hc0, Bool.true_or, beq_self_eq_true, beq_false_of_ne (hno_in0 e List.mem_cons_self hc0),
          beq_false_of_ne (hc0 ▸ hne01), ↓reduceIte, Bool.false_eq_true, List.map_cons, List.filter_cons,
          bne_iff_ne.mpr hp1, List.cons_append]
        exact List.Perm.cons _ ih'
      · by_cases hc1 : e.consId = a₁
        · simp only [beq_false_of_ne hc0, beq_iff_eq.mpr hc1, Bool.false_or, beq_self_eq_true,
            beq_false_of_ne (hno_in1 e List.mem_cons_self hc1).1, ↓reduceIte, Bool.false_eq_true, List.map_cons]
          exact (List.Perm.cons _ ih').trans List.perm_middle.symm
        · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.or_self,
            beq_false_of_ne (hneA e List.mem_cons_self hc0 hc1), Bool.false_eq_true, ↓reduceIte]; exact ih'

private theorem edgesExtraIns_match_child {a₀ a₁ : AbsId} {edges : List (HandoffEdge GF)}
    (hprod1 : ∀ e ∈ edges, e.prodId = a₁ → e.consId = a₀) :
    ((edgesExtraIns edges a₀).filter fun p => p.1 == a₁).map Prod.snd =
      (edgesExtraOuts edges a₁).map Prod.snd := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun x hx => hprod1 x (List.mem_cons_of_mem _ hx)
    dsimp only [edgesExtraIns, edgesExtraOuts] at ih' ⊢; rw [List.filter_cons, List.filter_cons]
    by_cases hp1 : e.prodId = a₁
    · simp [hp1, hprod1 e List.mem_cons_self hp1, ih']
    · by_cases hc0 : e.consId = a₀ <;> simp [hc0, hp1, ih']

private theorem edgesExtraShrIns_match_child {a₀ a₁ : AbsId} {edges : List (HandoffEdge GF)}
    (hprod1 : ∀ e ∈ edges, e.prodId = a₁ → e.consId = a₀) :
    ((edgesExtraShrIns edges a₀).filter fun p => p.1 == a₁).map Prod.snd =
      (edgesExtraShrOuts edges a₁).map Prod.snd := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun x hx => hprod1 x (List.mem_cons_of_mem _ hx)
    dsimp only [edgesExtraShrIns, edgesExtraShrOuts] at ih' ⊢; rw [List.filter_cons, List.filter_cons]
    by_cases hp1 : e.prodId = a₁
    · simp [hp1, hprod1 e List.mem_cons_self hp1, ih']
    · by_cases hc0 : e.consId = a₀ <;> simp [hc0, hp1, ih']

private theorem edgesExtraShrOuts_remapParentEdge_new (a_new a₀ a₁ : AbsId)
    (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, e.prodId ≠ a₀ → e.prodId ≠ a₁ → e.prodId ≠ a_new)
    (hno_out0 : ∀ e ∈ edges, e.prodId = a₀ → e.consId ≠ a₀ ∧ e.consId ≠ a₁) :
    edgesExtraShrOuts (edges.filterMap (remapParentEdge a_new a₀ a₁)) a_new = edgesExtraShrOuts edges a₀ := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hno_out0 x (List.mem_cons_of_mem _ hx))
    dsimp only [List.filterMap_cons, edgesExtraShrOuts] at ih' ⊢
    by_cases hp1 : e.prodId = a₁
    · simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, beq_false_of_ne (hp1 ▸ hne01.symm),
        Bool.false_eq_true, List.filter_cons, ih']
    · by_cases hp0 : e.prodId = a₀
      · have hc := hno_out0 e List.mem_cons_self hp0
        simp only [remapParentEdge, beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte,
          beq_iff_eq.mpr hp0, beq_self_eq_true, beq_false_of_ne hc.1, beq_false_of_ne hc.2,
          Bool.or_self, List.filter_cons, List.map_cons, ih']
      · have hpA := hneA e List.mem_cons_self hp0 hp1
        simp only [remapParentEdge, beq_false_of_ne hp1, beq_false_of_ne hp0, beq_false_of_ne hpA,
          Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih']

private theorem edgesExtraShrIns_remapParentEdge_new (a_new a₀ a₁ : AbsId)
    (hne01 : a₀ ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hneA : ∀ e ∈ edges, e.consId ≠ a₀ → e.consId ≠ a₁ → e.consId ≠ a_new)
    (hno_in0 : ∀ e ∈ edges, e.consId = a₀ → e.prodId ≠ a₀)
    (hno_in1 : ∀ e ∈ edges, e.consId = a₁ → e.prodId ≠ a₀ ∧ e.prodId ≠ a₁) :
    (((edgesExtraShrIns edges a₀).filter fun p => p.1 != a₁) ++ edgesExtraShrIns edges a₁).Perm
      (edgesExtraShrIns (edges.filterMap (remapParentEdge a_new a₀ a₁)) a_new) := by
  induction edges with
  | nil => simp [edgesExtraShrIns]
  | cons e es ih =>
    have ih' := ih (fun x hx => hneA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hno_in0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hno_in1 x (List.mem_cons_of_mem _ hx))
    dsimp only [List.filterMap_cons, edgesExtraShrIns] at ih' ⊢
    by_cases hp1 : e.prodId = a₁
    · simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, List.filter_cons]
      by_cases hc0 : e.consId = a₀
      · simp only [hc0, beq_self_eq_true, beq_false_of_ne hne01, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.filter_cons, hp1, bne_self_eq_false]; exact ih'
      · by_cases hc1 : e.consId = a₁
        · exact absurd hp1 (hno_in1 e List.mem_cons_self hc1).2
        · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]; exact ih'
    · simp only [remapParentEdge, beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hc0 : e.consId = a₀
      · simp only [beq_iff_eq.mpr hc0, Bool.true_or, beq_self_eq_true, beq_false_of_ne (hno_in0 e List.mem_cons_self hc0),
          beq_false_of_ne (hc0 ▸ hne01), ↓reduceIte, Bool.false_eq_true, List.map_cons, List.filter_cons,
          bne_iff_ne.mpr hp1, List.cons_append]
        exact List.Perm.cons _ ih'
      · by_cases hc1 : e.consId = a₁
        · simp only [beq_false_of_ne hc0, beq_iff_eq.mpr hc1, Bool.false_or, beq_self_eq_true,
            beq_false_of_ne (hno_in1 e List.mem_cons_self hc1).1, ↓reduceIte, Bool.false_eq_true, List.map_cons]
          exact List.perm_middle.trans (List.Perm.cons _ ih')
        · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.or_self,
            beq_false_of_ne (hneA e List.mem_cons_self hc0 hc1), Bool.false_eq_true, ↓reduceIte]; exact ih'

private theorem edgesExtraShrOuts_remapParentEdge_other_snd (a_new a₀ a₁ c : AbsId)
    (hcA : c ≠ a_new) (hc0 : c ≠ a₀) (hc1 : c ≠ a₁)
    (edges : List (HandoffEdge GF)) :
    (edgesExtraShrOuts (edges.filterMap (remapParentEdge a_new a₀ a₁)) c).map Prod.snd =
      (edgesExtraShrOuts edges c).map Prod.snd := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    dsimp only [List.filterMap_cons, edgesExtraShrOuts] at ih ⊢
    by_cases hp1 : e.prodId = a₁
    · simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, beq_false_of_ne (hp1 ▸ hc1.symm),
        Bool.false_eq_true, List.filter_cons, ih]
    · by_cases hp0 : e.prodId = a₀
      · simp only [remapParentEdge, beq_false_of_ne hp1, beq_iff_eq.mpr hp0, beq_false_of_ne hcA.symm,
          beq_false_of_ne (hp0 ▸ hc0.symm), Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]
      · by_cases hpc : e.prodId = c
        · simp only [remapParentEdge, beq_false_of_ne hp1, beq_false_of_ne hp0, Bool.false_eq_true,
            ↓reduceIte, beq_iff_eq.mpr hpc, List.filter_cons, List.map_cons, ih]
        · simp only [remapParentEdge, beq_false_of_ne hp1, beq_false_of_ne hp0, beq_false_of_ne hpc,
            Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]

private theorem edgesExtraShrIns_remapParentEdge_other_snd (a_new a₀ a₁ c : AbsId)
    (hcA : c ≠ a_new) (hc0 : c ≠ a₀) (hc1 : c ≠ a₁)
    {edges : List (HandoffEdge GF)}
    (hno_p1 : ∀ e ∈ edges, e.consId = c → e.prodId ≠ a₁) :
    (edgesExtraShrIns (edges.filterMap (remapParentEdge a_new a₀ a₁)) c).map Prod.snd =
      (edgesExtraShrIns edges c).map Prod.snd := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun x hx => hno_p1 x (List.mem_cons_of_mem _ hx)
    dsimp only [List.filterMap_cons, edgesExtraShrIns] at ih' ⊢
    by_cases hp1 : e.prodId = a₁
    · have hnc : e.consId ≠ c := fun h => hno_p1 e List.mem_cons_self h hp1
      simp only [remapParentEdge, beq_iff_eq.mpr hp1, ↓reduceIte, beq_false_of_ne hnc,
        Bool.false_eq_true, List.filter_cons, ih']
    · by_cases hce0 : e.consId = a₀
      · simp only [remapParentEdge, beq_false_of_ne hp1, beq_iff_eq.mpr hce0, Bool.true_or, ↓reduceIte,
          beq_false_of_ne hcA.symm, beq_false_of_ne (hce0 ▸ hc0.symm), Bool.false_eq_true,
          List.filter_cons, ih']
      · by_cases hce1 : e.consId = a₁
        · simp only [remapParentEdge, beq_false_of_ne hp1, beq_false_of_ne hce0, beq_iff_eq.mpr hce1,
            Bool.false_or, ↓reduceIte, beq_false_of_ne hcA.symm, beq_false_of_ne (hce1 ▸ hc1.symm),
            Bool.false_eq_true, List.filter_cons, ih']
        · by_cases hcec : e.consId = c
          · simp only [remapParentEdge, beq_false_of_ne hp1, beq_false_of_ne hce0, beq_false_of_ne hce1,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hcec,
              List.filter_cons, List.map_cons, ih']
          · simp only [remapParentEdge, beq_false_of_ne hp1, beq_false_of_ne hce0, beq_false_of_ne hce1,
              beq_false_of_ne hcec, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih']

private theorem findAbs?_eq_some_of_mem_nodup : ∀ {abs : List RegionAbs},
    (abs.map RegionAbs.absId).Nodup → ∀ {B : RegionAbs}, B ∈ abs →
    abs.find? (fun C => C.absId == B.absId) = some B
  | [], _, _, hB => by cases hB
  | C :: cs, hnd, B, hB => by
    obtain ⟨hC, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hB with rfl | hB'
    · simp
    · have hne : C.absId ≠ B.absId := fun he => hC (he ▸ List.mem_map_of_mem hB')
      simp [beq_false_of_ne hne, findAbs?_eq_some_of_mem_nodup hnd' hB']

private theorem remapParentWaitingBacks_congr_core {E : LeanDev.ITree.Effect}
    {Ω_l : State} {a_new a₀ a₁ : AbsId} {et_ctx : AbsId → AbsId → List DataTy}
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup) (hwf_wo : Ω_l.WaitsOnWF)
    (het : ∀ B ∈ Ω_l.abs, ∀ cid, et_ctx B.absId cid = B.edgeOutTysFor cid)
    (het0 : ∀ cid, Ω_l.edgeChildTysOf a₀ cid = et_ctx a₀ cid)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ a₀ → C.absId ≠ a₁ → a₁ ∉ C.waitsOn)
    (hnotA : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ a₀ → w ≠ a₁ → w ≠ a_new) :
    ∀ (xs : List RegionAbs) (ρ : SemEnv E), (∀ C ∈ xs, C ∈ Ω_l.abs) →
      LLBCSharp.remapParentWaitingBacks a_new a₀ a₁ Ω_l.edgeChildTysOf xs ρ =
        remapParentWaitingBacksCore a_new a₀ a₁ et_ctx xs ρ
  | [], _, _ => rfl
  | C :: rest, ρ, hxs => by
    have hC := hxs C List.mem_cons_self
    dsimp only [LLBCSharp.remapParentWaitingBacks, remapParentWaitingBacksCore]
    have hρ_eq :
        (if (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = true then
          match ρ.getBack C.absId with
          | some backC =>
            let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
              if pid == a_new then Ω_l.edgeChildTysOf a₀ cid
              else if cid == a_new then Ω_l.edgeChildTysOf pid a₀ ++ Ω_l.edgeChildTysOf pid a₁
              else Ω_l.edgeChildTysOf pid cid
            let C_after := (C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
            ρ.setBack C.absId (remapMergedChildOutBack a_new a₀ a₀
              (C.allInSlotData Ω_l.edgeChildTysOf) (C_after.allInSlotData edgeTys') backC)
          | none => ρ
        else ρ) =
        (if (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = true then
          match ρ.getBack C.absId with
          | some backC =>
            let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
              if pid == a_new then et_ctx a₀ cid
              else if cid == a_new then et_ctx pid a₀ ++ et_ctx pid a₁
              else et_ctx pid cid
            let C_after := (C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
            ρ.setBack C.absId (remapMergedChildOutBackCore a_new a₀ a₀
              (C.allInSlotData et_ctx) (C_after.allInSlotData edgeTys') backC)
          | none => ρ
        else ρ) := by
      by_cases hcond : (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = true
      · simp only [hcond, ↓reduceIte]
        have hc_parts := by simpa [Bool.and_eq_true, bne_iff_ne] using hcond
        have hno1 : a₁ ∉ C.waitsOn := hnoOtherWaiter₁ C hC hc_parts.1.1 hc_parts.1.2
        have hcongr : ∀ {et₀ et₁ : AbsId → AbsId → List DataTy} {B : RegionAbs},
            (∀ w ∈ B.waitsOn, et₀ w B.absId = et₁ w B.absId) →
            B.allInSlotData et₀ = B.allInSlotData et₁ := fun {et₀ et₁ B} h => by
          simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
          congr 2; exact List.map_congr_left fun w hw => by rw [h w hw]
        have hall_C : C.allInSlotData Ω_l.edgeChildTysOf = C.allInSlotData et_ctx :=
          hcongr fun w hw => by
            obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist C hC w hw
            dsimp only [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?]
            rw [findAbs?_eq_some_of_mem_nodup hnd hT, het T hT]
        have hall_Ca :
            ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
              (fun pid cid =>
                if pid == a_new then Ω_l.edgeChildTysOf a₀ cid
                else if cid == a_new then Ω_l.edgeChildTysOf pid a₀ ++ Ω_l.edgeChildTysOf pid a₁
                else Ω_l.edgeChildTysOf pid cid) =
            ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
              (fun pid cid =>
                if pid == a_new then et_ctx a₀ cid
                else if cid == a_new then et_ctx pid a₀ ++ et_ctx pid a₁
                else et_ctx pid cid) :=
          hcongr fun w' hw' => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
            rw [show ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).absId = C.absId from rfl]
            by_cases h0 : w = a₀
            · simp only [h0, beq_self_eq_true, ↓reduceIte]
              by_cases ha1 : (a_new == a₁) = true
              · simp [ha1, het0]
              · simp [ha1, het0]
            · have hw1 : w ≠ a₁ := fun he => hno1 (he ▸ hw)
              have hneA : w ≠ a_new := hnotA C hC w hw h0 hw1
              simp only [beq_false_of_ne h0, beq_false_of_ne hw1, beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist C hC w hw
              have het_T : ∀ cid, Ω_l.edgeChildTysOf T.absId cid = et_ctx T.absId cid := fun cid => by
                dsimp only [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?]
                rw [findAbs?_eq_some_of_mem_nodup hnd hT, het T hT]
              simp only [LLBCSharp.RegionAbs.rewriteWaitsOn] at *
              split
              · rw [het_T a₀, het_T a₁]
              · rw [het_T C.absId]
        rw [hall_C, hall_Ca]; rfl
      · have hcond' : ¬((C.absId ≠ a₀ ∧ C.absId ≠ a₁) ∧ a₀ ∈ C.waitsOn) := by
          simpa [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] using hcond
        simp [hcond']
    exact Eq.trans (congrArg (LLBCSharp.remapParentWaitingBacks a_new a₀ a₁ Ω_l.edgeChildTysOf rest) hρ_eq)
      (remapParentWaitingBacks_congr_core hnd hwf_wo het het0 hnoOtherWaiter₁ hnotA rest _
        fun B hB => hxs B (List.mem_cons_of_mem _ hB))

private theorem synthesizeMergeParentChildITree_eq_core
    {E : LeanDev.ITree.Effect} {R : Type} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    {et_ctx : AbsId → AbsId → List DataTy}
    {k : ContITree E R} {ρ : SemEnv E} {vb₀ vb₁ : BackClosure E}
    (hm : LLBCSharp.MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A)
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup) (hwf_wo : Ω_l.WaitsOnWF)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hnotA₀_erase : A.absId ∉ A₀.waitsOn.erase A₁.absId) (hnotA₁ : A.absId ∉ A₁.waitsOn)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hnotA : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId)
    (het : ∀ B ∈ Ω_l.abs, ∀ cid, et_ctx B.absId cid = B.edgeOutTysFor cid)
    (h0 : ρ.getBack A₀.absId = some vb₀) (h1 : ρ.getBack A₁.absId = some vb₁) :
    LLBCSharp.synthesizeMergeParentChildITree Ω_l A₀ A₁ { A with edgeOutTys := A₀.edgeOutTys } k ρ =
      k (remapParentWaitingBacksCore A.absId A₀.absId A₁.absId et_ctx Ω_l.abs
        (ρ.setBack A.absId (mergeParentChildBackCore A₀ A₁
          { A with edgeOutTys := A₀.edgeOutTys } et_ctx vb₀ vb₁))) := by
  have hmem₀ := List.mem_of_find?_eq_some hA₀; have hmem₁ := List.mem_of_find?_eq_some hA₁
  have het_of : ∀ B ∈ Ω_l.abs, ∀ cid, Ω_l.edgeChildTysOf B.absId cid = et_ctx B.absId cid := fun B hB cid => by
    dsimp only [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?]
    rw [findAbs?_eq_some_of_mem_nodup hnd hB, het B hB cid]
  have hcongr : ∀ {et₀ et₁ : AbsId → AbsId → List DataTy} {B : RegionAbs},
      (∀ w ∈ B.waitsOn, et₀ w B.absId = et₁ w B.absId) →
      B.allInSlotData et₀ = B.allInSlotData et₁ := fun {et₀ et₁ B} h => by
    simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
    congr 2; exact List.map_congr_left fun w hw => by rw [h w hw]
  have hall₀ := hcongr fun w hw => by
    obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ w hw; exact het_of T hT A₀.absId
  have hall₁ := hcongr fun w hw => by
    obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ w hw; exact het_of T hT A₁.absId
  let A' := { A with edgeOutTys := A₀.edgeOutTys }
  have hallA : A'.allInSlotData
      (fun pid cid =>
        if pid == A'.absId then A₀.edgeOutTysFor cid
        else if cid == A'.absId then Ω_l.edgeChildTysOf pid A₀.absId ++ Ω_l.edgeChildTysOf pid A₁.absId
        else Ω_l.edgeChildTysOf pid cid) =
      A'.allInSlotData
      (fun pid cid =>
        if pid == A'.absId then A₀.edgeOutTysFor cid
        else if cid == A'.absId then et_ctx pid A₀.absId ++ et_ctx pid A₁.absId
        else et_ctx pid cid) :=
    hcongr fun w hw => by
      obtain ⟨hw_mem, _, _, _⟩ := hm.waitsOn_subset hw
      rcases hw_mem with hw0 | hw1
      · have hneA : w ≠ A'.absId := fun he => hnotA₀_erase (he ▸ hw0)
        simp only [beq_false_of_ne hneA, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ w (List.mem_of_mem_erase hw0)
        rw [het_of T hT A₀.absId, het_of T hT A₁.absId]
      · have hneA : w ≠ A'.absId := fun he => hnotA₁ (he ▸ hw1)
        simp only [beq_false_of_ne hneA, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ w hw1
        rw [het_of T hT A₀.absId, het_of T hT A₁.absId]
  dsimp only [LLBCSharp.synthesizeMergeParentChildITree]; rw [h1, h0]; dsimp only
  refine congrArg k (Eq.trans (congrArg (fun b =>
    LLBCSharp.remapParentWaitingBacks A'.absId A₀.absId A₁.absId Ω_l.edgeChildTysOf Ω_l.abs
      (ρ.setBack A'.absId b)) (a₂ := mergeParentChildBackCore A₀ A₁ A' et_ctx vb₀ vb₁) ?_)
    (remapParentWaitingBacks_congr_core hnd hwf_wo het (het_of A₀ hmem₀)
      hnoOtherWaiter₁ hnotA Ω_l.abs _ fun _ h => h))
  funext allIns; dsimp only [mergeParentChildBackCore]
  rw [hallA, hall₁, het_of A₁ hmem₁ A₀.absId, hall₀]; rfl

private theorem absIds_rewriteWaitsOnAll_local (Ω : LLBCSharp.State) (a_new a_old : AbsId) :
    (Ω.rewriteWaitsOnAll a_new a_old).abs.map LLBCSharp.RegionAbs.absId = Ω.abs.map LLBCSharp.RegionAbs.absId := by
  simp only [LLBCSharp.State.rewriteWaitsOnAll, List.map_map]; rfl

private theorem remapParentWaitingBacksCore_getBack_eq_of_fresh {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (edgeTys : AbsId → AbsId → List DataTy) (id : AbsId) :
    ∀ (absList : List RegionAbs) (ρ : SemEnv E),
      (∀ B ∈ absList, B.absId ≠ a₀ → B.absId ≠ a₁ → B.absId ≠ id) →
      (remapParentWaitingBacksCore a_new a₀ a₁ edgeTys absList ρ).getBack id = ρ.getBack id
  | [], _, _ => rfl
  | C :: rest, ρ, hfresh => by
    dsimp only [remapParentWaitingBacksCore]
    rw [remapParentWaitingBacksCore_getBack_eq_of_fresh a_new a₀ a₁ edgeTys id rest _
      (fun B hB => hfresh B (List.mem_cons_of_mem _ hB))]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      have hne : C.absId ≠ id := hfresh C List.mem_cons_self hcond.1.1 hcond.1.2
      cases ρ.getBack C.absId <;> simp [SemEnv.getBack_setBack, hne.symm]
    · rfl

private theorem ownAbsEntryNested_extract_getBack_local {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗ ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld, ⟨%hback, _⟩, _⟩
    ipureintro; simp [hback]
  · iintro ⟨_, %v_back, %hback, _⟩
    ipureintro; simp [hback]

private theorem extraOutsEval_perm_local (ctx : NestedResCtx GF) (prodId : AbsId)
    {xs ys : List (AbsId × (List DataVal → IProp GF))}
    (hp : xs.Perm ys) (vs : List DataVal) :
    extraOutsEval (GF := GF) ctx prodId xs vs ⊢ extraOutsEval ctx prodId ys vs := by
  induction hp with
  | nil => exact .rfl | cons _ _ ih => exact BI.sep_mono .rfl ih | swap _ _ _ => exact BI.sep_left_comm.mp | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extraInsEval_perm_local {ctx : NestedResCtx GF} (consId : AbsId)
    {xs ys : List (AbsId × (List DataVal → IProp GF))} (hp : xs.Perm ys)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) ctx consId xs inTable ⊢ extraInsEval ctx consId ys inTable := by
  induction hp with
  | nil => exact .rfl | cons _ _ ih => exact BI.sep_mono .rfl ih | swap _ _ _ => exact BI.sep_left_comm.mp | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extraShrEval_eq_foldr_local (xs : List (AbsId × IProp GF)) :
    extraShrEval (GF := GF) xs = (xs.map Prod.snd).foldr (fun P acc => iprop(P ∗ acc)) iprop(emp) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => dsimp only [extraShrEval] at ih ⊢; rw [List.map_cons, List.foldr_cons, ih]; rfl

private theorem extraShrEval_perm_snd_local {xs ys : List (AbsId × IProp GF)}
    (hp : (xs.map Prod.snd).Perm (ys.map Prod.snd)) :
    extraShrEval (GF := GF) xs ⊢ extraShrEval ys := by
  rw [extraShrEval_eq_foldr_local xs, extraShrEval_eq_foldr_local ys]
  generalize xs.map Prod.snd = l₁ at hp
  generalize ys.map Prod.snd = l₂ at hp
  induction hp with
  | nil => exact .rfl | cons _ _ ih => exact BI.sep_mono .rfl ih | swap _ _ _ => exact BI.sep_left_comm.mp | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem ownAbsEntryNested_perm_extra_local {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts₀ extraOuts₁ extraIn₀ extraIn₁ : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts₀ extraShrOuts₁ extraShrIn₀ extraShrIn₁ : List (AbsId × IProp GF)}
    (hp_out : extraOuts₀.Perm extraOuts₁) (hp_in : extraIn₀.Perm extraIn₁)
    (hp_shr_out : (extraShrOuts₀.map Prod.snd).Perm (extraShrOuts₁.map Prod.snd))
    (hp_shr_in : (extraShrIn₀.map Prod.snd).Perm (extraShrIn₁.map Prod.snd)) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts₀ extraIn₀ extraShrOuts₀ extraShrIn₀ ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts₁ extraIn₁ extraShrOuts₁ extraShrIn₁ := by
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨#Hag, %v_back, %hback, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    isplitl []; · iexact Hag
    iexists v_back
    ipureintro
    have hso : extraShrOuts₁ = [] := List.map_eq_nil_iff.mp ((heso ▸ hp_shr_out).nil_eq.symm)
    have hsi : extraShrIn₁ = [] := List.map_eq_nil_iff.mp ((hesi ▸ hp_shr_in).nil_eq.symm)
    exact ⟨hback, hq, hf, hwf, (heo ▸ hp_out).nil_eq.symm, (hei ▸ hp_in).nil_eq.symm, hso, hsi⟩
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hq, %hdisj_tbl, %hin⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback, hq, hdisj_tbl, fun p hp => hin p (hp_in.symm.subset hp)⟩
  iframe Hraw Hpsh Hpmut Hres
  irevert Hinter; dsimp only [InterpAbsNested]; iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend Hch HexShrIn
    ihave HexShrIn0 := (extraShrEval_perm_snd_local hp_shr_in.symm) $$ HexShrIn
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend Hch HexShrIn0 with
      ⟨%ls_out, %hout, Hshr_out, Hpso, Hpend_o, HremShr, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hout
    iframe Hshr_out Hpso Hpend_o HremShr
    iapply (extraShrEval_perm_snd_local hp_shr_out); iexact HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
    ihave HexIn0 := (extraInsEval_perm_local A.absId hp_in.symm _) $$ HexIn
    ihave HexShrIn0 := (extraShrEval_perm_snd_local hp_shr_in.symm) $$ HexShrIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn0 HexShrIn0 Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr,
        Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem HremShr Hshr_out Hpso
    isplitl [Hextra]
    · iapply (extraOutsEval_perm_local ctx A.absId hp_out); iexact Hextra
    · iapply (extraShrEval_perm_snd_local hp_shr_out); iexact HexShrOut

/-! ## Section 3: Main State-Level Soundness Theorem -/

private theorem nodup_map_merge (a_new a₀ a₁ : AbsId) :
    ∀ {l : List AbsId}, l.Nodup → ¬ (a₀ ∈ l ∧ a₁ ∈ l) →
      (a_new ≠ a₀ → a_new ≠ a₁ → a_new ∉ l) →
      ((l.map fun c => if c == a₀ then a_new else c).map fun c => if c == a₁ then a_new else c).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: xs, hnd, hnoBoth, hnotNew => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hnoBoth' : ¬ (a₀ ∈ xs ∧ a₁ ∈ xs) := fun ⟨h0, h1⟩ =>
      hnoBoth ⟨List.mem_cons_of_mem _ h0, List.mem_cons_of_mem _ h1⟩
    have hnotNew' : a_new ≠ a₀ → a_new ≠ a₁ → a_new ∉ xs := fun h0 h1 h =>
      hnotNew h0 h1 (List.mem_cons_of_mem _ h)
    have ih := nodup_map_merge a_new a₀ a₁ hnd_xs hnoBoth' hnotNew'
    rw [List.map_cons, List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
    rw [List.map_map] at hm
    obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp hm
    dsimp only [Function.comp_apply] at hu_eq
    by_cases hx0 : x = a₀
    · subst hx0
      have ha1_not : a₁ ∉ xs := fun h => hnoBoth ⟨List.mem_cons_self, List.mem_cons_of_mem _ h⟩
      have hu0 : u ≠ x := fun h => hx_not (h ▸ hu)
      have hu1 : u ≠ a₁ := fun h => ha1_not (h ▸ hu)
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hu0, beq_false_of_ne hu1, Bool.false_eq_true, ite_self] at hu_eq
      exact hnotNew' (fun h => hx_not (h ▸ hu_eq ▸ hu)) (fun h => ha1_not (h ▸ hu_eq ▸ hu)) (hu_eq ▸ hu)
    · by_cases hx1 : x = a₁
      · subst hx1
        have ha0_not : a₀ ∉ xs := fun h => hnoBoth ⟨List.mem_cons_of_mem _ h, List.mem_cons_self⟩
        have hu0 : u ≠ a₀ := fun h => ha0_not (h ▸ hu)
        have hu1 : u ≠ x := fun h => hx_not (h ▸ hu)
        simp only [beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          beq_false_of_ne hu0, beq_false_of_ne hu1] at hu_eq
        exact hnotNew' (fun h => ha0_not (h ▸ hu_eq ▸ hu)) (fun h => hx_not (h ▸ hu_eq ▸ hu)) (hu_eq ▸ hu)
      · have hxnew : x ≠ a_new := fun h => hnotNew (fun h0 => hx0 (h.trans h0)) (fun h1 => hx1 (h.trans h1)) (h ▸ List.mem_cons_self)
        simp only [beq_false_of_ne hx0, beq_false_of_ne hx1, Bool.false_eq_true, ↓reduceIte] at hu_eq
        by_cases hu0 : u = a₀
        · simp only [hu0, beq_self_eq_true, ↓reduceIte, ite_self] at hu_eq
          exact hxnew hu_eq.symm
        · by_cases hu1 : u = a₁
          · rw [beq_false_of_ne hu0] at hu_eq; simp only [Bool.false_eq_true, ↓reduceIte, hu1, beq_self_eq_true] at hu_eq
            exact hxnew hu_eq.symm
          · simp only [beq_false_of_ne hu0, beq_false_of_ne hu1, Bool.false_eq_true, ↓reduceIte] at hu_eq
            exact hx_not (hu_eq ▸ hu)

private theorem edgeOutTysFor_rewriteParent (a_new a₀ a₁ : AbsId) (hne : a₀ ≠ a₁)
    (C₀ : RegionAbs) (hnd : C₀.consumers.Nodup)
    (hnoBoth : ¬ (a₀ ∈ C₀.consumers ∧ a₁ ∈ C₀.consumers))
    (hnotNew : a_new ≠ a₀ → a_new ≠ a₁ → a_new ∉ C₀.consumers) :
    let B := (C₀.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
    ∀ cid, B.edgeOutTysFor cid =
      if cid == a_new then C₀.edgeOutTysFor a₀ ++ C₀.edgeOutTysFor a₁
      else if cid == a₀ || cid == a₁ then []
      else C₀.edgeOutTysFor cid := by
  intro B cid
  have hcons_B : B.consumers =
      ((C₀.consumers.map fun c => if c == a₀ then a_new else c).map fun c => if c == a₁ then a_new else c) := by
    dsimp only [B, LLBCSharp.RegionAbs.consumers, LLBCSharp.RegionAbs.rewriteWaitsOn]
    simp [List.map_map, Function.comp_apply]
  have hnd_B : B.consumers.Nodup := by
    rw [hcons_B]; exact nodup_map_merge a_new a₀ a₁ hnd hnoBoth hnotNew
  have hmem_map : ∀ {c tys}, (c, tys) ∈ C₀.edgeOutTys →
      ((if (if c == a₀ then a_new else c) == a₁ then a_new else if c == a₀ then a_new else c), tys) ∈ B.edgeOutTys :=
    fun hmem => by
      dsimp only [B, LLBCSharp.RegionAbs.rewriteWaitsOn]
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩
  by_cases hca : cid = a_new
  · rw [hca]; simp only [beq_self_eq_true, ↓reduceIte]
    by_cases h0 : a₀ ∈ C₀.consumers
    · have h1 : a₁ ∉ C₀.consumers := fun h => hnoBoth ⟨h0, h⟩
      rw [LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem h1, List.append_nil]
      obtain ⟨⟨c, tys⟩, hmem, hc⟩ := List.mem_map.mp h0
      dsimp only at hc; subst hc
      have hmemB := hmem_map hmem
      simp only [beq_self_eq_true, ↓reduceIte] at hmemB
      have hmemB' : (a_new, tys) ∈ B.edgeOutTys := by by_cases ha1 : (a_new == a₁) = true <;> simpa [ha1] using hmemB
      exact (LLBCSharp.RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hnd_B hmemB').trans
        (LLBCSharp.RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hnd hmem).symm
    · rw [LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem h0, List.nil_append]
      by_cases h1 : a₁ ∈ C₀.consumers
      · obtain ⟨⟨c, tys⟩, hmem, hc⟩ := List.mem_map.mp h1
        dsimp only at hc; subst hc
        have hmemB := hmem_map hmem
        simp only [beq_false_of_ne hne.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hmemB
        exact (LLBCSharp.RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hnd_B hmemB).trans
          (LLBCSharp.RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hnd hmem).symm
      · rw [LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem h1]
        refine LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem fun hm => ?_
        rw [hcons_B, List.map_map] at hm
        obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
        dsimp only [Function.comp_apply] at hce
        by_cases hc0 : c = a₀
        · exact h0 (hc0 ▸ hc)
        · by_cases hc1 : c = a₁
          · exact h1 (hc1 ▸ hc)
          · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hce
            exact hnotNew (fun h => hc0 (hce.trans h)) (fun h => hc1 (hce.trans h)) (hce ▸ hc)
  · simp only [beq_false_of_ne hca, Bool.false_eq_true, ↓reduceIte]
    by_cases h01 : cid = a₀ ∨ cid = a₁
    · have hbor : (cid == a₀ || cid == a₁) = true := by rcases h01 with rfl | rfl <;> simp
      simp only [hbor, ↓reduceIte]
      refine LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem fun hm => ?_
      rw [hcons_B, List.map_map] at hm
      obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      dsimp only [Function.comp_apply] at hce
      by_cases hc0 : c = a₀
      · simp only [hc0, beq_self_eq_true, ↓reduceIte, ite_self] at hce
        exact hca hce.symm
      · by_cases hc1 : c = a₁
        · rw [beq_false_of_ne hc0] at hce; simp only [Bool.false_eq_true, ↓reduceIte, hc1, beq_self_eq_true] at hce
          exact hca hce.symm
        · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hce
          rcases h01 with rfl | rfl
          · exact hc0 hce
          · exact hc1 hce
    · rw [not_or] at h01
      simp only [beq_false_of_ne h01.1, beq_false_of_ne h01.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hmem : cid ∈ C₀.consumers
      · obtain ⟨⟨c, tys⟩, hm, hc⟩ := List.mem_map.mp hmem
        dsimp only at hc; subst hc
        have hmemB := hmem_map hm
        simp only [beq_false_of_ne h01.1, beq_false_of_ne h01.2, Bool.false_eq_true, ↓reduceIte] at hmemB
        exact (LLBCSharp.RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hnd_B hmemB).trans
          (LLBCSharp.RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hnd hm).symm
      · rw [LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem hmem]
        refine LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem fun hm => ?_
        rw [hcons_B, List.map_map] at hm
        obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
        dsimp only [Function.comp_apply] at hce
        by_cases hc0 : c = a₀
        · simp only [hc0, beq_self_eq_true, ↓reduceIte] at hce
          have : a_new = cid := by by_cases ha1 : (a_new == a₁) = true <;> simpa [ha1] using hce
          exact hca this.symm
        · by_cases hc1 : c = a₁
          · rw [beq_false_of_ne hc0] at hce; simp only [Bool.false_eq_true, ↓reduceIte, hc1, beq_self_eq_true] at hce
            exact hca hce.symm
          · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hce
            exact hmem (hce ▸ hc)

/-- Stage 1b `StateRelITree.mergeParentChildWaits` soundness over `OwnStateNested`, producing
    `ctx' = mergeParentChildCtx ctx A₀ A₁ { A' with edgeOutTys := A₀.edgeOutTys }`
    and preserving `WaitsOnWF` and `PendingProjWF`. -/
theorem stateRel_mergeParentChildWaits_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBCSharp.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBCSharp.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A₀ A₁ A' : RegionAbs}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hu : Ω_l.UniqueLoanShr) (hulm : Ω_l.UniqueLoanMut) (hubm : Ω_l.UniqueBorrowMut)
    (hwf_wo : Ω_l.WaitsOnWF) (hwf_pp : Ω_l.PendingProjWF)
    (hnd_in : ∀ B ∈ Ω_l.abs, B.inSlotData.Nodup)
    (hnd_out : ∀ B ∈ Ω_l.abs, B.outSlotData.Nodup)
    (hnd_pendIn : ∀ B ∈ Ω_l.abs, B.pendingProjLoansData.Nodup)
    (hnd_pendOut : ∀ B ∈ Ω_l.abs, B.pendingProjBorrowsData.Nodup)
    (hdisjProjLoans : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn)
    (huniqW : A₀.waitsOn.Nodup)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hm : LLBCSharp.MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A'.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∉ A'.projs ∧
        LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A'.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn)
    (hnoReach₁₀ : Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A'.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A'.containsLoanMut ℓ = Bool.true) :
    let A := { A' with edgeOutTys := A₀.edgeOutTys }
    let Ω_r := (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
      A'.absId A₁.absId).pushAbs A)
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω_l ρ -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (LLBCSharp.synthesizeMergeParentChildITree Ω_l A₀ A₁ A k_r ρ) Φ ={M}=∗
      ∃ ctx' ρ' fracsAbsReq' fracsAbsOut',
        ⌜Ω_r.WaitsOnWF ∧ Ω_r.PendingProjWF ∧
          ρ'.vars = ρ.vars ∧ ctx' = mergeParentChildCtx ctx A₀ A₁ A⌝ ∗
        OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx' fracsEnv loanFracsEnv
          fracsAbsReq' fracsAbsOut' f_pool qTargets ls_pool L_ext S_ext Ω_r ρ' ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  intro A Ω_r
  let Ω₁ := Ω_l.removeAbs A₀.absId
  let Ω₂ := Ω₁.removeAbs A₁.absId
  let Ω_rw1 := Ω₂.rewriteWaitsOnAll A'.absId A₀.absId
  let Ω_rw := Ω_rw1.rewriteWaitsOnAll A'.absId A₁.absId
  let ctx' := mergeParentChildCtx ctx A₀ A₁ A
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem₁' : A₁ ∈ Ω₁.abs := List.mem_filter.mpr ⟨hmem₁, by simp [hne.symm]⟩
  have hno10 : A₀.absId ∉ A₁.waitsOn := not_mem_waitsOn_of_waitsReachable_false hA₁ hnoReach₁₀
  iintro Hst Hwp
  icases OwnStateNested.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, Hst⟩
  have hall : Ω_l.AllUniqueAbs := hnd
  have hchildTys : ∀ B ∈ Ω_l.abs, ∀ cid, ctx.edgeChildTys B.absId cid = B.edgeOutTysFor cid :=
    fun B hB => (hdag B hB).2.2.1
  have hwf_wo' := LLBCSharp.StateRelITree.mergeParentChildWaits_preserves_waitsOnWF
    hA₀ hA₁ hchild hm hfreshAbs hnoOtherWaiter₁ hwf_wo
  have hwf_pp' := LLBCSharp.StateRelITree.mergeParentChildWaits_preserves_pendingProjWF
    hA₀ hA₁ hnoPending₀ hnoPending₁ hm huniq₀ huniq₁ hnoOtherWaiter₁ hnoCancelBorrow hnoCancelLoan hwf_pp
  have hfreshΩ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → C.absId ≠ A'.absId :=
    fun C hC h0 h1 hCid =>
      hfreshAbs ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, by simp [h0]⟩, by simp [h1]⟩, hCid⟩
  have hnotA_mem : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A'.absId :=
    fun B hB w hw h0 h1 => by
      obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist B hB w hw
      exact hfreshΩ T hT h0 h1
  have hnotA₀_erase : A'.absId ∉ A₀.waitsOn.erase A₁.absId := fun h => by
    by_cases h0 : A'.absId = A₀.absId
    · exact hwf_wo.irrefl A₀ hmem₀ (h0 ▸ List.mem_of_mem_erase h)
    · by_cases h1 : A'.absId = A₁.absId
      · exact List.Nodup.not_mem_erase huniqW (h1 ▸ h)
      · exact hnotA_mem A₀ hmem₀ A'.absId (List.mem_of_mem_erase h) h0 h1 rfl
  have hnotA₁ : A'.absId ∉ A₁.waitsOn := fun h => by
    by_cases h0 : A'.absId = A₀.absId
    · exact hno10 (h0 ▸ h)
    · by_cases h1 : A'.absId = A₁.absId
      · exact hwf_wo.irrefl A₁ hmem₁ (h1 ▸ h)
      · exact hnotA_mem A₁ hmem₁ A'.absId h h0 h1 rfl
  have hnotA_inA : A.absId ∉ A.waitsOn := by
    intro h
    obtain ⟨hw_mem, _, _, _⟩ := hm.waitsOn_subset h
    exact hw_mem.elim hnotA₀_erase hnotA₁
  have hnd₁ : (Ω₁.abs.map LLBCSharp.RegionAbs.absId).Nodup := State.absIds_nodup_removeAbs hnd A₀.absId
  have hfreshA₂ : A'.absId ∉ Ω₂.abs.map LLBCSharp.RegionAbs.absId := fun hm_a => by
    rcases List.mem_map.mp hm_a with ⟨B, hB, hBid⟩
    exact hfreshAbs ⟨B, hB, hBid⟩
  have hfreshA_rw : A'.absId ∉ Ω_rw.abs.map LLBCSharp.RegionAbs.absId := by
    change A'.absId ∉ (Ω_rw1.rewriteWaitsOnAll A'.absId A₁.absId).abs.map LLBCSharp.RegionAbs.absId
    rw [absIds_rewriteWaitsOnAll_local, absIds_rewriteWaitsOnAll_local]
    exact hfreshA₂
  have hnd_rw : (Ω_rw.abs.map LLBCSharp.RegionAbs.absId).Nodup := by
    change ((Ω_rw1.rewriteWaitsOnAll A'.absId A₁.absId).abs.map LLBCSharp.RegionAbs.absId).Nodup
    rw [absIds_rewriteWaitsOnAll_local, absIds_rewriteWaitsOnAll_local]
    exact State.absIds_nodup_removeAbs hnd₁ A₁.absId
  have hnd_r : (Ω_r.abs.map LLBCSharp.RegionAbs.absId).Nodup := by
    change ((Ω_rw.abs ++ [A]).map LLBCSharp.RegionAbs.absId).Nodup
    rw [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hnd_rw, (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩),
      fun _ h₁ _ h₂ he => by
        simp only [List.mem_singleton] at h₂; subst h₂; subst he; exact hfreshA_rw h₁⟩
  have hcons_child : ctx.consumers A₁.absId = [A₀.absId] := by
    obtain ⟨hnd_c1, hmem_c1, _, _⟩ := hdag A₁ hmem₁
    have h0_mem : A₀.absId ∈ ctx.consumers A₁.absId :=
      (hmem_c1 A₀.absId).mpr ⟨A₀, hmem₀, rfl, hchild⟩
    have huniq_c1 : ∀ cid ∈ ctx.consumers A₁.absId, cid = A₀.absId := fun cid hcid => by
      obtain ⟨C, hC, rfl, hPw⟩ := (hmem_c1 cid).mp hcid
      if hne0 : C.absId = A₀.absId then exact hne0
      else exact absurd hPw (hnoOtherWaiter₁ C hC hne0 (fun he => hwf_wo.irrefl C hC (he ▸ hPw)))
    cases hc : ctx.consumers A₁.absId with
    | nil => rw [hc] at h0_mem; cases h0_mem
    | cons x xs =>
      rw [hc] at hnd_c1 huniq_c1
      have hx : x = A₀.absId := huniq_c1 x List.mem_cons_self
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          exfalso
          have hy := huniq_c1 y (List.mem_cons_of_mem _ List.mem_cons_self)
          exact (List.nodup_cons.mp hnd_c1).1 (hy ▸ hx ▸ List.mem_cons_self)
      rw [hx, hxs]
  have hcons₀ : ∀ pid ∈ A₀.waitsOn, pid ≠ A₁.absId →
      A₀.absId ∈ ctx.consumers pid ∧ ctx.edgeChildTys pid A₁.absId = [] := fun pid hpid hne1 => by
    obtain ⟨P, hP, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ pid hpid
    obtain ⟨_, hmem_P, hed_P, hcon_P⟩ := hdag P hP
    refine ⟨(hmem_P A₀.absId).mpr ⟨A₀, hmem₀, rfl, hpid⟩, ?_⟩
    rw [hed_P]
    refine LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem fun h1 => ?_
    rw [← hcon_P] at h1
    obtain ⟨C, hC, hCid, hPw⟩ := (hmem_P A₁.absId).mp h1
    have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ huniq₁ hC (beq_iff_eq.mpr hCid)
    subst hCA
    exact hdisjWaits P.absId hpid hne1 hPw
  have hcons₁ : ∀ pid ∈ A₁.waitsOn,
      A₀.absId ∉ ctx.consumers pid ∧ ctx.edgeChildTys pid A₀.absId = [] := fun pid hpid => by
    obtain ⟨P, hP, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ pid hpid
    obtain ⟨_, hmem_P, hed_P, hcon_P⟩ := hdag P hP
    have hnot0 : A₀.absId ∉ ctx.consumers P.absId := fun h0 => by
      obtain ⟨C, hC, hCid, hPw⟩ := (hmem_P A₀.absId).mp h0
      have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ huniq₀ hC (beq_iff_eq.mpr hCid)
      subst hCA
      exact hdisjWaits P.absId hPw (fun he => hwf_wo.irrefl A₁ hmem₁ (he ▸ hpid)) hpid
    refine ⟨hnot0, ?_⟩
    rw [hed_P]
    exact LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem (hcon_P ▸ hnot0)
  unfold OwnStateNested
  icases Hst with ⟨%edges, ⟨_, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hprod1 : ∀ e ∈ edges, e.prodId = A₁.absId → e.consId = A₀.absId := fun e he hp1 => by
    obtain ⟨_, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    exact Classical.byContradiction fun hc0 => by
      have hc1 : C.absId ≠ A₁.absId := fun he1 =>
        hwf_wo.irrefl C hC (by rw [he1, ← hp1]; exact hPw)
      exact hnoOtherWaiter₁ C hC (hCid ▸ hc0) hc1 (hp1 ▸ hPw)
  have hneA_prod : ∀ e ∈ edges, e.prodId ≠ A₀.absId → e.prodId ≠ A₁.absId → e.prodId ≠ A'.absId :=
    fun e he h0 h1 hp => by
      obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
      exact hfreshΩ P hP (hPid ▸ h0) (hPid ▸ h1) (hPid ▸ hp)
  have hneA_cons : ∀ e ∈ edges, e.consId ≠ A₀.absId → e.consId ≠ A₁.absId → e.consId ≠ A'.absId :=
    fun e he h0 h1 hc => by
      obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
      exact hfreshΩ C hC (hCid ▸ h0) (hCid ▸ h1) (hCid ▸ hc)
  have hno_out0 : ∀ e ∈ edges, e.prodId = A₀.absId → e.consId ≠ A₀.absId ∧ e.consId ≠ A₁.absId :=
    fun e he hp0 => by
      obtain ⟨_, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
      refine ⟨fun hc0 => hwf_wo.irrefl C hC (by rw [hCid, hc0, ← hp0]; exact hPw),
        fun hc1 => hno10 (by
          have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hC
            (beq_iff_eq.mpr (hCid.trans hc1))
          subst hCA; exact hp0 ▸ hPw)⟩
  have hno_in0 : ∀ e ∈ edges, e.consId = A₀.absId → e.prodId ≠ A₀.absId := fun e he hc0 hp0 => by
    obtain ⟨_, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    exact hwf_wo.irrefl C hC (by rw [hCid, hc0, ← hp0]; exact hPw)
  have hno_in1 : ∀ e ∈ edges, e.consId = A₁.absId → e.prodId ≠ A₀.absId ∧ e.prodId ≠ A₁.absId :=
    fun e he hc1 => by
      obtain ⟨_, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
      have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hC
        (beq_iff_eq.mpr (hCid.trans hc1))
      subst hCA
      exact ⟨fun hp0 => hno10 (hp0 ▸ hPw), fun hp1 => hwf_wo.irrefl C hC (hp1 ▸ hPw)⟩
  let edges' := edges.filterMap (remapParentEdge A.absId A₀.absId A₁.absId)
  icases (OwnAbsListNested.focus_abs_join hnd hmem₀).mp $$ Habs with ⟨HA₀, Habs₁⟩
  ihave Habs₁' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω₁.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs₁]
  · dsimp only [Ω₁, LLBCSharp.State.removeAbs]; iexact Habs₁
  icases (OwnAbsListNested.focus_abs_join hnd₁ hmem₁').mp $$ Habs₁' with ⟨HA₁, Hrest⟩
  icases OwnAbsEntryNested.extract_dom_join $$ HA₀ with ⟨HA₀, ⟨%hqdom₀, %hfdom₀⟩⟩
  icases OwnAbsEntryNested.extract_dom_join $$ HA₁ with ⟨HA₁, ⟨%hqdom₁, %hfdom₁⟩⟩
  icases ownAbsEntryNested_extract_getBack_local $$ HA₀ with ⟨HA₀, %hget₀_some⟩
  icases ownAbsEntryNested_extract_getBack_local $$ HA₁ with ⟨HA₁, %hget₁_some⟩
  cases hget₀ : ρ.getBack A₀.absId with
  | none => simp [hget₀] at hget₀_some
  | some vb₀ =>
  cases hget₁ : ρ.getBack A₁.absId with
  | none => simp [hget₁] at hget₁_some
  | some vb₁ =>
  irevert Hwp
  rw [synthesizeMergeParentChildITree_eq_core hm hnd hwf_wo hA₀ hA₁ hnotA₀_erase hnotA₁
    hnoOtherWaiter₁ hnotA_mem hchildTys hget₀ hget₁]
  iintro Hwp
  let back := mergeParentChildBackCore A₀ A₁ A ctx.edgeChildTys vb₀ vb₁
  let ρ' := remapParentWaitingBacksCore A.absId A₀.absId A₁.absId ctx.edgeChildTys Ω_l.abs (ρ.setBack A.absId back)
  have hρ_vars : ρ'.vars = ρ.vars := by
    have hloop : ∀ (xs : List RegionAbs) (σ_ρ : SemEnv Eff),
        (remapParentWaitingBacksCore A.absId A₀.absId A₁.absId ctx.edgeChildTys xs σ_ρ).vars = σ_ρ.vars := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons C rest ih =>
        intro σ_ρ; dsimp only [remapParentWaitingBacksCore]
        rw [ih]; split
        · cases σ_ρ.getBack C.absId <;> rfl
        · rfl
    exact (hloop Ω_l.abs (ρ.setBack A.absId back)).trans rfl
  have hgetA' : ρ'.getBack A.absId = some back := by
    dsimp only [ρ']
    rw [remapParentWaitingBacksCore_getBack_eq_of_fresh _ _ _ _ _ Ω_l.abs _ hfreshΩ, SemEnv.getBack_setBack]
    simp [A]
  have hrem₁ : ∀ C ∈ Ω₂.abs, C.absId ≠ A.absId ∧ C.absId ≠ A₀.absId ∧ C.absId ≠ A₁.absId ∧
      (∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A.absId) ∧
      (∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId) ∧
      C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup ∧
      A₁.absId ∉ C.waitsOn ∧
      ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId) ∧
      (A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = []) ∧
      (A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = []) ∧
      (∀ p ∈ edgesExtraOuts edges C.absId, p.1 ∈ ctx.consumers C.absId) ∧
      (∀ v_back, ρ.getBack C.absId = some v_back →
        if C.waitsOn.contains A₀.absId then
          let C_after := (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId
          ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₀.absId
            (C.allInSlotData ctx.edgeChildTys) (C_after.allInSlotData ctx'.edgeChildTys) v_back)
        else ρ'.getBack C.absId = some v_back) := fun C hC => by
    have hC_l := (List.mem_filter.mp (List.mem_filter.mp hC).1).1
    have hne₀ : C.absId ≠ A₀.absId := by simpa [bne_iff_ne] using (List.mem_filter.mp (List.mem_filter.mp hC).1).2
    have hne₁ : C.absId ≠ A₁.absId := by simpa [bne_iff_ne] using (List.mem_filter.mp hC).2
    have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne₀ hne₁
    have hno1 : A₁.absId ∉ C.waitsOn := hnoOtherWaiter₁ C hC_l hne₀ hne₁
    obtain ⟨_, hmem_C, hed_C, hcon_C⟩ := hdag C hC_l
    have hnotA_cons : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId :=
      fun c hc hc0 hc1 => by
        obtain ⟨D, hD, rfl, _⟩ := (hmem_C c).mp hc
        exact hfreshΩ D hD hc0 hc1
    have hnoBoth_cons : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId) :=
      fun ⟨hc0, hc1⟩ => by
        obtain ⟨D0, hD0, hD0id, hw0⟩ := (hmem_C A₀.absId).mp hc0
        obtain ⟨D1, hD1, hD1id, hw1⟩ := (hmem_C A₁.absId).mp hc1
        have h0eq := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ huniq₀ hD0 (beq_iff_eq.mpr hD0id)
        have h1eq := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ huniq₁ hD1 (beq_iff_eq.mpr hD1id)
        subst h0eq; subst h1eq
        exact hdisjWaits C.absId hw0 hne₁ hw1
    refine ⟨hneA, hne₀, hne₁,
      fun w hw hw0 => hnotA_mem C hC_l w hw hw0 (fun he => hno1 (he ▸ hw)),
      hnotA_cons, hnd_in C hC_l, hnd_pendIn C hC_l, hwf_wo.nodup C hC_l, hno1, hnoBoth_cons,
      fun hc0 => by
        have hc1 : A₁.absId ∉ C.consumers := fun h => hnoBoth_cons ⟨hc0, hcon_C ▸ h⟩
        rw [hed_C]; exact LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem hc1,
      fun hc1 => by
        have hc0 : A₀.absId ∉ C.consumers := fun h => hnoBoth_cons ⟨hcon_C ▸ h, hc1⟩
        rw [hed_C]; exact LLBCSharp.RegionAbs.edgeOutTysFor_eq_nil_of_not_mem hc0,
      fun p hp => by
        dsimp only [edgesExtraOuts] at hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        have hmem_f := List.mem_filter.mp he
        have he_prod : e.prodId = C.absId := by simpa [beq_iff_eq] using hmem_f.2
        obtain ⟨_, D, hD, hDid, hPw⟩ := hedges e hmem_f.1
        exact (hmem_C e.consId).mpr ⟨D, hD, hDid, he_prod ▸ hPw⟩,
      fun v_back hgb => ?_⟩
    dsimp only [ρ']
    rw [remapParentWaitingBacksCore_getBack_mem _ _ _ _ hnd hC_l hne₀ hne₁]
    rw [show (ρ.setBack A.absId back).getBack C.absId = some v_back from by rw [SemEnv.getBack_setBack]; simp [hneA, hgb]]
    cases hcw : C.waitsOn.contains A₀.absId
    · rfl
    · dsimp only
      have h_et_eq : ∀ pid,
          (if pid == A.absId then ctx.edgeChildTys A₀.absId C.absId
           else if C.absId == A.absId then ctx.edgeChildTys pid A₀.absId ++ ctx.edgeChildTys pid A₁.absId
           else ctx.edgeChildTys pid C.absId) =
          ctx'.edgeChildTys pid C.absId := fun pid => by
        dsimp only [ctx', mergeParentChildCtx]
        rw [beq_false_of_ne hneA, beq_false_of_ne hne₀, beq_false_of_ne hne₁]
        split <;> simp
      have h_allIn_eq :
          ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).allInSlotData
            (fun pid cid =>
              if pid == A.absId then ctx.edgeChildTys A₀.absId cid
              else if cid == A.absId then ctx.edgeChildTys pid A₀.absId ++ ctx.edgeChildTys pid A₁.absId
              else ctx.edgeChildTys pid cid) =
          ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).allInSlotData ctx'.edgeChildTys := by
        simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
        rw [show ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId).absId = C.absId from rfl]
        congr 2; exact List.map_congr_left fun pid _ => by rw [h_et_eq pid]
      simp only [↓reduceIte, Option.map_some]; rw [h_allIn_eq]
  have hdlm := abs_disj_loansMut_of_unique hulm hnd hmem₀ hmem₁ hne
  have hdbm := abs_disj_borrowsMut_of_unique hubm hnd hmem₀ hmem₁ hne
  have hnd_inA := mergeAbs_inSlotData_nodup hm (hnd_in A₀ hmem₀) (hnd_in A₁ hmem₁) hdlm hdisjProjLoans
  have hnd_outA := mergeAbs_outSlotData_nodup hm (hnd_out A₀ hmem₀) (hnd_out A₁ hmem₁) hdbm hdisjProjBorrows
  have hpend_eq := MergeAbs.pendingProj_eq_append hm
  have hnd_pendInA : A'.pendingProjLoansData.Nodup := by
    rw [hpend_eq.1]
    exact List.nodup_append.mpr ⟨hnd_pendIn A₀ hmem₀, hnd_pendIn A₁ hmem₁, fun _ hp _ _ => by
      obtain ⟨r, hr_mem, hr⟩ := List.mem_filterMap.mp hp
      cases r with
      | pendingProjLoans _ _ _ => exact absurd (hnoPending₀ _ hr_mem) (by simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans])
      | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr⟩
  have hnd_pendOutA : A'.pendingProjBorrowsData.Nodup := by
    rw [hpend_eq.2]
    exact List.nodup_append.mpr ⟨hnd_pendOut A₀ hmem₀, hnd_pendOut A₁ hmem₁, fun _ hp _ _ => by
      obtain ⟨r, hr_mem, hr⟩ := List.mem_filterMap.mp hp
      cases r with
      | pendingProjBorrows _ _ _ => exact absurd (hnoPending₀ _ hr_mem) (by simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjBorrows])
      | _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr⟩
  have hwaits_eq : A'.waitsOn = A₀.waitsOn.erase A₁.absId ++ A₁.waitsOn :=
    MergeAbs.waitsOn_eq_append hm (huniqW.erase A₁.absId) (hwf_wo.nodup A₁ hmem₁)
      (fun w hw => hdisjWaits w (List.mem_of_mem_erase hw) (fun he => List.Nodup.not_mem_erase huniqW (he ▸ hw)))
      (fun h => hwf_wo.irrefl A₀ hmem₀ (List.mem_of_mem_erase h)) (hwf_wo.irrefl A₁ hmem₁)
      hnotA₀_erase hnotA₁
  have hnd_wA : A'.waitsOn.Nodup := by
    rw [hwaits_eq]
    exact List.nodup_append.mpr ⟨huniqW.erase A₁.absId, hwf_wo.nodup A₁ hmem₁,
      fun w hw0 w' hw1 heq => hdisjWaits w (List.mem_of_mem_erase hw0)
        (fun he => List.Nodup.not_mem_erase huniqW (he ▸ hw0)) (heq ▸ hw1)⟩
  have hnd_allIn₀ := allInSlotData_nodup_of ctx.edgeChildTys (hnd_in A₀ hmem₀) (hnd_pendIn A₀ hmem₀) huniqW
  have hnd_allIn₁ := allInSlotData_nodup_of ctx.edgeChildTys (hnd_in A₁ hmem₁) (hnd_pendIn A₁ hmem₁) (hwf_wo.nodup A₁ hmem₁)
  have hnd_allInA := allInSlotData_nodup_of ctx'.edgeChildTys (A := A) hnd_inA hnd_pendInA hnd_wA
  have hnd_allOut₀ := allOutSlotData_nodup_of (hnd_out A₀ hmem₀) (hnd_pendOut A₀ hmem₀)
  have hnd_allOut₁ := allOutSlotData_nodup_of (hnd_out A₁ hmem₁) (hnd_pendOut A₁ hmem₁)
  have hnd_allOutA := allOutSlotData_nodup_of hnd_outA hnd_pendOutA
  have hnoUncanc' : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A'.containsLoanMut ℓ = Bool.false ∧ A'.containsBorrowMut ℓ = Bool.false := fun ℓ hlm0 hbm1 => by
    have hna_lm := hnoUncanc ℓ hlm0 hbm1
    refine ⟨hna_lm, ?_⟩
    have hndA : Ω_l.abs.Nodup :=
      List.Pairwise.of_map LLBCSharp.RegionAbs.absId (fun {_ _} h he => h (congrArg _ he)) hnd
    have hneA : A₀ ≠ A₁ := fun h => hne (congrArg LLBCSharp.RegionAbs.absId h)
    have hsum := list_sum_add_of_nodup (LLBCSharp.RegionAbs.countBorrowMut ℓ) hndA hmem₀ hmem₁ hneA
    have hamo := (hubm ℓ).2.2.1
    change (Ω_l.abs.map (LLBCSharp.RegionAbs.countBorrowMut ℓ)).sum ≤ 1 at hamo
    have hc1 := regionAbs_containsBorrowMut_pos hbm1
    have hc0_le : A₀.countBorrowMut ℓ = 0 := by omega
    have hbm0 : A₀.containsBorrowMut ℓ = Bool.false := by
      rw [Bool.eq_false_iff]; intro h; have := regionAbs_containsBorrowMut_pos h; omega
    have hc1_le : A₁.countBorrowMut ℓ ≤ 1 := by omega
    exact MergeAbs.containsBorrowMut_false_of_cancel hm hbm0 hc1_le hlm0 hna_lm
  have hback_rel : ∀ vb₀' vb₁' : BackClosure Eff,
      ρ.getBack A₀.absId = some vb₀' → ρ.getBack A₁.absId = some vb₁' →
      ρ'.getBack A'.absId = some (mergeParentChildBackCore A₀ A₁ A ctx.edgeChildTys vb₀' vb₁') :=
    fun vb₀' vb₁' h0 h1 => by
      rw [hget₀] at h0; cases h0
      rw [hget₁] at h1; cases h1
      exact hgetA'
  let rem₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ then none else fracsAbsOut A₁.absId ℓ
  let keep₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ then fracsAbsOut A₁.absId ℓ else none
  let fracsAbsReq' : AbsId → FracMap := fun a =>
    if a == A'.absId then FracMap.add (fun ℓ => optQpSub (fracsAbsReq A₀.absId ℓ) (rem₁ ℓ)) (fracsAbsReq A₁.absId)
    else fracsAbsReq a
  let fracsAbsOut' : AbsId → FracMap := fun a =>
    if a == A'.absId then FracMap.add (fracsAbsOut A₀.absId) keep₁ else fracsAbsOut a
  have hf1_split : ∀ ℓ, fracsAbsOut A₁.absId ℓ = optQpAdd (rem₁ ℓ) (keep₁ ℓ) := fun ℓ => by
    simp only [rem₁, keep₁]; split <;> simp
  have hrem₁_loanShr : ∀ ℓ, (rem₁ ℓ).isSome = Bool.true → A₀.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    simp only [rem₁] at hs; split at hs
    · simp at hs
    · rename_i hA
      rw [hfdom₁ ℓ] at hs
      exact MergeAbs.containsTopBorrowShrRes_cancel_imp_loanShr hm hs (Bool.eq_false_iff.mpr hA)
  have hrem₁_none : ∀ ℓ, A₀.containsLoanShr ℓ = Bool.false → rem₁ ℓ = none := fun ℓ h =>
    Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hrem₁_loanShr ℓ (by simpa using hs)] at h; cases h)
  have hqreq_none : ∀ {B : RegionAbs} {fr : FracMap},
      (∀ ℓ, (fr ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true) →
      ∀ ℓ, B.containsLoanShr ℓ = Bool.false → fr ℓ = none := fun hd ℓ h =>
    Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hd ℓ (by simpa using hs)] at h; cases h)
  have hfold_rw : ∀ fr : AbsId → FracMap, foldAbsFrac Ω_rw.abs fr = foldAbsFrac Ω₂.abs fr := fun fr => by
    dsimp only [Ω_rw, Ω_rw1, LLBCSharp.State.rewriteWaitsOnAll]
    induction Ω₂.abs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons, List.map_cons, foldAbsFrac]; dsimp only [List.foldr_cons]
      rw [show ((B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId).absId = B.absId from rfl]
      exact congrArg ((fr B.absId).add ·) ih
  have hfold_l : foldAbsFrac Ω_l.abs fracsAbsOut =
      FracMap.add (FracMap.add (fracsAbsOut A₀.absId) (fracsAbsOut A₁.absId)) (foldAbsFrac Ω₂.abs fracsAbsOut) := by
    have hf0 := foldAbsFrac_removeAbs fracsAbsOut hmem₀ hnd
    have hf1 := foldAbsFrac_removeAbs fracsAbsOut hmem₁' hnd₁
    dsimp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs] at hf0 hf1 ⊢
    rw [hf0, hf1, FracMap.add_assoc]
  have hfold_r : foldAbsFrac Ω_r.abs fracsAbsOut' =
      FracMap.add (foldAbsFrac Ω₂.abs fracsAbsOut) (FracMap.add (fracsAbsOut A₀.absId) keep₁) := by
    change foldAbsFrac (Ω_rw.abs ++ [A]) fracsAbsOut' = _
    rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
    have hcon : foldAbsFrac Ω_rw.abs fracsAbsOut' = foldAbsFrac Ω_rw.abs fracsAbsOut := by
      apply foldAbsFrac_congr; intro B hB
      have hneB : B.absId ≠ A'.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
      simp [fracsAbsOut', hneB]
    rw [hcon, hfold_rw]; simp [fracsAbsOut', A]
  have hFt : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsAbsOut)) ℓ =
      optQpAdd (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsAbsOut')) ℓ)
        (rem₁ ℓ) := by
    intro ℓ
    have henv_r : Ω_r.env = Ω_l.env := rfl
    simp only [FracMap.add_apply, henv_r]
    rw [congrFun hfold_l ℓ, congrFun hfold_r ℓ, FracMap.add_apply, FracMap.add_apply,
      FracMap.add_apply, hf1_split ℓ]
    have harr : ∀ a b c d e f2 : Option ShrFrac,
        optQpAdd a (optQpAdd b (optQpAdd (optQpAdd c (optQpAdd d e)) f2)) =
        optQpAdd (optQpAdd a (optQpAdd b (optQpAdd f2 (optQpAdd c e)))) d := fun a b c d e f2 => by
      have h_inner : optQpAdd (optQpAdd c (optQpAdd d e)) f2 =
          optQpAdd (optQpAdd f2 (optQpAdd c e)) d := by
        rw [optQpAdd_comm _ f2]
        have hc : optQpAdd c (optQpAdd d e) = optQpAdd (optQpAdd c e) d := by
          rw [optQpAdd_assoc, optQpAdd_comm d e, ← optQpAdd_assoc]
        rw [hc, ← optQpAdd_assoc]
      have h_outer := congrArg (fun x => optQpAdd a (optQpAdd b x)) h_inner
      exact h_outer.trans (by rw [← optQpAdd_assoc b _ d, ← optQpAdd_assoc a _ d])
    exact harr _ _ _ _ _ _
  have hmemR : ∀ {B}, B ∈ Ω_r.abs ↔ (B ∈ Ω_rw.abs ∨ B = A) := fun {B} => by
    change B ∈ Ω_rw.abs ++ [A] ↔ _; simp only [List.mem_append, List.mem_singleton]
  have hmem_rw : ∀ {B}, B ∈ Ω_rw.abs ↔
      ∃ C ∈ Ω₂.abs, B = (C.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId := fun {B} => by
    simp only [Ω_rw, Ω_rw1, LLBCSharp.State.rewriteWaitsOnAll, List.mem_map]
    constructor
    · rintro ⟨B1, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨C, hC, rfl⟩
    · rintro ⟨C, hC, rfl⟩; exact ⟨C.rewriteWaitsOn A'.absId A₀.absId, ⟨C, hC, rfl⟩, rfl⟩
  have hmem₂ : ∀ {B}, B ∈ Ω₂.abs ↔ (B ∈ Ω_l.abs ∧ B.absId ≠ A₀.absId ∧ B.absId ≠ A₁.absId) := fun {B} => by
    simp only [Ω₂, Ω₁, LLBCSharp.State.removeAbs, List.mem_filter, bne_iff_ne]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  have hedges' : HandoffEdgesWF Ω_r edges' := by
    intro e' he'
    obtain ⟨e, he, hrem⟩ := List.mem_filterMap.mp he'
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    by_cases hp1 : e.prodId = A₁.absId
    · simp [remapParentEdge, hp1] at hrem
    · have hp1b : (e.prodId == A₁.absId) = Bool.false := beq_false_of_ne hp1
      simp only [remapParentEdge, hp1b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrem
      subst hrem
      refine ⟨?_, ?_⟩
      · by_cases hp0 : e.prodId = A₀.absId
        · simp only [beq_iff_eq.mpr hp0, ↓reduceIte]
          exact ⟨A, hmemR.mpr (.inr rfl), rfl⟩
        · have hP2 : P ∈ Ω₂.abs := hmem₂.mpr ⟨hP, hPid ▸ hp0, hPid ▸ hp1⟩
          simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(P.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨P, hP2, rfl⟩)), hPid⟩
      · by_cases hc0 : e.consId = A₀.absId
        · simp only [beq_iff_eq.mpr hc0, Bool.true_or, ↓reduceIte]
          refine ⟨A, hmemR.mpr (.inr rfl), rfl, ?_⟩
          have hp0 := hno_in0 e he hc0
          simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
          change e.prodId ∈ A'.waitsOn
          rw [hwaits_eq, List.mem_append]
          have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hC
            (beq_iff_eq.mpr (hCid.trans hc0))
          subst hCA
          exact .inl ((List.mem_erase_of_ne hp1).mpr hPw)
        · by_cases hc1 : e.consId = A₁.absId
          · simp only [beq_false_of_ne hc0, beq_iff_eq.mpr hc1, Bool.false_or, ↓reduceIte]
            refine ⟨A, hmemR.mpr (.inr rfl), rfl, ?_⟩
            have hp01 := hno_in1 e he hc1
            simp only [beq_false_of_ne hp01.1, Bool.false_eq_true, ↓reduceIte]
            change e.prodId ∈ A'.waitsOn
            rw [hwaits_eq, List.mem_append]
            have hCA := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hC
              (beq_iff_eq.mpr (hCid.trans hc1))
            subst hCA
            exact .inr hPw
          · have hc_f : (e.consId == A₀.absId || e.consId == A₁.absId) = Bool.false := by
              simp [beq_false_of_ne hc0, beq_false_of_ne hc1]
            have hC2 : C ∈ Ω₂.abs := hmem₂.mpr ⟨hC, hCid ▸ hc0, hCid ▸ hc1⟩
            refine ⟨(C.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
              hmemR.mpr (.inl (hmem_rw.mpr ⟨C, hC2, rfl⟩)), by simp [hc_f, hCid], ?_⟩
            dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn]
            refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e.prodId, hPw, rfl⟩, ?_⟩
            by_cases hp0 : e.prodId = A₀.absId <;> simp [hp0, hp1, A]
  have hfind_st : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_mergeParentChildWaits hall hu hA₀ hA₁ hne hm ℓ
  have hcl_imp : ∀ ℓ, Ω_r.containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · rcases hmemR.mp hB with hB_rw | rfl
      · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
        exact .inr ⟨C, (hmem₂.mp hC2).1, hc⟩
      · rcases MergeAbs.containsLoanShr_imp hm hc with h0 | h1
        · exact .inr ⟨A₀, hmem₀, h0⟩
        · exact .inr ⟨A₁, hmem₁, h1⟩
  have hclm_imp : ∀ ℓ, Ω_r.containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · rcases hmemR.mp hB with hB_rw | rfl
      · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
        exact .inr ⟨C, (hmem₂.mp hC2).1, hc⟩
      · rcases MergeAbs.containsLoanMut_imp hm hc with h0 | h1
        · exact .inr ⟨A₀, hmem₀, h0⟩
        · exact .inr ⟨A₁, hmem₁, h1⟩
  have hcbr_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ¬ Ω_l.containsLoanShr ℓ → Ω_r.containsBorrowShrRes ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩) hns
    · exact .inl h
    · by_cases h0 : B.absId = A₀.absId
      · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB (beq_iff_eq.mpr h0)] at hc
        exact .inr ⟨A, hmemR.mpr (.inr rfl), MergeAbs.containsBorrowShrRes_left hm hc⟩
      · by_cases h1 : B.absId = A₁.absId
        · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB (beq_iff_eq.mpr h1)] at hc
          have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
            Bool.eq_false_iff.mpr fun hls0 => hns (.inr ⟨A₀, hmem₀, hls0⟩)
          exact .inr ⟨A, hmemR.mpr (.inr rfl),
            MergeAbs.containsBorrowShrRes_left_or_right_of_no_loanShr hm hnls₀ hc⟩
        · exact .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨B, hmem₂.mpr ⟨hB, h0, h1⟩, rfl⟩)), hc⟩
  have hcl_pin : ∀ ℓ, Ω_l.containsLoan ℓ → ¬ Ω_l.containsLoanShr ℓ → ¬ Ω_l.containsLoanMut ℓ →
      Ω_r.containsLoan ℓ := by
    rintro ℓ (h | ⟨B, hB, hc⟩) hns hnm
    · exact .inl h
    · have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hns (.inr ⟨A₀, hmem₀, h⟩)
      have hnlm₀ : A₀.containsLoanMut ℓ = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hnm (.inr ⟨A₀, hmem₀, h⟩)
      have hbor : B.containsBorrowShrRes ℓ = Bool.true ∨ B.containsBorrowMut ℓ = Bool.true ∨
          B.containsProjsLoan ℓ = Bool.true := by
        simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, Bool.or_eq_true] at hc
        rcases hc with hv | hk
        · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hv
          rcases LLBCSharp.Val.containsLoan_iff_four.mp hcw with h1 | h2 | h3 | h4
          · exact absurd (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h1⟩⟩) hns
          · exact .inl (List.any_eq_true.mpr ⟨w, hw, h2⟩)
          · exact absurd (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h3⟩⟩) hnm
          · exact .inr (.inl (List.any_eq_true.mpr ⟨w, hw, h4⟩))
        · exact .inr (.inr hk)
      have hA_loan : ∀ {ℓ'},
          (A.containsBorrowShrRes ℓ' = Bool.true ∨ A.containsBorrowMut ℓ' = Bool.true ∨
            A.containsProjsLoan ℓ' = Bool.true) → A.containsLoan ℓ' = Bool.true := by
        intro ℓ' h_any
        simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, Bool.or_eq_true]
        rcases h_any with h_bsr | h_bm | h_kp
        · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp h_bsr
          exact .inl (List.any_eq_true.mpr ⟨w, hw, LLBCSharp.Val.containsLoan_iff_four.mpr (.inr (.inl hcw))⟩)
        · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp h_bm
          exact .inl (List.any_eq_true.mpr ⟨w, hw, LLBCSharp.Val.containsLoan_iff_four.mpr (.inr (.inr (.inr hcw)))⟩)
        · exact .inr h_kp
      by_cases h0 : B.absId = A₀.absId
      · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB (beq_iff_eq.mpr h0)] at hbor
        refine .inr ⟨A, hmemR.mpr (.inr rfl), hA_loan ?_⟩
        rcases hbor with h2 | h4 | h5
        · exact .inl (MergeAbs.containsBorrowShrRes_left hm h2)
        · exact .inr (.inl (MergeAbs.containsBorrowMut_left_or_right hm hnlm₀ (.inl h4)))
        · exact .inr (.inr (MergeAbs.containsProjsLoan_of hm (.inl h5)))
      · by_cases h1 : B.absId = A₁.absId
        · rw [LLBCSharp.eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB (beq_iff_eq.mpr h1)] at hbor
          refine .inr ⟨A, hmemR.mpr (.inr rfl), hA_loan ?_⟩
          rcases hbor with h2 | h4 | h5
          · exact .inl (MergeAbs.containsBorrowShrRes_left_or_right_of_no_loanShr hm hnls₀ h2)
          · exact .inr (.inl (MergeAbs.containsBorrowMut_left_or_right hm hnlm₀ (.inr h4)))
          · exact .inr (.inr (MergeAbs.containsProjsLoan_of hm (.inr h5)))
        · exact .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            hmemR.mpr (.inl (hmem_rw.mpr ⟨B, hmem₂.mpr ⟨hB, h0, h1⟩, rfl⟩)), hc⟩
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    have hfm : ∀ {B : RegionAbs} {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup → B ∈ xs →
        (xs.flatMap fun C => C.vals.flatMap valAllSymBs).Perm
          (B.vals.flatMap valAllSymBs ++ ((xs.filter (·.absId != B.absId)).flatMap fun C => C.vals.flatMap valAllSymBs)) := by
      intro B xs hnd_x hB_x
      induction xs with
      | nil => cases hB_x
      | cons C cs ih =>
        obtain ⟨hC_not, hnd_cs⟩ := List.nodup_cons.mp hnd_x
        rcases List.mem_cons.mp hB_x with rfl | hB_cs
        · have hf : cs.filter (·.absId != B.absId) = cs :=
            List.filter_eq_self.mpr fun D hD => bne_iff_ne.mpr fun h => hC_not (h ▸ List.mem_map_of_mem hD)
          rw [List.filter_cons, bne_self_eq_false]; simp [hf]
        · have hneCB : C.absId ≠ B.absId := fun h => hC_not (h ▸ List.mem_map_of_mem hB_cs)
          rw [List.filter_cons]; simp only [bne_iff_ne.mpr hneCB, ↓reduceIte, List.flatMap_cons]
          exact ((ih hnd_cs hB_cs).append_left _).trans (List.perm_append_comm_assoc _ _ _)
    have hp0 := hfm hnd hmem₀
    have hp1 := hfm hnd₁ hmem₁'
    have hrw_fm : (Ω_rw.abs.flatMap fun B => B.vals.flatMap valAllSymBs) =
        (Ω₂.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
      dsimp only [Ω_rw, Ω_rw1, LLBCSharp.State.rewriteWaitsOnAll]; simp [List.flatMap_map]
    have habs_perm : (Ω_r.abs.flatMap fun B => B.vals.flatMap valAllSymBs).Perm
        (Ω_l.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
      change ((Ω_rw.abs ++ [A]).flatMap fun B => B.vals.flatMap valAllSymBs).Perm _
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hrw_fm]
      refine (List.perm_append_comm.trans ?_).trans hp0.symm
      exact ((MergeAbs.vals_symBs_perm' hm).append_right _).trans
        (by rw [List.append_assoc]; exact hp1.symm.append_left _)
    exact habs_perm.append_left _
  have hproj_some' : ∀ B ∈ Ω_r.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧
        (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hnp
    rcases hmemR.mp hB with hB_rw | rfl
    · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
      exact hproj_some C (hmem₂.mp hC2).1 p hp hnp
    · rcases MergeAbs.projs_mem hm hp with hp0 | hp1
      · exact hproj_some A₀ hmem₀ p hp0 hnp
      · exact hproj_some A₁ hmem₁ p hp1 hnp
  have hno_out₁ : ∀ p ∈ edgesExtraOuts edges A₁.absId, p.1 = A₀.absId := fun p hp => by
    dsimp only [edgesExtraOuts] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hf := List.mem_filter.mp he
    exact hprod1 e hf.1 (by simpa [beq_iff_eq] using hf.2)
  have hexIn₀_match := edgesExtraIns_match_child hprod1
  have hexShrIn₀_match := edgesExtraShrIns_match_child hprod1
  ihave HA_raw : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx' (fracsAbsReq' A.absId) (fracsAbsOut' A.absId) A
      (edgesExtraOuts edges A₀.absId)
      ((edgesExtraIns edges A₀.absId).filter (fun p => p.1 != A₁.absId) ++ edgesExtraIns edges A₁.absId)
      (edgesExtraShrOuts edges A₀.absId)
      ((edgesExtraShrIns edges A₀.absId).filter (fun p => p.1 != A₁.absId) ++ edgesExtraShrIns edges A₁.absId) $$ [HA₀ HA₁]
  · simp only [fracsAbsReq', fracsAbsOut', A, beq_self_eq_true, ↓reduceIte]
    dsimp only [rem₁, keep₁, ctx', A]
    iapply (OwnAbsEntryNested.mergeParentChildWaits
      (q₀ := fracsAbsReq A₀.absId) (f₀ := fracsAbsOut A₀.absId)
      (q₁ := fracsAbsReq A₁.absId) (f₁ := fracsAbsOut A₁.absId)
      hchild huniqW hnoPending₀ hnoPending₁ hm
      hcons_child hcons₀ hcons₁ (hwf_wo.irrefl A₀ hmem₀) (hwf_wo.irrefl A₁ hmem₁)
      hnotA₀_erase hnotA₁ hdisjWaits (hwf_wo.nodup A₁ hmem₁)
      hnd_allIn₀ hnd_allIn₁ hnd_allInA hnd_allOut₀ hnd_allOut₁ hnd_allOutA
      hnoUncanc' hnoUncancProj hdbm hdisjProjBorrows huniqProjCancel
      hno_out₁ hexIn₀_match hexShrIn₀_match hback_rel)
    isplitl [HA₀]
    · iexact HA₀
    · iexact HA₁
  have hp_out_A : (edgesExtraOuts edges A₀.absId).Perm (edgesExtraOuts edges' A.absId) := by
    rw [edgesExtraOuts_remapParentEdge_new A.absId A₀.absId A₁.absId hne hneA_prod hno_out0]
  have hp_in_A : ((edgesExtraIns edges A₀.absId).filter (fun p => p.1 != A₁.absId) ++
      edgesExtraIns edges A₁.absId).Perm (edgesExtraIns edges' A.absId) :=
    (edgesExtraIns_remapParentEdge_new A.absId A₀.absId A₁.absId hne hneA_cons hno_in0 hno_in1).symm
  have hp_shr_out_A : ((edgesExtraShrOuts edges A₀.absId).map Prod.snd).Perm
      ((edgesExtraShrOuts edges' A.absId).map Prod.snd) := by
    rw [edgesExtraShrOuts_remapParentEdge_new A.absId A₀.absId A₁.absId hne hneA_prod hno_out0]
  have hp_shr_in_A : (((edgesExtraShrIns edges A₀.absId).filter (fun p => p.1 != A₁.absId) ++
      edgesExtraShrIns edges A₁.absId).map Prod.snd).Perm ((edgesExtraShrIns edges' A.absId).map Prod.snd) :=
    (edgesExtraShrIns_remapParentEdge_new A.absId A₀.absId A₁.absId hne hneA_cons hno_in0 hno_in1).map _
  ihave HA : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx' (fracsAbsReq' A.absId) (fracsAbsOut' A.absId) A
      (edgesExtraOuts edges' A.absId) (edgesExtraIns edges' A.absId)
      (edgesExtraShrOuts edges' A.absId) (edgesExtraShrIns edges' A.absId) $$ [HA_raw]
  · iapply (ownAbsEntryNested_perm_extra_local hp_out_A hp_in_A hp_shr_out_A hp_shr_in_A); iexact HA_raw
  ihave Hrest_rw : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
      (edgesExtraOuts edges') (edgesExtraIns edges') (edgesExtraShrOuts edges') (edgesExtraShrIns edges') $$ [Hrest]
  · have hrest_out : ∀ B ∈ Ω_rw.abs, (fun cid => (edgesExtraOuts edges cid).map (remapParentExtraOut A.absId A₀.absId A₁.absId)) B.absId =
        edgesExtraOuts edges' B.absId := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB; have hm2 := hmem₂.mp hC2
      have heq_fn : remapParentExtraOut A.absId A₀.absId A₁.absId =
          (fun p : AbsId × (List DataVal → IProp GF) =>
            (if p.1 == A₀.absId || p.1 == A₁.absId then A.absId else p.1, p.2)) := by
        funext p; dsimp only [remapParentExtraOut]; split <;> rfl
      rw [heq_fn]
      exact (edgesExtraOuts_remapParentEdge_other A.absId A₀.absId A₁.absId C.absId
        (hfreshΩ C hm2.1 hm2.2.1 hm2.2.2) hm2.2.1 hm2.2.2 edges).symm
    have hrest_in : ∀ B ∈ Ω_rw.abs, (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) B.absId =
        edgesExtraIns edges' B.absId := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB; have hm2 := hmem₂.mp hC2
      exact (edgesExtraIns_remapParentEdge_other A.absId A₀.absId A₁.absId C.absId (hfreshΩ C hm2.1 hm2.2.1 hm2.2.2) hm2.2.1 hm2.2.2
        (fun e he hc hp1 => hm2.2.1 (hc.symm.trans (hprod1 e he hp1)))).symm
    have hrest_shr_out : ∀ B ∈ Ω_rw.abs, (edgesExtraShrOuts edges B.absId).map Prod.snd =
        (edgesExtraShrOuts edges' B.absId).map Prod.snd := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB; have hm2 := hmem₂.mp hC2
      exact (edgesExtraShrOuts_remapParentEdge_other_snd A.absId A₀.absId A₁.absId C.absId
        (hfreshΩ C hm2.1 hm2.2.1 hm2.2.2) hm2.2.1 hm2.2.2 edges).symm
    have hrest_shr_in : ∀ B ∈ Ω_rw.abs, (edgesExtraShrIns edges B.absId).map Prod.snd =
        (edgesExtraShrIns edges' B.absId).map Prod.snd := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB; have hm2 := hmem₂.mp hC2
      exact (edgesExtraShrIns_remapParentEdge_other_snd A.absId A₀.absId A₁.absId C.absId
        (hfreshΩ C hm2.1 hm2.2.1 hm2.2.2) hm2.2.1 hm2.2.2
        (fun e he hc hp1 => hm2.2.1 (hc.symm.trans (hprod1 e he hp1)))).symm
    ihave Hrest0 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω₂.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest]
    · dsimp only [Ω₂, LLBCSharp.State.removeAbs]; iexact Hrest
    ihave Hrest1 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq fracsAbsOut Ω_rw.abs
        (fun cid => (edgesExtraOuts edges cid).map (remapParentExtraOut A.absId A₀.absId A₁.absId))
        (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId))
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest0]
    · have hlist : Ω_rw.abs = Ω₂.abs.map (fun C =>
          (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId) := by
        dsimp only [Ω_rw, Ω_rw1, LLBCSharp.State.rewriteWaitsOnAll]
        rw [List.map_map]; rfl
      rw [hlist]
      iapply (OwnAbsListNested.remapParentWaitingBacksCore hne hresLoan_indep hrem₁); iexact Hrest0
    ihave Hrest2 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
        (fun cid => (edgesExtraOuts edges cid).map (remapParentExtraOut A.absId A₀.absId A₁.absId))
        (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId))
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Hrest1]
    · iapply (OwnAbsListNested.congr_fracs_join (q₀ := fracsAbsReq) (q₁ := fracsAbsReq') (f₀ := fracsAbsOut) (f₁ := fracsAbsOut') (abs := Ω_rw.abs)
        (fun B hB => by
          have hneB : B.absId ≠ A'.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
          simp [fracsAbsReq']; exact fun he => absurd he hneB)
        (fun B hB => by
          have hneB : B.absId ≠ A'.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
          simp [fracsAbsOut']; exact fun he => absurd he hneB))
      iexact Hrest1
    dsimp only [OwnAbsListNested]
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ B => OwnAbsEntryNested γt M L S S_sym ρ' ctx'
        (fracsAbsReq' B.absId) (fracsAbsOut' B.absId) B
        ((fun cid => (edgesExtraOuts edges cid).map (remapParentExtraOut A.absId A₀.absId A₁.absId)) B.absId)
        ((fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) B.absId)
        (edgesExtraShrOuts edges B.absId) (edgesExtraShrIns edges B.absId)) fun {_ B} hk => ?_)
    · have hBm := List.mem_of_getElem? hk
      exact ownAbsEntryNested_perm_extra_local
        (List.Perm.of_eq (hrest_out B hBm)) (List.Perm.of_eq (hrest_in B hBm))
        (List.Perm.of_eq (hrest_shr_out B hBm)) (List.Perm.of_eq (hrest_shr_in B hBm))
    · iexact Hrest2
  imodintro; iexists ctx', ρ', fracsAbsReq', fracsAbsOut'
  isplitl []; · ipureintro; exact ⟨hwf_wo', hwf_pp', hρ_vars, rfl⟩
  isplitr [Hwp]
  · iexists edges'; isplitl []
    · ipureintro
      refine ⟨⟨hnd_r, hsb_perm.nodup_iff.mpr hsb_nd, (fun σ hm_s => hsb_some σ (hsb_perm.mem_iff.mp hm_s)), hproj_some',
        hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hedges'⟩
      · intro ℓ ⟨id, v, hget, hcls⟩
        have hcn : rem₁ ℓ = none := hrem₁_none ℓ (Bool.eq_false_iff.mpr fun h0 =>
          (hu ℓ).2.2.2 ⟨⟨id, v, hget, val_containsLoanShr_pos hcls⟩, abs_containsLoanShr_pos hmem₀ h0⟩)
        have h00 := hshr_e ℓ ⟨id, v, hget, hcls⟩; rw [hFt ℓ, hcn, optQpAdd_none_right] at h00; exact h00
      · intro ℓ B hB hc
        rcases hmemR.mp hB with hB_rw | rfl
        · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw
          have hneA : C.absId ≠ A'.absId := fun he => hfreshA₂ (he ▸ List.mem_map_of_mem hC2)
          have hC_l := (hmem₂.mp hC2).1; have hneC0 : A₀.absId ≠ C.absId := (hmem₂.mp hC2).2.1.symm
          change C.containsLoanShr ℓ = Bool.true at hc
          simp only [fracsAbsReq', LLBCSharp.RegionAbs.rewriteWaitsOn, beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
          have hcn : rem₁ ℓ = none := hrem₁_none ℓ (Bool.eq_false_iff.mpr fun h0 => by
            have hfc := abs_containsLoanShr_disj hu hnd hmem₀ hC_l hneC0 h0; rw [hfc] at hc; cases hc)
          have h00 := hshr_a ℓ C hC_l hc; rw [hFt ℓ, hcn, optQpAdd_none_right] at h00; exact h00
        · simp only [fracsAbsReq', A, beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
          rcases MergeAbs.containsLoanShr_imp hm hc with h0 | h1
          · have h1n := abs_containsLoanShr_disj hu hnd hmem₀ hmem₁ hne h0
            rw [hqreq_none hqdom₁ ℓ h1n, optQpAdd_none_right]
            have h00 := hshr_a ℓ A₀ hmem₀ h0; rw [hFt ℓ] at h00; exact optQpLe_optQpSub h00
          · have h0n := abs_containsLoanShr_disj hu hnd hmem₁ hmem₀ hne.symm h1
            have hcn : rem₁ ℓ = none := hrem₁_none ℓ h0n
            rw [hqreq_none hqdom₀ ℓ h0n, hcn, optQpSub_none_left, optQpAdd_none_left]
            have h11 := hshr_a ℓ A₁ hmem₁ h1; rw [hFt ℓ, hcn, optQpAdd_none_right] at h11; exact h11
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        have hcn : rem₁ ℓ = none := hrem₁_none ℓ (Bool.eq_false_iff.mpr fun h => hnoc (.inr ⟨A₀, hmem₀, h⟩))
        refine ⟨hcbr_imp ℓ hbor hnoc, fun hc => hnoc (hcl_imp ℓ hc), ?_⟩
        rw [hFt ℓ, hcn, optQpAdd_none_right] at hft; exact hft
      · intro ℓ hs; apply hS ℓ; rw [hFt ℓ]
        cases hft' : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsAbsOut')) ℓ with
        | none => simp only [FracMap.add_apply] at hs hft'; rw [hft'] at hs; simp at hs
        | some _ => cases rem₁ ℓ <;> simp [optQpAdd]
      · intro ℓ v_shr hf; obtain ⟨u_pl, hv_s, hSℓ, hns, hmv⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf)
        exact ⟨u_pl, hv_s, hSℓ, hns, hmv.congr_env fun σ _ => by rw [hρ_vars]⟩
      · exact (hagree.congr_env (fun σ _ => by rw [hρ_vars])).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)
      · intro ℓ ℓ_pl hLe; obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨hcl_pin ℓ hcl hnshr hnmut, fun hc => hnshr (hcl_imp ℓ hc), fun hc => hnmut (hclm_imp ℓ hc), hLeq⟩
      · exact hS_ext
      · intro P hP
        rcases hmemR.mp hP with hP_rw | rfl
        · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hP_rw; have hm2 := hmem₂.mp hC2
          have hneA : C.absId ≠ A.absId := hfreshΩ C hm2.1 hm2.2.1 hm2.2.2
          obtain ⟨hnd_C, hmem_C, hed_C, hcon_C⟩ := hdag C hm2.1
          have hnotNew : A.absId ≠ A₀.absId → A.absId ≠ A₁.absId → A.absId ∉ C.consumers := fun h0 h1 hc => by
            rw [← hcon_C] at hc
            obtain ⟨D, hD, hDid, _⟩ := (hmem_C A.absId).mp hc
            exact hfreshΩ D hD (hDid ▸ h0) (hDid ▸ h1) hDid
          have hnoBoth_C : ¬ (A₀.absId ∈ C.consumers ∧ A₁.absId ∈ C.consumers) := fun ⟨hc0, hc1⟩ => by
            rw [← hcon_C] at hc0 hc1
            obtain ⟨D0, hD0, hD0id, hw0⟩ := (hmem_C A₀.absId).mp hc0
            obtain ⟨D1, hD1, hD1id, hw1⟩ := (hmem_C A₁.absId).mp hc1
            have h0eq := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ huniq₀ hD0 (beq_iff_eq.mpr hD0id)
            have h1eq := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ huniq₁ hD1 (beq_iff_eq.mpr hD1id)
            subst h0eq; subst h1eq
            exact hdisjWaits C.absId hw0 hm2.2.2 hw1
          have hcons_rw : ctx'.consumers C.absId =
              ((ctx.consumers C.absId).map fun cid => if cid == A₀.absId then A.absId else cid).map
                fun cid => if cid == A₁.absId then A.absId else cid := by
            dsimp only [ctx', mergeParentChildCtx]; simp [beq_false_of_ne hneA]
          have hcons_C_rw : ((C.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId).consumers =
              ctx'.consumers C.absId := by
            rw [hcons_rw, hcon_C]
            dsimp only [LLBCSharp.RegionAbs.consumers, LLBCSharp.RegionAbs.rewriteWaitsOn]
            simp [List.map_map, Function.comp_apply, A]
          have hC_id : ((C.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId).absId = C.absId := rfl
          refine ⟨?_, ?_, ?_, by rw [hC_id, hcons_C_rw]⟩
          · rw [hC_id, hcons_rw, hcon_C]
            exact nodup_map_merge A.absId A₀.absId A₁.absId (hcon_C ▸ hnd_C) hnoBoth_C hnotNew
          · intro cid; rw [hC_id]; constructor
            · intro hcid
              rw [hcons_rw, List.map_map] at hcid
              obtain ⟨c, hc, hce⟩ := List.mem_map.mp hcid
              dsimp only [Function.comp_apply] at hce
              obtain ⟨D, hD, hDid, hPw⟩ := (hmem_C c).mp hc
              by_cases hc0 : c = A₀.absId
              · have hD0 := LLBCSharp.eq_of_find?_of_countP_le_one hA₀ huniq₀ hD (beq_iff_eq.mpr (hDid.trans hc0))
                subst hD0
                have hce' : cid = A.absId := by
                  simp only [hc0, beq_self_eq_true, ↓reduceIte] at hce
                  by_cases ha1 : (A.absId == A₁.absId) = true <;> simpa [ha1] using hce.symm
                exact ⟨A, hmemR.mpr (.inr rfl), hce'.symm, by
                  change C.absId ∈ A'.waitsOn; rw [hwaits_eq, List.mem_append]
                  exact .inl ((List.mem_erase_of_ne hm2.2.2).mpr hPw)⟩
              · by_cases hc1 : c = A₁.absId
                · have hce' : A.absId = cid := by
                    rw [beq_false_of_ne hc0] at hce
                    simp only [Bool.false_eq_true, ↓reduceIte, hc1, beq_self_eq_true] at hce
                    exact hce
                  have hD1 := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ huniq₁ hD (beq_iff_eq.mpr (hDid.trans hc1))
                  subst hD1
                  exact ⟨A, hmemR.mpr (.inr rfl), hce', by
                    change C.absId ∈ A'.waitsOn; rw [hwaits_eq, List.mem_append]; exact .inr hPw⟩
                · simp only [beq_false_of_ne hc0, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hce
                  have hD2 : D ∈ Ω₂.abs := hmem₂.mpr ⟨hD, hDid ▸ hc0, hDid ▸ hc1⟩
                  refine ⟨(D.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
                    hmemR.mpr (.inl (hmem_rw.mpr ⟨D, hD2, rfl⟩)), hce ▸ hDid, ?_⟩
                  dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn]
                  refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨C.absId, hPw, rfl⟩, ?_⟩
                  simp [beq_false_of_ne hm2.2.1, beq_false_of_ne hm2.2.2]
            · rintro ⟨D, hD, hDid, hPw⟩
              rcases hmemR.mp hD with hD_rw | rfl
              · obtain ⟨D₀, hD2, rfl⟩ := hmem_rw.mp hD_rw
                have hmD2 := hmem₂.mp hD2
                dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn] at hPw
                obtain ⟨u, hu, hw_eq⟩ := List.mem_map.mp hPw
                obtain ⟨w, hw, hwu⟩ := List.mem_map.mp hu
                have hw_orig : w = C.absId := by
                  by_cases hw0 : w = A₀.absId
                  · subst hw0; simp only [beq_self_eq_true, ↓reduceIte] at hwu
                    subst hwu
                    have : A'.absId = C.absId := by
                      by_cases ha1 : (A'.absId == A₁.absId) = true <;> simpa [ha1] using hw_eq
                    exact absurd this.symm hneA
                  · by_cases hw1 : w = A₁.absId
                    · exact absurd (hw1 ▸ hw) (hnoOtherWaiter₁ D₀ hmD2.1 hmD2.2.1 hmD2.2.2)
                    · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte] at hwu
                      rw [← hwu] at hw_eq
                      simp only [beq_false_of_ne hw1, Bool.false_eq_true, ↓reduceIte] at hw_eq
                      exact hw_eq
                have hc_mem : D₀.absId ∈ ctx.consumers C.absId :=
                  (hmem_C D₀.absId).mpr ⟨D₀, hmD2.1, rfl, hw_orig ▸ hw⟩
                rw [hcons_rw, List.map_map]
                refine List.mem_map.mpr ⟨D₀.absId, hc_mem, ?_⟩
                change _ = cid
                rw [← hDid]
                simp [hmD2.2.1, hmD2.2.2]
              · rw [← hDid]; change A.absId ∈ ctx'.consumers C.absId
                have hCw : C.absId ∈ A₀.waitsOn ∨ C.absId ∈ A₁.waitsOn := by
                  change C.absId ∈ A'.waitsOn at hPw
                  rw [hwaits_eq, List.mem_append] at hPw
                  exact hPw.elim (fun h => .inl (List.mem_of_mem_erase h)) .inr
                rcases hCw with hc0 | hc1
                · have hc_mem : A₀.absId ∈ ctx.consumers C.absId := (hmem_C A₀.absId).mpr ⟨A₀, hmem₀, rfl, hc0⟩
                  rw [hcons_rw, List.map_map]
                  refine List.mem_map.mpr ⟨A₀.absId, hc_mem, ?_⟩
                  dsimp only [Function.comp_apply]; simp only [beq_self_eq_true, ↓reduceIte]
                  by_cases ha1 : (A.absId == A₁.absId) = true <;> simp [ha1]
                · have hc_mem : A₁.absId ∈ ctx.consumers C.absId := (hmem_C A₁.absId).mpr ⟨A₁, hmem₁, rfl, hc1⟩
                  rw [hcons_rw, List.map_map]
                  refine List.mem_map.mpr ⟨A₁.absId, hc_mem, ?_⟩
                  dsimp only [Function.comp_apply]
                  simp [beq_false_of_ne hne.symm]
          · intro cid
            change ctx'.edgeChildTys C.absId cid = _
            rw [edgeOutTysFor_rewriteParent A.absId A₀.absId A₁.absId hne C (hcon_C ▸ hnd_C) hnoBoth_C hnotNew cid]
            dsimp only [ctx', mergeParentChildCtx]
            rw [beq_false_of_ne hneA, ← hed_C A₀.absId, ← hed_C A₁.absId, ← hed_C cid]
            simp only [Bool.false_eq_true, ↓reduceIte]
        · obtain ⟨hnd_0, hmem_0, hed_0, hcon_0⟩ := hdag A₀ hmem₀
          have hcons_A : ctx'.consumers A.absId = ctx.consumers A₀.absId := by
            dsimp only [ctx', mergeParentChildCtx]; simp
          refine ⟨hcons_A ▸ hnd_0, ?_, ?_, by rw [hcons_A, hcon_0]; rfl⟩
          · intro cid; constructor
            · intro hcid
              rw [hcons_A] at hcid
              obtain ⟨C₀, hC₀, hCid, hPw⟩ := (hmem_0 cid).mp hcid
              have hne0 : C₀.absId ≠ A₀.absId := fun he => hwf_wo.irrefl C₀ hC₀ (he ▸ hPw)
              have hne1 : C₀.absId ≠ A₁.absId := fun he => by
                have hC1 := LLBCSharp.eq_of_find?_of_countP_le_one hA₁ huniq₁ hC₀ (beq_iff_eq.mpr he)
                exact hno10 (hC1 ▸ hPw)
              have hC2 : C₀ ∈ Ω₂.abs := hmem₂.mpr ⟨hC₀, hne0, hne1⟩
              refine ⟨(C₀.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
                hmemR.mpr (.inl (hmem_rw.mpr ⟨C₀, hC2, rfl⟩)), hCid, ?_⟩
              dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn]
              refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨A₀.absId, hPw, rfl⟩, ?_⟩
              simp [A]
            · rintro ⟨C, hC, hCid, hPw⟩
              rcases hmemR.mp hC with hC_rw | rfl
              · obtain ⟨C₀, hC2, rfl⟩ := hmem_rw.mp hC_rw
                have hm2 := hmem₂.mp hC2
                dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn] at hPw
                obtain ⟨u, hu, hw_eq⟩ := List.mem_map.mp hPw
                obtain ⟨w, hw, hwu⟩ := List.mem_map.mp hu
                have hw0 : w = A₀.absId := by
                  if hne0 : w = A₀.absId then exact hne0
                  else
                    have hne1 : w ≠ A₁.absId := fun he => hnoOtherWaiter₁ C₀ hm2.1 hm2.2.1 hm2.2.2 (he ▸ hw)
                    have hneA : w ≠ A'.absId := hnotA_mem C₀ hm2.1 w hw hne0 hne1
                    simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte] at hwu
                    rw [← hwu] at hw_eq
                    simp only [beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte] at hw_eq
                    exact absurd hw_eq hneA
                rw [hcons_A]; exact (hmem_0 cid).mpr ⟨C₀, hm2.1, hCid, hw0 ▸ hw⟩
              · exact absurd hPw hnotA_inA
          · intro cid
            dsimp only [ctx', mergeParentChildCtx]; simp only [beq_self_eq_true, ↓reduceIte]
            exact hed_0 cid
    · isplitl [Henv]
      · dsimp only [Ω_r, LLBCSharp.State.pushAbs, LLBCSharp.State.rewriteWaitsOnAll,
          LLBCSharp.State.removeAbs]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => by rw [hρ_vars]) fun σ _ => by rw [hρ_vars]
      isplitl [Hrest_rw HA]
      · dsimp only [Ω_r, LLBCSharp.State.pushAbs]
        iapply (OwnAbsListNested.pushAbs_join Ω_rw.abs A).mpr
        isplitl [Hrest_rw]
        · iexact Hrest_rw
        · iexact HA
      isplitl [Hpool]; · iexact Hpool
      · iapply (symRawShrBagOf_perm (hsb_perm.symm)).mp; iexact Hsb
  · iexact Hwp

end MergeParentChildSound

end LeanDev.LLBCSharp.IrisWP

