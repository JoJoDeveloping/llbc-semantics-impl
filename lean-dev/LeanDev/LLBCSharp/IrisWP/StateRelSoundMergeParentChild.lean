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

private theorem allInSlotData_nodup_of (childTys : AbsId → List DataTy) {A : RegionAbs}
    (h_in : A.inSlotData.Nodup) (h_ppl : A.pendingProjLoansData.Nodup) (h_w : A.waitsOn.Nodup) :
    (A.allInSlotData childTys).Nodup := by
  dsimp only [LLBCSharp.RegionAbs.allInSlotData]
  exact List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨h_in, h_ppl, fun _ hp1 _ hp2 heq => pendingProjLoansData_not_inSlotData A (heq ▸ hp2) hp1⟩,
      nodup_childOutSlotData childTys h_w, fun _ hp1 _ hp2 heq => childOutSlotData_not_pre childTys A (heq ▸ hp2) hp1⟩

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
      pred := e.pred }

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
    {Ω_l : State} {a_new a₀ a₁ : AbsId} {ct_ctx : AbsId → List DataTy}
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup) (hwf_wo : Ω_l.WaitsOnWF)
    (hct : ∀ B ∈ Ω_l.abs, ct_ctx B.absId = B.childOutTys) (hct0 : Ω_l.childTysOf a₀ = ct_ctx a₀)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ a₀ → C.absId ≠ a₁ → a₁ ∉ C.waitsOn)
    (hnotA : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ a₀ → w ≠ a₁ → w ≠ a_new) :
    ∀ (xs : List RegionAbs) (ρ : SemEnv E), (∀ C ∈ xs, C ∈ Ω_l.abs) →
      LLBCSharp.remapParentWaitingBacks a_new a₀ a₁ Ω_l.childTysOf xs ρ =
        remapParentWaitingBacksCore a_new a₀ a₁ ct_ctx xs ρ
  | [], _, _ => rfl
  | C :: rest, ρ, hxs => by
    have hC := hxs C List.mem_cons_self
    dsimp only [LLBCSharp.remapParentWaitingBacks, remapParentWaitingBacksCore]
    have hρ_eq :
        (if (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = true then
          match ρ.getBack C.absId with
          | some backC => ρ.setBack C.absId (remapMergedChildOutBack a_new a₀ a₀ 0 (C.allInSlotData Ω_l.childTysOf)
              ((C.rewriteWaitsOn a_new a₀).allInSlotData (fun id => if id == a_new then Ω_l.childTysOf a₀ else Ω_l.childTysOf id)) backC)
          | none => ρ
        else ρ) =
        (if (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = true then
          match ρ.getBack C.absId with
          | some backC => ρ.setBack C.absId (remapMergedChildOutBackCore a_new a₀ a₀ 0 (C.allInSlotData ct_ctx)
              ((C.rewriteWaitsOn a_new a₀).allInSlotData (fun id => if id == a_new then ct_ctx a₀ else ct_ctx id)) backC)
          | none => ρ
        else ρ) := by
      by_cases hcond : (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = true
      · simp only [hcond, ↓reduceIte]
        have hc_parts := by simpa [Bool.and_eq_true, bne_iff_ne] using hcond
        have hno1 : a₁ ∉ C.waitsOn := hnoOtherWaiter₁ C hC hc_parts.1.1 hc_parts.1.2
        have hcongr : ∀ {ct₀ ct₁ : AbsId → List DataTy} {B : RegionAbs},
            (∀ w ∈ B.waitsOn, ct₀ w = ct₁ w) → B.allInSlotData ct₀ = B.allInSlotData ct₁ := fun {ct₀ ct₁ B} h => by
          simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
          congr 2; exact List.map_congr_left fun w hw => by rw [h w hw]
        have hall_C : C.allInSlotData Ω_l.childTysOf = C.allInSlotData ct_ctx := hcongr fun w hw => by
          obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist C hC w hw
          dsimp only [LLBCSharp.State.childTysOf, LLBCSharp.State.findAbs?]
          rw [findAbs?_eq_some_of_mem_nodup hnd hT, hct T hT]
        have hall_Ca : (C.rewriteWaitsOn a_new a₀).allInSlotData (fun id => if id == a_new then Ω_l.childTysOf a₀ else Ω_l.childTysOf id) =
            (C.rewriteWaitsOn a_new a₀).allInSlotData (fun id => if id == a_new then ct_ctx a₀ else ct_ctx id) :=
          hcongr fun w' hw' => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
            by_cases h0 : w = a₀
            · simp only [h0, beq_self_eq_true, ↓reduceIte, hct0]
            · have hneA := hnotA C hC w hw h0 (fun he => hno1 (he ▸ hw))
              simp only [beq_false_of_ne h0, beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist C hC w hw
              dsimp only [LLBCSharp.State.childTysOf, LLBCSharp.State.findAbs?]
              rw [findAbs?_eq_some_of_mem_nodup hnd hT, hct T hT]
        rw [hall_C, hall_Ca]; rfl
      · have hcond' : ¬((C.absId ≠ a₀ ∧ C.absId ≠ a₁) ∧ a₀ ∈ C.waitsOn) := by
          simpa [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] using hcond
        simp [hcond']
    exact Eq.trans (congrArg (LLBCSharp.remapParentWaitingBacks a_new a₀ a₁ Ω_l.childTysOf rest) hρ_eq)
      (remapParentWaitingBacks_congr_core hnd hwf_wo hct hct0 hnoOtherWaiter₁ hnotA rest _
        fun B hB => hxs B (List.mem_cons_of_mem _ hB))

private theorem synthesizeMergeParentChildITree_eq_core
    {E : LeanDev.ITree.Effect} {R : Type} {Ω_l : State} {A₀ A₁ A : RegionAbs} {ct_ctx : AbsId → List DataTy}
    {k : ContITree E R} {ρ : SemEnv E} {vb₀ vb₁ : BackClosure E}
    (hm : LLBCSharp.MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A)
    (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup) (hwf_wo : Ω_l.WaitsOnWF)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hnotA₀_erase : A.absId ∉ A₀.waitsOn.erase A₁.absId) (hnotA₁ : A.absId ∉ A₁.waitsOn)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hnotA : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId)
    (hct : ∀ B ∈ Ω_l.abs, ct_ctx B.absId = B.childOutTys)
    (h0 : ρ.getBack A₀.absId = some vb₀) (h1 : ρ.getBack A₁.absId = some vb₁) :
    LLBCSharp.synthesizeMergeParentChildITree Ω_l A₀ A₁ { A with childOutTys := A₀.childOutTys } k ρ =
      k (remapParentWaitingBacksCore A.absId A₀.absId A₁.absId ct_ctx Ω_l.abs
        (ρ.setBack A.absId (mergeParentChildBackCore A₀ A₁ { A with childOutTys := A₀.childOutTys } ct_ctx vb₀ vb₁))) := by
  have hmem₀ := List.mem_of_find?_eq_some hA₀; have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hct_of : ∀ B ∈ Ω_l.abs, Ω_l.childTysOf B.absId = ct_ctx B.absId := fun B hB => by
    dsimp only [LLBCSharp.State.childTysOf, LLBCSharp.State.findAbs?]
    rw [findAbs?_eq_some_of_mem_nodup hnd hB, hct B hB]
  have hcongr : ∀ {ct₀ ct₁ : AbsId → List DataTy} {B : RegionAbs},
      (∀ w ∈ B.waitsOn, ct₀ w = ct₁ w) → B.allInSlotData ct₀ = B.allInSlotData ct₁ := fun {ct₀ ct₁ B} h => by
    simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
    congr 2; exact List.map_congr_left fun w hw => by rw [h w hw]
  have hall₀ := hcongr fun w hw => by obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ w hw; exact hct_of T hT
  have hall₁ := hcongr fun w hw => by obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ w hw; exact hct_of T hT
  let A' := { A with childOutTys := A₀.childOutTys }
  have hallA : A'.allInSlotData (fun id => if id == A'.absId then A₀.childOutTys else Ω_l.childTysOf id) =
      A'.allInSlotData (fun id => if id == A'.absId then A₀.childOutTys else ct_ctx id) :=
    hcongr fun w hw => by
      obtain ⟨hw_mem, _, _, _⟩ := hm.waitsOn_subset hw
      rcases hw_mem with hw0 | hw1
      · have hneA : w ≠ A'.absId := fun he => hnotA₀_erase (he ▸ hw0)
        simp only [beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₀ hmem₀ w (List.mem_of_mem_erase hw0); exact hct_of T hT
      · have hneA : w ≠ A'.absId := fun he => hnotA₁ (he ▸ hw1)
        simp only [beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨T, hT, rfl⟩ := hwf_wo.targets_exist A₁ hmem₁ w hw1; exact hct_of T hT
  dsimp only [LLBCSharp.synthesizeMergeParentChildITree]; rw [h1, h0]; dsimp only
  have hback_eq :
      (fun allIns : List DataVal =>
        let inTable := (A'.allInSlotData (fun id => if id == A'.absId then A₀.childOutTys else Ω_l.childTysOf id)).zip allIns
        LeanDev.ITree.ITree.bind (vb₁ ((A₁.allInSlotData Ω_l.childTysOf).map (lookupSlotDataVal inTable))) fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let argsFor₀ := (A₀.allInSlotData Ω_l.childTysOf).map (lookupSlotDataVal
            (cancelProjOutTable A₀ A₁ outTable₁ ++ A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length) ++
              ((Ω_l.childTysOf A₁.absId).mapIdx fun idx dty => (.childOut A₁.absId idx, dty)).zip
                (allOuts₁.drop A₁.allOutSlotData.length) ++ inTable))
          LeanDev.ITree.ITree.bind (vb₀ argsFor₀) fun allOuts₀ =>
            .ret (A'.allOutSlotData.map (lookupSlotDataVal (A₀.allOutSlotData.zip (allOuts₀.take A₀.allOutSlotData.length) ++ outTable₁)) ++
              allOuts₀.drop A₀.allOutSlotData.length)) =
      mergeParentChildBackCore A₀ A₁ A' ct_ctx vb₀ vb₁ := by
    funext allIns; dsimp only [mergeParentChildBackCore]
    rw [hallA, hall₁, hct_of A₁ hmem₁, hall₀, ← hct A₀ hmem₀]; rfl
  rw [hback_eq]
  exact congrArg k (remapParentWaitingBacks_congr_core hnd hwf_wo hct (hct_of A₀ hmem₀) hnoOtherWaiter₁ hnotA Ω_l.abs _ fun _ h => h)

private theorem countP_filter_removeOne_le {xs : List RegionAbs}
    {A : RegionAbs} (hmem : A ∈ xs) (p : RegionAbs → Bool) :
    (xs.filter (·.absId != A.absId)).countP p + (p A).toNat ≤ xs.countP p := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    have hfilt_le : ∀ ys : List RegionAbs, (ys.filter (·.absId != A.absId)).countP p ≤ ys.countP p := fun ys => by
      induction ys with
      | nil => simp
      | cons y ys' ihy => by_cases hy : y.absId != A.absId <;> by_cases hpy : p y <;> simp [hy, hpy] <;> omega
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · by_cases hp : p A <;> simp [hp] <;> have := hfilt_le rest <;> omega
    · have ih' := ih hmem'
      by_cases hx : x.absId != A.absId <;> by_cases hpx : p x <;> simp [hx, hpx] <;> omega

private theorem countP_rewriteParent_other
    (Ω_l : State) (A₀ A₁ A' C₀ : RegionAbs) (hne : A₀.absId ≠ A₁.absId)
    (hmem₀ : A₀ ∈ Ω_l.abs) (hmem₁ : A₁ ∈ Ω_l.abs)
    (hne0 : C₀.absId ≠ A₀.absId) (hne1 : C₀.absId ≠ A₁.absId) (hneA : C₀.absId ≠ A'.absId)
    (hwaits_eq : A'.waitsOn = A₀.waitsOn.erase A₁.absId ++ A₁.waitsOn)
    (hcnt : ((Ω_l.removeAbs C₀.absId).abs.countP fun D => D.waitsOn.contains C₀.absId) ≤ 1) :
    let Ω₂ := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
    let Ω_r := (Ω₂.rewriteWaitsOnAll A'.absId A₀.absId).pushAbs { A' with childOutTys := A₀.childOutTys }
    ((Ω_r.removeAbs (C₀.rewriteWaitsOn A'.absId A₀.absId).absId).abs.countP
      fun D => D.waitsOn.contains (C₀.rewriteWaitsOn A'.absId A₀.absId).absId) ≤ 1 := by
  intro Ω₂ Ω_r; let A := { A' with childOutTys := A₀.childOutTys }
  let p : RegionAbs → Bool := fun D => D.waitsOn.contains C₀.absId
  have hrw_id : (C₀.rewriteWaitsOn A'.absId A₀.absId).absId = C₀.absId := rfl
  rw [hrw_id]
  have hrw_p : ∀ D : RegionAbs, p (D.rewriteWaitsOn A'.absId A₀.absId) = p D := fun D => Bool.eq_iff_iff.mpr (by
    simp only [p, List.contains_iff_mem, LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      by_cases hw0 : w = A₀.absId
      · simp [hw0, hneA.symm] at hw_eq
      · simp [hw0] at hw_eq; exact hw_eq ▸ hw
    · intro hw; exact ⟨C₀.absId, hw, by simp [beq_false_of_ne hne0]⟩)
  have hcount_split : ((Ω_r.removeAbs C₀.absId).abs.countP p) =
      ((Ω₂.abs.filter (·.absId != C₀.absId)).countP p) + (p A).toNat := by
    change (((Ω₂.rewriteWaitsOnAll A'.absId A₀.absId).abs ++ [A]).filter (·.absId != C₀.absId)).countP p = _
    rw [List.filter_append, List.countP_append,
      show ([A].filter (·.absId != C₀.absId)) = [A] from by simp [A, hneA.symm],
      List.countP_cons, List.countP_nil, Nat.zero_add,
      show (if p A = true then 1 else 0) = (p A).toNat from by cases p A <;> rfl]
    congr 1; dsimp only [LLBCSharp.State.rewriteWaitsOnAll]
    rw [List.filter_map, List.countP_map]; exact List.countP_congr fun D _ => by simp only [Function.comp_def, hrw_p]
  have hpA : (p A).toNat ≤ (p A₀).toNat + (p A₁).toNat := by
    have hmem_eq : p A = ((A₀.waitsOn.erase A₁.absId).contains C₀.absId || p A₁) := Bool.eq_iff_iff.mpr
      (by simp only [p, A, List.contains_iff_mem, hwaits_eq, List.mem_append, Bool.or_eq_true])
    have hp_er : (A₀.waitsOn.erase A₁.absId).contains C₀.absId = p A₀ := Bool.eq_iff_iff.mpr
      (by simp only [p, List.contains_iff_mem]; exact ⟨List.mem_of_mem_erase, (List.mem_erase_of_ne hne1).mpr⟩)
    rw [hmem_eq, hp_er]; cases p A₀ <;> cases p A₁ <;> simp
  let xs := (Ω_l.removeAbs C₀.absId).abs
  have hle_xs : xs.countP p ≤ 1 := hcnt
  have hstep1 := countP_filter_removeOne_le (A := A₁) (xs := xs.filter (·.absId != A₀.absId))
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hmem₁, bne_iff_ne.mpr hne1.symm⟩, bne_iff_ne.mpr hne.symm⟩) p
  have hstep0 := countP_filter_removeOne_le (A := A₀) (xs := xs) (List.mem_filter.mpr ⟨hmem₀, bne_iff_ne.mpr hne0.symm⟩) p
  have hcomm : (xs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId) = Ω₂.abs.filter (·.absId != C₀.absId) := by
    dsimp only [xs, Ω₂, LLBCSharp.State.removeAbs]
    rw [List.filter_filter, List.filter_filter, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun D _ => by cases (D.absId != A₀.absId) <;> cases (D.absId != A₁.absId) <;> cases (D.absId != C₀.absId) <;> rfl
  rw [hcount_split, ← hcomm]; omega

private theorem countP_rewriteParent_merged
    (Ω_l : State) (A₀ A₁ A' : RegionAbs) (hne : A₀.absId ≠ A₁.absId) (hmem₁ : A₁ ∈ Ω_l.abs)
    (hnotA_mem : ∀ B ∈ Ω_l.abs, ∀ w ∈ B.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A'.absId)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hfreshA_rw : A'.absId ∉ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).abs.map LLBCSharp.RegionAbs.absId)
    (hcnt₀ : ((Ω_l.removeAbs A₀.absId).abs.countP fun D => D.waitsOn.contains A₀.absId) ≤ 1) :
    let Ω₂ := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
    let Ω_r := (Ω₂.rewriteWaitsOnAll A'.absId A₀.absId).pushAbs { A' with childOutTys := A₀.childOutTys }
    ((Ω_r.removeAbs A'.absId).abs.countP fun C => C.waitsOn.contains A'.absId) ≤ 1 := by
  intro Ω₂ Ω_r; let A := { A' with childOutTys := A₀.childOutTys }
  let Ω_rw := Ω₂.rewriteWaitsOnAll A'.absId A₀.absId
  have hfilt_eq : ((Ω_r.removeAbs A'.absId).abs.countP fun C => C.waitsOn.contains A'.absId) =
      Ω₂.abs.countP (fun C => C.waitsOn.contains A₀.absId) := by
    change ((Ω_rw.abs ++ [A]).filter (·.absId != A'.absId)).countP _ = _
    rw [List.filter_append, List.countP_append, show ([A].filter (·.absId != A'.absId)) = [] from by simp [A],
      List.countP_nil, Nat.add_zero,
      List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr fun he => hfreshA_rw (List.mem_map.mpr ⟨B, hB, he⟩)]
    dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]; rw [List.countP_map]
    refine List.countP_congr fun C hC => ?_
    have hC_l := (List.mem_filter.mp (List.mem_filter.mp hC).1).1
    have hne0 : C.absId ≠ A₀.absId := by simpa [bne_iff_ne] using (List.mem_filter.mp (List.mem_filter.mp hC).1).2
    have hne1 : C.absId ≠ A₁.absId := by simpa [bne_iff_ne] using (List.mem_filter.mp hC).2
    simp only [Function.comp_def, List.contains_iff_mem, LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      by_cases hw0 : w = A₀.absId
      · exact hw0 ▸ hw
      · simp [hw0] at hw_eq; exact absurd hw_eq (hnotA_mem C hC_l w hw hw0 (fun he => hnoOtherWaiter₁ C hC_l hne0 hne1 (he ▸ hw)))
    · intro hw; exact ⟨A₀.absId, hw, by simp⟩
  have hA₁' : A₁ ∈ (Ω_l.removeAbs A₀.absId).abs := List.mem_filter.mpr ⟨hmem₁, bne_iff_ne.mpr hne.symm⟩
  have hstep := countP_filter_removeOne_le (A := A₁) (xs := (Ω_l.removeAbs A₀.absId).abs) hA₁' (fun D => D.waitsOn.contains A₀.absId)
  have hsub : Ω₂.abs = (Ω_l.removeAbs A₀.absId).abs.filter (·.absId != A₁.absId) := rfl
  rw [← hsub] at hstep; rw [hfilt_eq]; omega

private theorem absIds_rewriteWaitsOnAll_local (Ω : LLBCSharp.State) (a_new a_old : AbsId) :
    (Ω.rewriteWaitsOnAll a_new a_old).abs.map LLBCSharp.RegionAbs.absId = Ω.abs.map LLBCSharp.RegionAbs.absId := by
  simp only [LLBCSharp.State.rewriteWaitsOnAll, List.map_map]; rfl

private theorem remapParentWaitingBacksCore_getBack_eq_of_fresh {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (childTys : AbsId → List DataTy) (id : AbsId) :
    ∀ (absList : List RegionAbs) (ρ : SemEnv E),
      (∀ B ∈ absList, B.absId ≠ a₀ → B.absId ≠ a₁ → B.absId ≠ id) →
      (remapParentWaitingBacksCore a_new a₀ a₁ childTys absList ρ).getBack id = ρ.getBack id
  | [], _, _ => rfl
  | C :: rest, ρ, hfresh => by
    dsimp only [remapParentWaitingBacksCore]
    rw [remapParentWaitingBacksCore_getBack_eq_of_fresh a_new a₀ a₁ childTys id rest _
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
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ∗ ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hq, %hdisj_tbl, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitr []
  · isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hback, hq, hdisj_tbl, hin_w⟩
    iframe Hraw Hpsh Hpmut Hres Hinter
  · ipureintro; simp [hback]

private theorem extraOutsEval_perm_local {xs ys : List (AbsId × (List DataVal → IProp GF))}
    (hp : xs.Perm ys) (vs : List DataVal) : extraOutsEval (GF := GF) xs vs ⊢ extraOutsEval ys vs := by
  induction hp with
  | nil => exact .rfl | cons _ _ ih => exact BI.sep_mono .rfl ih | swap _ _ _ => exact BI.sep_left_comm.mp | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extraInsEval_perm_local {ctx : NestedResCtx GF}
    {xs ys : List (AbsId × (List DataVal → IProp GF))} (hp : xs.Perm ys) (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) ctx xs inTable ⊢ extraInsEval ctx ys inTable := by
  induction hp with
  | nil => exact .rfl | cons _ _ ih => exact BI.sep_mono .rfl ih | swap _ _ _ => exact BI.sep_left_comm.mp | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem ownAbsEntryNested_perm_extra_local {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts₀ extraOuts₁ extraIn₀ extraIn₁ : List (AbsId × (List DataVal → IProp GF))}
    (hp_out : extraOuts₀.Perm extraOuts₁) (hp_in : extraIn₀.Perm extraIn₁) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts₀ extraIn₀ ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts₁ extraIn₁ := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hq, %hdisj_tbl, %hin⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback, hq, hdisj_tbl, fun p hp => hin p (hp_in.symm.subset hp)⟩
  iframe Hraw Hpsh Hpmut Hres
  irevert Hinter; dsimp only [InterpAbsNested]; iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · iapply BI.and_elim_l; iexact Hboth
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    ihave HexIn0 := (extraInsEval_perm_local hp_in.symm _) $$ HexIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn0 Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem Hshr_out Hpso
    iapply (extraOutsEval_perm_local hp_out); iexact Hextra

/-! ## Section 3: Main State-Level Soundness Theorem -/

/-- Stage 1b `StateRelITree.mergeParentChildWaits` soundness over `OwnStateNested`, producing
    `ctx' = mergeParentChildCtx ctx A₀ A₁ { A' with childOutTys := A₀.childOutTys }`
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
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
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
    let A := { A' with childOutTys := A₀.childOutTys }
    let Ω_r := ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).pushAbs A)
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω_l ρ -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (LLBCSharp.synthesizeMergeParentChildITree Ω_l A₀ A₁ A k_r ρ) Φ ={M}=∗
      ∃ ctx' ρ' fracsAbsReq' fracsAbsOut',
        ⌜Ω_r.WaitsOnWF ∧ Ω_r.PendingProjWF ∧
          ρ'.vars = ρ.vars ∧ ctx' = mergeParentChildCtx ctx A₀ A₁ A⌝ ∗
        OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx' fracsEnv loanFracsEnv
          fracsAbsReq' fracsAbsOut' f_pool qTargets ls_pool L_ext S_ext Ω_r ρ' ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k_r ρ') Φ := by
  intro A Ω_r
  let Ω₁ := Ω_l.removeAbs A₀.absId
  let Ω₂ := Ω₁.removeAbs A₁.absId
  let Ω_rw := Ω₂.rewriteWaitsOnAll A'.absId A₀.absId
  let ctx' := mergeParentChildCtx ctx A₀ A₁ A
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem₁' : A₁ ∈ Ω₁.abs := List.mem_filter.mpr ⟨hmem₁, by simp [hne.symm]⟩
  have hno10 : A₀.absId ∉ A₁.waitsOn := not_mem_waitsOn_of_waitsReachable_false hA₁ hnoReach₁₀
  iintro Hst Hwp
  icases OwnStateNested.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, Hst⟩
  have hall : Ω_l.AllUniqueAbs := hnd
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
  have hnd₁ : (Ω₁.abs.map LLBCSharp.RegionAbs.absId).Nodup := State.absIds_nodup_removeAbs hnd A₀.absId
  have hfreshA₂ : A'.absId ∉ Ω₂.abs.map LLBCSharp.RegionAbs.absId := fun hm_a => by
    rcases List.mem_map.mp hm_a with ⟨B, hB, hBid⟩
    exact hfreshAbs ⟨B, hB, hBid⟩
  have hfreshA_rw : A'.absId ∉ Ω_rw.abs.map LLBCSharp.RegionAbs.absId := by
    rw [absIds_rewriteWaitsOnAll_local]; exact hfreshA₂
  have hnd_rw : (Ω_rw.abs.map LLBCSharp.RegionAbs.absId).Nodup := by
    rw [absIds_rewriteWaitsOnAll_local]; exact State.absIds_nodup_removeAbs hnd₁ A₁.absId
  have hnd_r : (Ω_r.abs.map LLBCSharp.RegionAbs.absId).Nodup := by
    change ((Ω_rw.abs ++ [A]).map LLBCSharp.RegionAbs.absId).Nodup
    rw [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hnd_rw, (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩),
      fun _ h₁ _ h₂ he => by
        simp only [List.mem_singleton] at h₂; subst h₂; subst he; exact hfreshA_rw h₁⟩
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
      (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Habs₁]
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
  let back := mergeParentChildBackCore A₀ A₁ A ctx.childTys vb₀ vb₁
  let ρ' := remapParentWaitingBacksCore A.absId A₀.absId A₁.absId ctx.childTys Ω_l.abs (ρ.setBack A.absId back)
  have hρ_vars : ρ'.vars = ρ.vars := by
    have hloop : ∀ (xs : List RegionAbs) (σ_ρ : SemEnv Eff),
        (remapParentWaitingBacksCore A.absId A₀.absId A₁.absId ctx.childTys xs σ_ρ).vars = σ_ρ.vars := by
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
  have hrem₁ : ∀ C ∈ Ω₂.abs, C.absId ≠ A.absId ∧
      (∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A.absId) ∧
      C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup ∧
      A₁.absId ∉ C.waitsOn ∧
      (∀ v_back, ρ.getBack C.absId = some v_back →
        if C.waitsOn.contains A₀.absId then
          let C_after := C.rewriteWaitsOn A.absId A₀.absId
          ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₀.absId 0
            (C.allInSlotData ctx.childTys) (C_after.allInSlotData ctx'.childTys) v_back)
        else ρ'.getBack C.absId = some v_back) := fun C hC => by
    have hC_l := (List.mem_filter.mp (List.mem_filter.mp hC).1).1
    have hne₀ : C.absId ≠ A₀.absId := by simpa [bne_iff_ne] using (List.mem_filter.mp (List.mem_filter.mp hC).1).2
    have hne₁ : C.absId ≠ A₁.absId := by simpa [bne_iff_ne] using (List.mem_filter.mp hC).2
    have hneA : C.absId ≠ A.absId := hfreshΩ C hC_l hne₀ hne₁
    have hno1 : A₁.absId ∉ C.waitsOn := hnoOtherWaiter₁ C hC_l hne₀ hne₁
    refine ⟨hneA, fun w hw hw0 => hnotA_mem C hC_l w hw hw0 (fun he => hno1 (he ▸ hw)),
      hnd_in C hC_l, hnd_pendIn C hC_l, hwf_wo.nodup C hC_l, hno1, fun v_back hgb => ?_⟩
    dsimp only [ρ']
    rw [remapParentWaitingBacksCore_getBack_mem _ _ _ _ hnd hC_l hne₀ hne₁]
    rw [show (ρ.setBack A.absId back).getBack C.absId = some v_back from by rw [SemEnv.getBack_setBack]; simp [hneA, hgb]]
    cases C.waitsOn.contains A₀.absId <;> rfl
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
  have hnd_allIn₀ := allInSlotData_nodup_of ctx.childTys (hnd_in A₀ hmem₀) (hnd_pendIn A₀ hmem₀) huniqW
  have hnd_allIn₁ := allInSlotData_nodup_of ctx.childTys (hnd_in A₁ hmem₁) (hnd_pendIn A₁ hmem₁) (hwf_wo.nodup A₁ hmem₁)
  have hnd_allInA := allInSlotData_nodup_of ctx'.childTys (A := A) hnd_inA hnd_pendInA hnd_wA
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
      ρ'.getBack A'.absId = some (mergeParentChildBackCore A₀ A₁ A ctx.childTys vb₀' vb₁') :=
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
    dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]
    induction Ω₂.abs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons, foldAbsFrac]; dsimp only [List.foldr_cons]
      rw [show (B.rewriteWaitsOn A'.absId A₀.absId).absId = B.absId from rfl]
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
  have hmem_rw : ∀ {B}, B ∈ Ω_rw.abs ↔ ∃ C ∈ Ω₂.abs, B = C.rewriteWaitsOn A'.absId A₀.absId := fun {B} => by
    simp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll, List.mem_map]
    exact ⟨fun ⟨C, hC, h⟩ => ⟨C, hC, h.symm⟩, fun ⟨C, hC, h⟩ => ⟨C, hC, h.symm⟩⟩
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
          exact ⟨P.rewriteWaitsOn A'.absId A₀.absId, hmemR.mpr (.inl (hmem_rw.mpr ⟨P, hP2, rfl⟩)), hPid⟩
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
            refine ⟨C.rewriteWaitsOn A'.absId A₀.absId,
              hmemR.mpr (.inl (hmem_rw.mpr ⟨C, hC2, rfl⟩)), by simp [hc_f, hCid], ?_⟩
            dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn]
            exact List.mem_map.mpr ⟨e.prodId, hPw, rfl⟩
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
        · exact .inr ⟨B.rewriteWaitsOn A'.absId A₀.absId,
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
        · exact .inr ⟨B.rewriteWaitsOn A'.absId A₀.absId,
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
      dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]; simp [List.flatMap_map]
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
  have hexIn₀_match := edgesExtraIns_match_child hprod1
  ihave HA_raw : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx' (fracsAbsReq' A.absId) (fracsAbsOut' A.absId) A
      (edgesExtraOuts edges A₀.absId)
      ((edgesExtraIns edges A₀.absId).filter (fun p => p.1 != A₁.absId) ++ edgesExtraIns edges A₁.absId) $$ [HA₀ HA₁]
  · simp only [fracsAbsReq', fracsAbsOut', A, beq_self_eq_true, ↓reduceIte]
    dsimp only [rem₁, keep₁, ctx', A]
    iapply (OwnAbsEntryNested.mergeParentChildWaits
      (q₀ := fracsAbsReq A₀.absId) (f₀ := fracsAbsOut A₀.absId)
      (q₁ := fracsAbsReq A₁.absId) (f₁ := fracsAbsOut A₁.absId)
      hchild huniqW hnoPending₀ hnoPending₁ hm
      (hchildTys A₀ hmem₀) (hwf_wo.irrefl A₀ hmem₀) (hwf_wo.irrefl A₁ hmem₁)
      hnotA₀_erase hnotA₁ hdisjWaits (hwf_wo.nodup A₁ hmem₁)
      hnd_allIn₀ hnd_allIn₁ hnd_allInA hnd_allOut₀ hnd_allOut₁ hnd_allOutA
      hnoUncanc' hnoUncancProj hdbm hdisjProjBorrows huniqProjCancel
      hexIn₀_match hback_rel)
    isplitl [HA₀]
    · iexact HA₀
    · iexact HA₁
  have hp_out_A : (edgesExtraOuts edges A₀.absId).Perm (edgesExtraOuts edges' A.absId) := by
    rw [edgesExtraOuts_remapParentEdge_new A.absId A₀.absId A₁.absId hne hneA_prod hno_out0]
  have hp_in_A : ((edgesExtraIns edges A₀.absId).filter (fun p => p.1 != A₁.absId) ++
      edgesExtraIns edges A₁.absId).Perm (edgesExtraIns edges' A.absId) :=
    (edgesExtraIns_remapParentEdge_new A.absId A₀.absId A₁.absId hne hneA_cons hno_in0 hno_in1).symm
  ihave HA : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ' ctx' (fracsAbsReq' A.absId) (fracsAbsOut' A.absId) A
      (edgesExtraOuts edges' A.absId) (edgesExtraIns edges' A.absId) $$ [HA_raw]
  · iapply (ownAbsEntryNested_perm_extra_local hp_out_A hp_in_A); iexact HA_raw
  ihave Hrest_rw : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
      (edgesExtraOuts edges') (edgesExtraIns edges') $$ [Hrest]
  · have hrest_out : ∀ B ∈ Ω_rw.abs, (fun cid => (edgesExtraOuts edges cid).map fun p =>
        (if p.1 == A₀.absId || p.1 == A₁.absId then A.absId else p.1, p.2)) B.absId = edgesExtraOuts edges' B.absId := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB; have hm2 := hmem₂.mp hC2
      exact (edgesExtraOuts_remapParentEdge_other A.absId A₀.absId A₁.absId C.absId (hfreshΩ C hm2.1 hm2.2.1 hm2.2.2) hm2.2.1 hm2.2.2 edges).symm
    have hrest_in : ∀ B ∈ Ω_rw.abs, (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) B.absId =
        edgesExtraIns edges' B.absId := fun B hB => by
      obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB; have hm2 := hmem₂.mp hC2
      exact (edgesExtraIns_remapParentEdge_other A.absId A₀.absId A₁.absId C.absId (hfreshΩ C hm2.1 hm2.2.1 hm2.2.2) hm2.2.1 hm2.2.2
        (fun e he hc hp1 => hm2.2.1 (hc.symm.trans (hprod1 e he hp1)))).symm
    ihave Hrest0 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω₂.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Hrest]
    · dsimp only [Ω₂, LLBCSharp.State.removeAbs]; iexact Hrest
    ihave Hrest1 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq fracsAbsOut Ω_rw.abs
        (edgesExtraOuts edges) (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) $$ [Hrest0]
    · dsimp only [Ω_rw, LLBCSharp.State.rewriteWaitsOnAll]
      iapply (OwnAbsListNested.remapParentWaitingBacksCore hresLoan_indep hrem₁); iexact Hrest0
    ihave Hrest2 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
        (edgesExtraOuts edges) (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) $$ [Hrest1]
    · iapply (OwnAbsListNested.congr_fracs_join (q₀ := fracsAbsReq) (q₁ := fracsAbsReq') (f₀ := fracsAbsOut) (f₁ := fracsAbsOut') (abs := Ω_rw.abs)
        (fun B hB => by
          have hneB : B.absId ≠ A'.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
          simp [fracsAbsReq']; exact fun he => absurd he hneB)
        (fun B hB => by
          have hneB : B.absId ≠ A'.absId := fun he => hfreshA_rw (he ▸ List.mem_map_of_mem hB)
          simp [fracsAbsOut']; exact fun he => absurd he hneB))
      iexact Hrest1
    ihave Hrest3 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx' fracsAbsReq' fracsAbsOut' Ω_rw.abs
        (fun cid => (edgesExtraOuts edges cid).map fun p => (if p.1 == A₀.absId || p.1 == A₁.absId then A.absId else p.1, p.2))
        (fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) $$ [Hrest2]
    · iapply (OwnAbsListNested.remapExtraOutTarget (fun cid => if cid == A₀.absId || cid == A₁.absId then A.absId else cid)); iexact Hrest2
    dsimp only [OwnAbsListNested]
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ B => OwnAbsEntryNested γt M L S S_sym ρ' ctx' (fracsAbsReq' B.absId) (fracsAbsOut' B.absId) B
        ((fun cid => (edgesExtraOuts edges cid).map fun p => (if p.1 == A₀.absId || p.1 == A₁.absId then A.absId else p.1, p.2)) B.absId)
        ((fun cid => (edgesExtraIns edges cid).map (remapParentExtraIn A.absId A₀.absId)) B.absId)) fun {_ B} hk => ?_)
    · have hBm := List.mem_of_getElem? hk; rw [hrest_out B hBm, hrest_in B hBm]
    · iexact Hrest3
  imodintro; iexists ctx', ρ', fracsAbsReq', fracsAbsOut'
  isplitl []; · ipureintro; exact ⟨hwf_wo', hwf_pp', hρ_vars, rfl⟩
  isplitr [Hwp]
  · iexists edges'; isplitl []
    · ipureintro
      refine ⟨⟨hnd_r, hsb_perm.nodup_iff.mpr hsb_nd, (fun σ hm_s => hsb_some σ (hsb_perm.mem_iff.mp hm_s)), hproj_some',
        hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hedges'⟩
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
      · intro B hB; rcases hmemR.mp hB with hB_rw | rfl
        · obtain ⟨C, hC2, rfl⟩ := hmem_rw.mp hB_rw; have hm2 := hmem₂.mp hC2
          have hneA : (C.rewriteWaitsOn A'.absId A₀.absId).absId ≠ A.absId := hfreshΩ C hm2.1 hm2.2.1 hm2.2.2
          simp only [ctx', mergeParentChildCtx, beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
          exact hchildTys C hm2.1
        · simp only [ctx', mergeParentChildCtx, beq_self_eq_true, ↓reduceIte]; exact hchildTys A₀ hmem₀
      · intro B hB; rcases hmemR.mp hB with hB_rw | hBA
        · obtain ⟨C₀, hC2, rfl⟩ := hmem_rw.mp hB_rw; have hm2 := hmem₂.mp hC2
          have hneA : C₀.absId ≠ A'.absId := hfreshΩ C₀ hm2.1 hm2.2.1 hm2.2.2
          rcases hremAbs C₀ hm2.1 with hdup | hcnt
          · left; simpa only [ctx', mergeParentChildCtx, LLBCSharp.RegionAbs.rewriteWaitsOn, A,
              beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte] using hdup
          · right; exact countP_rewriteParent_other Ω_l A₀ A₁ A' C₀ hne hmem₀ hmem₁ hm2.2.1 hm2.2.2 hneA hwaits_eq hcnt
        · rw [hBA]; rcases hremAbs A₀ hmem₀ with hdup | hcnt
          · left; intro vs; simpa only [ctx', mergeParentChildCtx, beq_self_eq_true, ↓reduceIte, A] using hdup vs
          · right; exact countP_rewriteParent_merged Ω_l A₀ A₁ A' hne hmem₁ hnotA_mem hnoOtherWaiter₁ hfreshA_rw hcnt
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

