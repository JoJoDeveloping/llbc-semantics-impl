import LeanDev.LLBCSharp.IrisWP.StateRelSound
import LeanDev.LLBCSharp.StateWF.RefinementReborrow

/-!
# Shared Reborrow Base (`SharedReborrowBase`)

Side-agnostic Bucket A & B2 infrastructure shared by general `reborrowSharedLoan`
(`StateRelReborrowLoan`) and general `reborrowSharedBorrow` (`StateRelReborrowBorrow`):
- `optQp_split_le_add`, `PosFrac.subOf`, and `NFrac.embedStep` / `sub` lemmas
- `embedLoans` and monotonicity / linearity / swap lemmas
- `origSplit` / `origLoan` / `splitRen` and general `SharedReborrowVal` structural lemmas
- `SrvBound`, `ValMatchesLLBC.of_valRewrites`, `srv_valMatches_both`, `srv_evalVal_transport`
- `NodesAddrAgree.child_*` / `transfer`, `TriplesAddrAgree.at_root`, `shrValCellsN_embedLoans_equiv`
- `rbAcctList`, `rb_rewrite_list_steps`, `rbAcctList_disjoint`, `shrSkelLeR_of_srv`
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-! ## Section 1: `NFrac`, `PosFrac`, and `optQp` Helpers -/

theorem optQp_split_le_add {q x y : Option ShrFrac} (hle : optQpLe q (optQpAdd x y)) :
    ∃ q₁ q₂ : Option ShrFrac, optQpLe q₁ x ∧ optQpLe q₂ y ∧ optQpAdd q₁ q₂ = q := by
  let Q := optToNFrac q
  let X := optToNFrac x
  let Y := optToNFrac y
  have hQXY : Q.le (X + Y) := by
    have := (optQpLe_iff_nfrac q (optQpAdd x y)).mp hle
    simpa only [optToNFrac_add] using this
  let Q₁ : NFrac :=
    { fn := fun p => if (Q.fn p).val ≤ (X.fn p).val then Q.fn p else X.fn p
      finite_range := by
        obtain ⟨SQ, hSQ⟩ := Q.finite_range
        obtain ⟨SX, hSX⟩ := X.finite_range
        refine ⟨SQ ++ SX, fun p => ?_⟩
        split
        · exact List.mem_append_left _ (hSQ p)
        · exact List.mem_append_right _ (hSX p) }
  let Q₂ : NFrac := NFrac.sub Q Q₁
  have hQ₁Q : Q₁.le Q := fun p => by
    dsimp only [Q₁]; split
    · exact Rat.le_refl
    · grind
  have hQ₁X : Q₁.le X := fun p => by
    dsimp only [Q₁]; split
    · assumption
    · exact Rat.le_refl
  have hQ₂Y : Q₂.le Y := fun p => by
    have hxy := hQXY p
    simp only [NFrac.add_fn, Qnn.add_val] at hxy
    simp only [Q₂, NFrac.sub_fn]
    unfold Qnn.sub
    split
    · dsimp only [Q₁] at *; split at * <;> grind
    · exact (Y.fn p).property
  refine ⟨nfracToOpt Q₁, nfracToOpt Q₂, ?_, ?_, ?_⟩
  · exact (optQpLe_iff_nfrac _ _).mpr (by simpa only [optToNFrac_nfracToOpt] using hQ₁X)
  · exact (optQpLe_iff_nfrac _ _).mpr (by simpa only [optToNFrac_nfracToOpt] using hQ₂Y)
  · apply optToNFrac_inj
    simp only [optToNFrac_add, optToNFrac_nfracToOpt]
    exact NFrac.add_sub_cancel hQ₁Q

namespace PosFrac

/-- Subtract a strictly smaller `NFrac` from a `PosFrac`. -/
def subOf (q : PosFrac) (D : NFrac) (h : ∀ p, (D.fn p).val < (q.val.fn p).val) : PosFrac :=
  ⟨NFrac.sub q.val D, fun p => by
    have hp := h p
    simp only [NFrac.sub_fn, Qnn.sub, hp, ↓reduceDIte]
    grind⟩

theorem subOf_add (q : PosFrac) (D : NFrac) (h : ∀ p, (D.fn p).val < (q.val.fn p).val) :
    (q.subOf D h).val + D = q.val := by
  rw [NFrac.add_comm]
  exact NFrac.add_sub_cancel (fun p => Rat.le_of_lt (h p))

theorem subOf_step (q : PosFrac) (D : NFrac) (h : ∀ p, (D.fn p).val < (q.val.fn p).val)
    (δ : LLBC.ValStep) :
    (q.subOf D h).step δ = (q.step δ).subOf (D.step δ) (fun p => h (δ :: p)) := by
  apply Subtype.ext; ext p; rfl

@[simp] theorem addNFrac_here (q : PosFrac) (G : NFrac) :
    (q.addNFrac G).here.val = q.here.val + G.here.val := rfl

@[simp] theorem addNFrac_step (q : PosFrac) (G : NFrac) (δ : LLBC.ValStep) :
    (q.addNFrac G).step δ = (q.step δ).addNFrac (G.step δ) := by
  apply Subtype.ext; ext p; rfl

end PosFrac

namespace NFrac

@[simp] theorem embedStep_zero (δ : LLBC.ValStep) : embedStep δ 0 = 0 := by
  ext p; cases p <;> simp [embedStep]

theorem embedStep_add (δ : LLBC.ValStep) (F G : NFrac) :
    embedStep δ (F + G) = embedStep δ F + embedStep δ G := by
  ext p; cases p with
  | nil => simp [embedStep]
  | cons δ' p =>
    simp only [embedStep, add_fn, Qnn.add_val]
    split
    · rfl
    · exact congrArg Subtype.val (Qnn.zero_add 0).symm

theorem embedStep_mono {δ : LLBC.ValStep} {F G : NFrac} (h : F.le G) :
    (embedStep δ F).le (embedStep δ G) := by
  intro p; cases p with
  | nil => simp [embedStep]
  | cons δ' p =>
    simp only [embedStep]; split
    · exact h p
    · exact Rat.le_refl

theorem le_add_mono {F₁ F₂ G₁ G₂ : NFrac} (h₁ : F₁.le G₁) (h₂ : F₂.le G₂) :
    (F₁ + F₂).le (G₁ + G₂) := fun p => by
  have a := h₁ p; have b := h₂ p
  simp only [add_fn, Qnn.add_val]; grind

theorem add_sub_cancel' {F R : NFrac} (h : R.le F) : sub F R + R = F := by
  rw [add_comm]; exact add_sub_cancel h

end NFrac

/-! ## Section 2: `embedLoans` and Origin Map `origLoan` -/

/-- Sum over the `.loanShr ℓ` nodes of `w` of `F ℓ` embedded at the node's stripped path. -/
def embedLoans (F : FracMap) : Val → NFrac
  | .loanShr ℓ w => optToNFrac (F ℓ) + embedLoans F w
  | .pair a b => NFrac.embedStep .fst (embedLoans F a) + NFrac.embedStep .snd (embedLoans F b)
  | .left a _ => NFrac.embedStep .left (embedLoans F a)
  | .right a _ => NFrac.embedStep .right (embedLoans F a)
  | .borrowMut _ a => NFrac.embedStep .borrowMut (embedLoans F a)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => 0

@[simp] theorem embedLoans_empty (w : Val) : embedLoans FracMap.empty w = 0 := by
  induction w with
  | loanShr ℓ w ih => simp [embedLoans, ih]
  | pair a b iha ihb => simp [embedLoans, iha, ihb]
  | left a _ ih | right a _ ih | borrowMut _ a ih => simp [embedLoans, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem embedLoans_add (F G : FracMap) (w : Val) :
    embedLoans (FracMap.add F G) w = embedLoans F w + embedLoans G w := by
  induction w with
  | loanShr ℓ w ih =>
    simp only [embedLoans, FracMap.add_apply, optToNFrac_add, ih]
    ext p; simp only [NFrac.add_fn, Qnn.add_val]; grind
  | pair a b iha ihb =>
    simp only [embedLoans, iha, ihb, NFrac.embedStep_add]
    ext p; simp only [NFrac.add_fn, Qnn.add_val]; grind
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [embedLoans, ih, NFrac.embedStep_add]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [embedLoans]

theorem embedLoans_congr {F G : FracMap} {w : Val}
    (h : ∀ ℓ, w.containsLoanShr ℓ = Bool.true → F ℓ = G ℓ) :
    embedLoans F w = embedLoans G w := by
  induction w with
  | loanShr ℓ w ih =>
    simp only [embedLoans]
    rw [h ℓ (by simp [Val.containsLoanShr]), ih fun ℓ' hc => h ℓ' (by simp [Val.containsLoanShr, hc])]
  | pair a b iha ihb =>
    simp only [embedLoans]
    rw [iha fun ℓ hc => h ℓ (by simp [Val.containsLoanShr, hc]),
        ihb fun ℓ hc => h ℓ (by simp [Val.containsLoanShr, hc])]
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [embedLoans]
    rw [ih fun ℓ hc => h ℓ (by simpa [Val.containsLoanShr] using hc)]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem embedLoans_eq_zero {F : FracMap} {w : Val}
    (h : ∀ ℓ, w.containsLoanShr ℓ = Bool.true → F ℓ = none) :
    embedLoans F w = 0 := by
  rw [embedLoans_congr (G := FracMap.empty) h, embedLoans_empty]

theorem embedLoans_mono {F G : FracMap} {w : Val}
    (h : ∀ ℓ, w.containsLoanShr ℓ = Bool.true → optQpLe (F ℓ) (G ℓ)) :
    (embedLoans F w).le (embedLoans G w) := by
  induction w with
  | loanShr ℓ w ih =>
    exact NFrac.le_add_mono
      ((optQpLe_iff_nfrac _ _).mp (h ℓ (by simp [Val.containsLoanShr])))
      (ih fun ℓ' hc => h ℓ' (by simp [Val.containsLoanShr, hc]))
  | pair a b iha ihb =>
    exact NFrac.le_add_mono
      (NFrac.embedStep_mono (iha fun ℓ hc => h ℓ (by simp [Val.containsLoanShr, hc])))
      (NFrac.embedStep_mono (ihb fun ℓ hc => h ℓ (by simp [Val.containsLoanShr, hc])))
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    exact NFrac.embedStep_mono (ih fun ℓ hc => h ℓ (by simpa [Val.containsLoanShr] using hc))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    exact NFrac.le_refl 0

/-- Maps fresh split loans `ℓ_r` back to their source `ℓ_a`, and identity elsewhere. -/
def origSplit : List (Loan × Loan) → Loan → Loan
  | [], ℓ => ℓ
  | (ℓ_a, ℓ_r) :: rest, ℓ => if ℓ == ℓ_r then ℓ_a else origSplit rest ℓ

/-- Maps fresh reborrow loans back to their source loan in `Ω_l`:
    `ℓ₁ ↦ ℓ₀`, `ℓ_r ↦ ℓ_a` for `(ℓ_a, ℓ_r) ∈ splits`, and identity otherwise. -/
def origLoan (ℓ₀ ℓ₁ : Loan) (splits : List (Loan × Loan)) (ℓ : Loan) : Loan :=
  if ℓ == ℓ₁ then ℓ₀ else origSplit splits ℓ

abbrev splitRen (splits : List (Loan × Loan)) : Loan → Loan := origSplit splits

theorem origSplit_eq_self_of_not_mem {splits : List (Loan × Loan)} {ℓ : Loan}
    (h : ℓ ∉ splits.map Prod.snd) : origSplit splits ℓ = ℓ := by
  induction splits with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [origSplit, beq_false_of_ne h.1, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

theorem origSplit_eq_of_mem {splits : List (Loan × Loan)}
    (hnd : (splits.map Prod.snd).Nodup) {ℓ_a ℓ_r : Loan} (hm : (ℓ_a, ℓ_r) ∈ splits) :
    origSplit splits ℓ_r = ℓ_a := by
  induction splits with
  | nil => cases hm
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp [origSplit]
    · have hne : ℓ_r ≠ p.2 := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨_, hrest, rfl⟩)
      simp only [origSplit, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hrest

theorem origLoan_eq_self_of_not_fresh {Ω : State} {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    (hfresh₁ : Ω.FreshLoan ℓ₁) (hfresh_sp : ∀ p ∈ splits, Ω.FreshLoan p.2)
    {ℓ : Loan} (hnf : ¬ Ω.FreshLoan ℓ) : origLoan ℓ₀ ℓ₁ splits ℓ = ℓ := by
  have hne₁ : ℓ ≠ ℓ₁ := fun he => hnf (he ▸ hfresh₁)
  simp only [origLoan, beq_false_of_ne hne₁, Bool.false_eq_true, ↓reduceIte]
  exact origSplit_eq_self_of_not_mem fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hnf (hfresh_sp p hp)

theorem origLoan_splits_mem {Ω : State} {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    (hnd_sp : (splits.map Prod.snd).Nodup) (hfresh₁ : Ω.FreshLoan ℓ₁)
    (hfresh_sp : ∀ p ∈ splits, Ω.FreshLoan p.2) (hne_sp : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    {ℓ_a ℓ_r : Loan} (hm : (ℓ_a, ℓ_r) ∈ splits) (hnf_a : ¬ Ω.FreshLoan ℓ_a) :
    origLoan ℓ₀ ℓ₁ splits ℓ_r = ℓ_a ∧ origLoan ℓ₀ ℓ₁ splits ℓ_a = ℓ_a ∧ ℓ_r ≠ ℓ_a := by
  have hne_r1 : ℓ_r ≠ ℓ₁ := hne_sp _ hm
  have hne_ra : ℓ_r ≠ ℓ_a := fun he => hnf_a (he ▸ hfresh_sp _ hm)
  refine ⟨?_, origLoan_eq_self_of_not_fresh hfresh₁ hfresh_sp hnf_a, hne_ra⟩
  simp only [origLoan, beq_false_of_ne hne_r1, Bool.false_eq_true, ↓reduceIte]
  exact origSplit_eq_of_mem hnd_sp hm

/-! ## Section 3: General `SharedReborrowVal` Structural Facts (`A1`) -/

private theorem srv_plain_no_mut {w : Val} (hplain : w.isPlainVal = Bool.true) :
    (∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false) ∧
    absValNoNestedRef w = Bool.true ∧ absBorrowMutPayloadOK w = Bool.true ∧
    activeLoanMutTys w = [] ∧ activeBorrowMutTys w = [] := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hplain
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih₀ hplain.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih₁ hplain.2
    exact ⟨fun ℓ => ⟨by simp [Val.containsLoanMut, (a1 ℓ).1, (b1 ℓ).1],
        by simp [Val.containsBorrowMut, (a1 ℓ).2, (b1 ℓ).2]⟩,
      by simp [absValNoNestedRef, a2, b2], by simp [absBorrowMutPayloadOK, a3, b3],
      by simp [activeLoanMutTys, a4, b4], by simp [activeBorrowMutTys, a5, b5]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Full side-agnostic structural properties for `SharedReborrowVal Ω v v_k v_f splits`
    (no `v.allLoansShr = []` restriction). -/
theorem srv_general_props {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    (∀ ℓ, v_k.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_f.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_k.containsLoanMut ℓ = v.containsLoanMut ℓ) ∧
    (∀ ℓ, v_f.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v_k.containsBorrowMut ℓ = v.containsBorrowMut ℓ) ∧
    (∀ ℓ, v_f.containsBorrowMut ℓ = Bool.false) ∧
    (∀ σ, v_k.containsSym σ = v.containsSym σ) ∧
    absValNoNestedRef v_k = absValNoNestedRef v ∧
    absBorrowMutPayloadOK v_k = absBorrowMutPayloadOK v ∧
    absValNoNestedRef v_f = Bool.true ∧
    activeLoanMutTys v_k = activeLoanMutTys v ∧
    activeBorrowMutTys v_k = activeBorrowMutTys v ∧
    activeLoanMutTys v_f = [] ∧
    activeBorrowMutTys v_f = [] := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ =>
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @sym w _ _ hplain _ _ _ =>
    obtain ⟨hp1, _⟩ := rb_plain_props hplain
    obtain ⟨hm1, hm2, _, hm4, hm5⟩ := srv_plain_no_mut hplain
    refine ⟨fun _ => rfl, fun ℓ => (hp1 ℓ).symm, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | left τ _ ih | right τ _ ih =>
    simpa [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut, Val.containsSym,
      absValNoNestedRef, absBorrowMutPayloadOK, activeLoanMutTys, activeBorrowMutTys] using ih
  | pair _ _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := iha
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := ihb
    refine ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ],
      fun ℓ => by simp [Val.containsBorrowShrRes, a2 ℓ, b2 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a3 ℓ, b3 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ],
      fun ℓ => by simp [Val.containsBorrowMut, a5 ℓ, b5 ℓ],
      fun ℓ => by simp [Val.containsBorrowMut, a6 ℓ, b6 ℓ],
      fun σ => by simp [Val.containsSym, a7 σ, b7 σ],
      by simp [absValNoNestedRef, a8, b8], by simp [absBorrowMutPayloadOK, a9, b9],
      by simp [absValNoNestedRef, a10, b10], by simp [activeLoanMutTys, a11, b11],
      by simp [activeBorrowMutTys, a12, b12], by simp [activeLoanMutTys, a13, b13],
      by simp [activeBorrowMutTys, a14, b14]⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut, Val.containsSym,
      absValNoNestedRef, absBorrowMutPayloadOK, activeLoanMutTys, activeBorrowMutTys] using ih

theorem SharedReborrowVal.noMut {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ activeLoanMutTys v_k = [] ∧
    activeBorrowMutTys v_k = [] ∧ activeLoanMutTys v_f = [] ∧ activeBorrowMutTys v_f = [] ∧
    absValNoNestedRef v_k = Bool.true ∧ absValNoNestedRef v_f = Bool.true ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v.containsBorrowMut ℓ = Bool.false) := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | @sym w _ _ hplain _ _ _ =>
    obtain ⟨hm1, hm2, _, hm4, hm5⟩ := srv_plain_no_mut hplain
    exact ⟨hm4, hm5, hm4, hm5, rfl, rfl, hm2, rfl, hm1⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [activeLoanMutTys, activeBorrowMutTys, absValNoNestedRef, Val.containsLoanMut,
      Val.containsBorrowMut] using ih
  | pair _ _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := iha
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ihb
    exact ⟨by simp [activeLoanMutTys, a1, b1], by simp [activeBorrowMutTys, a2, b2],
      by simp [activeLoanMutTys, a3, b3], by simp [activeBorrowMutTys, a4, b4],
      by simp [activeLoanMutTys, a5, b5], by simp [activeBorrowMutTys, a6, b6],
      by simp [absValNoNestedRef, a7, b7], by simp [absValNoNestedRef, a8, b8],
      fun ℓ => ⟨by simp [Val.containsLoanMut, (a9 ℓ).1, (b9 ℓ).1],
        by simp [Val.containsBorrowMut, (a9 ℓ).2, (b9 ℓ).2]⟩⟩

theorem SharedReborrowVal.borrows {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) : ∀ ℓ,
    v_k.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    v_f.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  have gp := srv_general_props h
  exact fun ℓ => ⟨gp.1 ℓ, gp.2.1 ℓ⟩

theorem SharedReborrowVal.keepSyms {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) : ∀ σ, v_k.containsSym σ = v.containsSym σ :=
  (srv_general_props h).2.2.2.2.2.2.1

/-- Whether `w : Val` has no `.borrowMut` constructor anywhere in its tree. -/
def valNoBorrowMutNode : Val → Bool
  | .borrowMut _ _ => Bool.false
  | .pair a b => valNoBorrowMutNode a && valNoBorrowMutNode b
  | .left a _ | .right a _ | .loanShr _ a => valNoBorrowMutNode a
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.true

theorem valNoBorrowMutNode_of_plain {w : Val} (hp : w.isPlainVal = Bool.true) :
    valNoBorrowMutNode w = Bool.true := by
  induction w <;> simp_all [Val.isPlainVal, valNoBorrowMutNode]

theorem SharedReborrowVal.noBorrowMutVal {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    valNoBorrowMutNode v = Bool.true ∧ valNoBorrowMutNode v_k = Bool.true ∧
    valNoBorrowMutNode v_f = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨valNoBorrowMutNode_of_plain hplain, valNoBorrowMutNode_of_plain hplain, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => simpa [valNoBorrowMutNode] using ih
  | pair _ _ _ iha ihb => simp [valNoBorrowMutNode, iha.1, iha.2.1, iha.2.2, ihb.1, ihb.2.1, ihb.2.2]

theorem srv_loansShr_characterization {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    (∀ p ∈ splits, p.1 ∈ v.allLoansShr ∧
      ((v_k.containsLoanShr p.1 = Bool.true ∧ v_f.containsLoanShr p.2 = Bool.true) ∨
       (v_k.containsLoanShr p.2 = Bool.true ∧ v_f.containsLoanShr p.1 = Bool.true))) ∧
    (∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) ∧
    (∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) ∧
    (splits.map Prod.fst).Sublist v.allLoansShr := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ =>
    refine ⟨fun _ hp => False.elim (List.not_mem_nil hp), fun ℓ hc => ?_, fun ℓ hc => ?_, ?_⟩
    · simp [Val.containsLoanShr] at hc
    · simp [Val.containsLoanShr] at hc
    · exact List.nil_sublist _
  | @sym w _ _ hplain _ _ _ =>
    have hnone : ∀ ℓ, w.containsLoanShr ℓ = Bool.false := fun ℓ => by
      cases hcs : w.containsLoanShr ℓ with
      | false => rfl
      | true =>
        have hc := Val.containsLoan_of_containsLoanShr hcs
        rw [(rb_plain_props hplain).2 ℓ] at hc; cases hc
    refine ⟨fun _ hp => False.elim (List.not_mem_nil hp), fun ℓ hc => ?_, fun ℓ hc => ?_, ?_⟩
    · rw [hnone ℓ] at hc; cases hc
    · simp [Val.containsLoanShr] at hc
    · exact List.nil_sublist _
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4⟩ := iha
    obtain ⟨b1, b2, b3, b4⟩ := ihb
    refine ⟨fun p hp => ?_, fun ℓ hc => ?_, fun ℓ hc => ?_, ?_⟩
    · rcases List.mem_append.mp hp with ha | hb
      · obtain ⟨hm, hdisj⟩ := a1 p ha
        refine ⟨List.mem_append_left _ hm, ?_⟩
        rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by simp [Val.containsLoanShr, h1], by simp [Val.containsLoanShr, h2]⟩
        · exact .inr ⟨by simp [Val.containsLoanShr, h1], by simp [Val.containsLoanShr, h2]⟩
      · obtain ⟨hm, hdisj⟩ := b1 p hb
        refine ⟨List.mem_append_right _ hm, ?_⟩
        rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by simp [Val.containsLoanShr, h1], by simp [Val.containsLoanShr, h2]⟩
        · exact .inr ⟨by simp [Val.containsLoanShr, h1], by simp [Val.containsLoanShr, h2]⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact (a2 ℓ hc).imp (fun hm => by simp [Val.allLoansShr, hm]) (fun hm => by simp [List.map_append, hm])
      · exact (b2 ℓ hc).imp (fun hm => by simp [Val.allLoansShr, hm]) (fun hm => by simp [List.map_append, hm])
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact (a3 ℓ hc).imp (fun hm => by simp [Val.allLoansShr, hm]) (fun hm => by simp [List.map_append, hm])
      · exact (b3 ℓ hc).imp (fun hm => by simp [Val.allLoansShr, hm]) (fun hm => by simp [List.map_append, hm])
    · simpa [List.map_append, Val.allLoansShr] using List.Sublist.append a4 b4
  | @loanShr_keep ℓ' _ _ _ _ _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun p hp => ?_, fun ℓ hc => ?_, fun ℓ hc => ?_, List.Sublist.cons ℓ' i4⟩
    · obtain ⟨hm, hd⟩ := i1 p hp
      exact ⟨List.mem_cons_of_mem _ hm, hd.imp (fun h => ⟨by simp [Val.containsLoanShr, h.1], h.2⟩)
        (fun h => ⟨by simp [Val.containsLoanShr, h.1], h.2⟩)⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact .inl List.mem_cons_self
      · exact (i2 ℓ hc).imp (List.mem_cons_of_mem _) id
    · exact (i3 ℓ hc).imp (List.mem_cons_of_mem _) id
  | @loanShr_fresh ℓ' _ _ _ _ _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun p hp => ?_, fun ℓ hc => ?_, fun ℓ hc => ?_, List.Sublist.cons ℓ' i4⟩
    · obtain ⟨hm, hd⟩ := i1 p hp
      exact ⟨List.mem_cons_of_mem _ hm, hd.imp (fun h => ⟨h.1, by simp [Val.containsLoanShr, h.2]⟩)
        (fun h => ⟨h.1, by simp [Val.containsLoanShr, h.2]⟩)⟩
    · exact (i2 ℓ hc).imp (List.mem_cons_of_mem _) id
    · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact .inl List.mem_cons_self
      · exact (i3 ℓ hc).imp (List.mem_cons_of_mem _) id
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun p hp => ?_, fun ℓ hc => ?_, fun ℓ hc => ?_, List.Sublist.cons_cons ℓ_a i4⟩
    · rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨List.mem_cons_self, .inl ⟨by simp [Val.containsLoanShr], by simp [Val.containsLoanShr]⟩⟩
      · obtain ⟨hm, hd⟩ := i1 p hr
        exact ⟨List.mem_cons_of_mem _ hm, hd.imp (fun h => ⟨by simp [Val.containsLoanShr, h.1], by simp [Val.containsLoanShr, h.2]⟩)
          (fun h => ⟨by simp [Val.containsLoanShr, h.1], by simp [Val.containsLoanShr, h.2]⟩)⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact .inl List.mem_cons_self
      · exact (i2 ℓ hc).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact .inr List.mem_cons_self
      · exact (i3 ℓ hc).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun p hp => ?_, fun ℓ hc => ?_, fun ℓ hc => ?_, List.Sublist.cons_cons ℓ_a i4⟩
    · rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨List.mem_cons_self, .inr ⟨by simp [Val.containsLoanShr], by simp [Val.containsLoanShr]⟩⟩
      · obtain ⟨hm, hd⟩ := i1 p hr
        exact ⟨List.mem_cons_of_mem _ hm, hd.imp (fun h => ⟨by simp [Val.containsLoanShr, h.1], by simp [Val.containsLoanShr, h.2]⟩)
          (fun h => ⟨by simp [Val.containsLoanShr, h.1], by simp [Val.containsLoanShr, h.2]⟩)⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact .inr List.mem_cons_self
      · exact (i2 ℓ hc).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · exact .inl List.mem_cons_self
      · exact (i3 ℓ hc).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- Sub-loan lookup across `SharedReborrowVal` (covering keep, fresh, and both split cases). -/
theorem SharedReborrowVal.findSharedLoan_sub {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits)
    (hnd_v : v.allLoansShr.Nodup) (hnd_sp : (splits.map Prod.snd).Nodup)
    (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    {ℓ : Loan} {w : Val} (hf : v.findSharedLoan? ℓ = some w) :
    ∃ w_k w_f sp, SharedReborrowVal Ω w w_k w_f sp ∧ (∀ q ∈ sp, q ∈ splits) ∧
      ((v_k.findSharedLoan? ℓ = some w_k ∧ v_f.findSharedLoan? ℓ = none) ∨
       (v_f.findSharedLoan? ℓ = some w_f ∧ v_k.findSharedLoan? ℓ = none) ∨
       (∃ ℓ_r, (ℓ, ℓ_r) ∈ splits ∧ v_k.findSharedLoan? ℓ = some w_k ∧ v_f.findSharedLoan? ℓ_r = some w_f ∧
         v_f.findSharedLoan? ℓ = none ∧ v_k.findSharedLoan? ℓ_r = none) ∨
       (∃ ℓ_r, (ℓ, ℓ_r) ∈ splits ∧ v_f.findSharedLoan? ℓ = some w_f ∧ v_k.findSharedLoan? ℓ_r = some w_k ∧
         v_k.findSharedLoan? ℓ = none ∧ v_f.findSharedLoan? ℓ_r = none)) := by
  have hmem_ℓ : ℓ ∈ v.allLoansShr :=
    Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
  have hnot_sp_snd : ℓ ∉ splits.map Prod.snd := fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hdisj_sp p hp hmem_ℓ
  have hnone_sub : ∀ {x x_k x_f sp_x}, SharedReborrowVal Ω x x_k x_f sp_x →
      ∀ {ℓ'}, ℓ' ∉ x.allLoansShr → ℓ' ∉ sp_x.map Prod.snd →
        x_k.findSharedLoan? ℓ' = none ∧ x_f.findSharedLoan? ℓ' = none := by
    intro x x_k x_f sp_x hx ℓ' hnx hnsp
    have hc := srv_loansShr_characterization hx
    refine ⟨rb_findSharedLoan?_none ?_, rb_findSharedLoan?_none ?_⟩
    · cases hcs : x_k.containsLoanShr ℓ' with
      | false => rfl
      | true =>
        rcases hc.2.1 ℓ' hcs with h1 | h2
        · exact absurd h1 hnx
        · exact absurd h2 hnsp
    · cases hcs : x_f.containsLoanShr ℓ' with
      | false => rfl
      | true =>
        rcases hc.2.2.1 ℓ' hcs with h1 | h2
        · exact absurd h1 hnx
        · exact absurd h2 hnsp
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => simp [Val.findSharedLoan?] at hf
  | @sym u _ _ hplain _ _ _ =>
    have hnone : u.containsLoanShr ℓ = Bool.false := by
      cases hcs : u.containsLoanShr ℓ with
      | false => rfl
      | true =>
        have ht := Val.containsLoan_of_containsLoanShr hcs
        rw [(rb_plain_props hplain).2 ℓ] at ht; cases ht
    rw [val_containsLoanShr_of_findSharedLoan? hf] at hnone; cases hnone
  | left _ _ ih | right _ _ ih =>
    simpa only [Val.findSharedLoan?] using ih hnd_v hnd_sp hdisj_sp hf hmem_ℓ hnot_sp_snd
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb _ iha ihb =>
    simp only [Val.allLoansShr, List.nodup_append] at hnd_v
    simp only [List.map_append, List.nodup_append] at hnd_sp
    have hda : ∀ p ∈ sp_a, p.2 ∉ a.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_append_left _ hp) (by simp [Val.allLoansShr, hm])
    have hdb : ∀ p ∈ sp_b, p.2 ∉ b.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_append_right _ hp) (by simp [Val.allLoansShr, hm])
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some wa =>
      rw [hfa] at hf; cases hf
      have hma : ℓ ∈ a.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hfa)
      have hnspa : ℓ ∉ sp_a.map Prod.snd := fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_left _ hm)
      have hnb_ℓ := hnone_sub hb (fun hm => hnd_v.2.2 ℓ hma ℓ hm rfl) (fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_right _ hm))
      obtain ⟨wk, wf, sp, hsub, hmem_sp, hcases⟩ := iha hnd_v.1 hnd_sp.1 hda hfa hma hnspa
      refine ⟨wk, wf, sp, hsub, fun q hq => List.mem_append_left _ (hmem_sp q hq), ?_⟩
      rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
      · exact .inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf', hnb_ℓ.2]⟩
      · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf'],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk, hnb_ℓ.1]⟩)
      · have hnr_b : ℓ_r ∉ b.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_left _ hm_r) (by simp [Val.allLoansShr, hm])
        have hnr_sp_b : ℓ_r ∉ sp_b.map Prod.snd := fun hm =>
          hnd_sp.2.2 ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) ℓ_r hm rfl
        have hnb_r := hnone_sub hb hnr_b hnr_sp_b
        exact .inr (.inr (.inl ⟨ℓ_r, List.mem_append_left _ hm_r,
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfr],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf', hnb_ℓ.2],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hkr, hnb_r.1]⟩))
      · have hnr_b : ℓ_r ∉ b.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_left _ hm_r) (by simp [Val.allLoansShr, hm])
        have hnr_sp_b : ℓ_r ∉ sp_b.map Prod.snd := fun hm =>
          hnd_sp.2.2 ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) ℓ_r hm rfl
        have hnb_r := hnone_sub hb hnr_b hnr_sp_b
        exact .inr (.inr (.inr ⟨ℓ_r, List.mem_append_left _ hm_r,
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf'],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hkr],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk, hnb_ℓ.1],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfr, hnb_r.2]⟩))
    | none =>
      rw [hfa] at hf
      have hmb : ℓ ∈ b.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
      have hnspb : ℓ ∉ sp_b.map Prod.snd := fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_right _ hm)
      have hna_ℓ := hnone_sub ha (fun hm => hnd_v.2.2 ℓ hm ℓ hmb rfl) (fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_left _ hm))
      obtain ⟨wk, wf, sp, hsub, hmem_sp, hcases⟩ := ihb hnd_v.2.1 hnd_sp.2.1 hdb hf hmb hnspb
      refine ⟨wk, wf, sp, hsub, fun q hq => List.mem_append_right _ (hmem_sp q hq), ?_⟩
      rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
      · exact .inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf']⟩
      · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf'],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk]⟩)
      · have hnr_a : ℓ_r ∉ a.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_right _ hm_r) (by simp [Val.allLoansShr, hm])
        have hnr_sp_a : ℓ_r ∉ sp_a.map Prod.snd := fun hm =>
          hnd_sp.2.2 ℓ_r hm ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) rfl
        have hna_r := hnone_sub ha hnr_a hnr_sp_a
        exact .inr (.inr (.inl ⟨ℓ_r, List.mem_append_right _ hm_r,
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.2, hfr],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf'],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.1, hkr]⟩))
      · have hnr_a : ℓ_r ∉ a.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_right _ hm_r) (by simp [Val.allLoansShr, hm])
        have hnr_sp_a : ℓ_r ∉ sp_a.map Prod.snd := fun hm =>
          hnd_sp.2.2 ℓ_r hm ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) rfl
        have hna_r := hnone_sub ha hnr_a hnr_sp_a
        exact .inr (.inr (.inr ⟨ℓ_r, List.mem_append_right _ hm_r,
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf'],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.1, hkr],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk],
          by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.2, hfr]⟩))
  | @loanShr_keep ℓ' w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ' = ℓ
    · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
      have hnf := (hnone_sub hinner hnd_v.1 hnot_sp_snd).2
      exact ⟨wk', wf', sp', hinner, fun _ hq => hq,
        .inl ⟨by simp [Val.findSharedLoan?], hnf⟩⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
      have hdv' : w'.allLoansShr.Nodup := hnd_v.2
      have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm =>
        hdisj_sp p hp (by simp [Val.allLoansShr, hm])
      have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
      obtain ⟨wk, wf, sp, hsub, hmem_sp, hcases⟩ := ih hdv' hnd_sp hdj' hf hm' hnot_sp_snd
      refine ⟨wk, wf, sp, hsub, hmem_sp, ?_⟩
      rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
      · exact .inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], hf'⟩
      · exact .inr (.inl ⟨hf', by simp [Val.findSharedLoan?, beq_false_of_ne he, hk]⟩)
      · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
        exact .inr (.inr (.inl ⟨ℓ_r, hm_r,
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], hfr, hf',
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hkr]⟩))
      · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
        exact .inr (.inr (.inr ⟨ℓ_r, hm_r, hf',
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hkr],
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], hfr⟩))
  | @loanShr_fresh ℓ' w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ' = ℓ
    · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
      have hnk := (hnone_sub hinner hnd_v.1 hnot_sp_snd).1
      exact ⟨wk', wf', sp', hinner, fun _ hq => hq,
        .inr (.inl ⟨by simp [Val.findSharedLoan?], hnk⟩)⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
      have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm =>
        hdisj_sp p hp (by simp [Val.allLoansShr, hm])
      have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
      obtain ⟨wk, wf, sp, hsub, hmem_sp, hcases⟩ := ih hnd_v.2 hnd_sp hdj' hf hm' hnot_sp_snd
      refine ⟨wk, wf, sp, hsub, hmem_sp, ?_⟩
      rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
      · exact .inl ⟨hk, by simp [Val.findSharedLoan?, beq_false_of_ne he, hf']⟩
      · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], hk⟩)
      · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
        exact .inr (.inr (.inl ⟨ℓ_r, hm_r, hk,
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hfr],
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], hkr⟩))
      · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
        exact .inr (.inr (.inr ⟨ℓ_r, hm_r,
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], hkr, hk,
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hfr]⟩))
  | @loanShr_split_keep ℓ_a ℓ_r w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_sp_snd
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ_a = ℓ
    · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
      have hne_ar : ℓ_a ≠ ℓ_r := hnot_sp_snd.1
      have hnr_w : ℓ_r ∉ w'.allLoansShr := fun hm => hdisj_sp _ List.mem_cons_self (by simp [Val.allLoansShr, hm])
      have hn_a := hnone_sub hinner hnd_v.1 hnot_sp_snd.2
      have hn_r := hnone_sub hinner hnr_w hnd_sp.1
      exact ⟨wk', wf', sp', hinner, fun _ hq => List.mem_cons_of_mem _ hq,
        .inr (.inr (.inl ⟨ℓ_r, List.mem_cons_self,
          by simp [Val.findSharedLoan?], by simp [Val.findSharedLoan?],
          by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne_ar), hn_a.2],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_ar, hn_r.1]⟩))⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
      have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
      have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
      obtain ⟨wk, wf, sp, hsub, hmem_sp, hcases⟩ := ih hnd_v.2 hnd_sp.2 hdj' hf hm' hnot_sp_snd.2
      refine ⟨wk, wf, sp, hsub, fun q hq => List.mem_cons_of_mem _ (hmem_sp q hq), ?_⟩
      have hne_rℓ : ℓ_r ≠ ℓ := Ne.symm hnot_sp_snd.1
      rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_s, hm_s, hk, hfr, hf', hkr⟩ | ⟨ℓ_s, hm_s, hf', hkr, hk, hfr⟩
      · exact .inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hk],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf']⟩
      · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf'],
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hk]⟩)
      · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
        have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
        exact .inr (.inr (.inl ⟨ℓ_s, List.mem_cons_of_mem _ hm_s,
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hk],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hfr],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf'],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hkr]⟩))
      · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
        have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
        exact .inr (.inr (.inr ⟨ℓ_s, List.mem_cons_of_mem _ hm_s,
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf'],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hkr],
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hk],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hfr]⟩))
  | @loanShr_split_fresh ℓ_a ℓ_r w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_sp_snd
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ_a = ℓ
    · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
      have hne_ar : ℓ_a ≠ ℓ_r := hnot_sp_snd.1
      have hnr_w : ℓ_r ∉ w'.allLoansShr := fun hm => hdisj_sp _ List.mem_cons_self (by simp [Val.allLoansShr, hm])
      have hn_a := hnone_sub hinner hnd_v.1 hnot_sp_snd.2
      have hn_r := hnone_sub hinner hnr_w hnd_sp.1
      exact ⟨wk', wf', sp', hinner, fun _ hq => List.mem_cons_of_mem _ hq,
        .inr (.inr (.inr ⟨ℓ_r, List.mem_cons_self,
          by simp [Val.findSharedLoan?], by simp [Val.findSharedLoan?],
          by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne_ar), hn_a.1],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_ar, hn_r.2]⟩))⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
      have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
      have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
      obtain ⟨wk, wf, sp, hsub, hmem_sp, hcases⟩ := ih hnd_v.2 hnd_sp.2 hdj' hf hm' hnot_sp_snd.2
      refine ⟨wk, wf, sp, hsub, fun q hq => List.mem_cons_of_mem _ (hmem_sp q hq), ?_⟩
      have hne_rℓ : ℓ_r ≠ ℓ := Ne.symm hnot_sp_snd.1
      rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_s, hm_s, hk, hfr, hf', hkr⟩ | ⟨ℓ_s, hm_s, hf', hkr, hk, hfr⟩
      · exact .inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk],
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hf']⟩
      · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk]⟩)
      · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
        have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
        exact .inr (.inr (.inl ⟨ℓ_s, List.mem_cons_of_mem _ hm_s,
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hfr],
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hkr]⟩))
      · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
        have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
        exact .inr (.inr (.inr ⟨ℓ_s, List.mem_cons_of_mem _ hm_s,
          by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hkr],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk],
          by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hfr]⟩))

theorem embedLoans_eq_of_splits {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    {F_f F_k : FracMap}
    (hzero : ∀ ℓ ∈ v.allLoansShr, ℓ ∉ splits.map Prod.fst → F_f ℓ = none ∧ F_k ℓ = none)
    (hswap : ∀ p ∈ splits, F_f p.1 = F_k p.2 ∧ F_f p.2 = F_k p.1) :
    embedLoans F_f v_f = embedLoans F_k v_k := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => rfl
  | @sym w _ _ hplain _ _ _ =>
    have hnone : ∀ ℓ, w.containsLoanShr ℓ = Bool.false := fun ℓ => by
      cases hcs : w.containsLoanShr ℓ with
      | false => rfl
      | true =>
        have hc := Val.containsLoan_of_containsLoanShr hcs
        rw [(rb_plain_props hplain).2 ℓ] at hc; cases hc
    have hb0 := embedLoans_eq_zero (F := F_k) (w := w) (fun ℓ hc => by rw [hnone ℓ] at hc; cases hc)
    rw [hb0]
    rfl
  | left _ _ ih | right _ _ ih =>
    simp only [embedLoans]
    exact congrArg (NFrac.embedStep _) (ih hnd_v hzero hswap)
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb _ iha ihb =>
    simp only [Val.allLoansShr, List.nodup_append] at hnd_v
    simp only [embedLoans]
    have hsub_a := (srv_loansShr_characterization ha).2.2.2
    have hsub_b := (srv_loansShr_characterization hb).2.2.2
    have hzero_a : ∀ ℓ ∈ a.allLoansShr, ℓ ∉ sp_a.map Prod.fst → F_f ℓ = none ∧ F_k ℓ = none := by
      intro ℓ hm hn
      refine hzero ℓ (List.mem_append_left _ hm) fun hms => ?_
      rw [List.map_append] at hms
      rcases List.mem_append.mp hms with h1 | h2
      · exact hn h1
      · exact hnd_v.2.2 ℓ hm ℓ (hsub_b.mem h2) rfl
    have hzero_b : ∀ ℓ ∈ b.allLoansShr, ℓ ∉ sp_b.map Prod.fst → F_f ℓ = none ∧ F_k ℓ = none := by
      intro ℓ hm hn
      refine hzero ℓ (List.mem_append_right _ hm) fun hms => ?_
      rw [List.map_append] at hms
      rcases List.mem_append.mp hms with h1 | h2
      · exact hnd_v.2.2 ℓ (hsub_a.mem h1) ℓ hm rfl
      · exact hn h2
    rw [iha hnd_v.1 hzero_a (fun p hp => hswap p (List.mem_append_left _ hp)),
        ihb hnd_v.2.1 hzero_b (fun p hp => hswap p (List.mem_append_right _ hp))]
  | @loanShr_keep ℓ' w' _ _ sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    have hnot : ℓ' ∉ sp'.map Prod.fst := fun hm => hnd_v.1 ((srv_loansShr_characterization hinner).2.2.2.mem hm)
    have hFk : F_k ℓ' = none := (hzero ℓ' List.mem_cons_self hnot).2
    simp only [embedLoans, hFk, optToNFrac_none, NFrac.zero_add]
    exact ih hnd_v.2 (fun ℓ hm hn => hzero ℓ (List.mem_cons_of_mem _ hm) hn) hswap
  | @loanShr_fresh ℓ' w' _ _ sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    have hnot : ℓ' ∉ sp'.map Prod.fst := fun hm => hnd_v.1 ((srv_loansShr_characterization hinner).2.2.2.mem hm)
    have hFf : F_f ℓ' = none := (hzero ℓ' List.mem_cons_self hnot).1
    simp only [embedLoans, hFf, optToNFrac_none, NFrac.zero_add]
    exact ih hnd_v.2 (fun ℓ hm hn => hzero ℓ (List.mem_cons_of_mem _ hm) hn) hswap
  | @loanShr_split_keep ℓ_a ℓ_r w' _ _ sp' _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    have hsw := (hswap (ℓ_a, ℓ_r) List.mem_cons_self).2
    have hzero' : ∀ ℓ ∈ w'.allLoansShr, ℓ ∉ sp'.map Prod.fst → F_f ℓ = none ∧ F_k ℓ = none := by
      intro ℓ hm hn
      refine hzero ℓ (List.mem_cons_of_mem _ hm) fun hms => ?_
      rcases List.mem_cons.mp hms with rfl | hrest
      · exact hnd_v.1 hm
      · exact hn hrest
    simp only [embedLoans, hsw, ih hnd_v.2 hzero' (fun p hp => hswap p (List.mem_cons_of_mem _ hp))]
  | @loanShr_split_fresh ℓ_a ℓ_r w' _ _ sp' _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    have hsw := (hswap (ℓ_a, ℓ_r) List.mem_cons_self).1
    have hzero' : ∀ ℓ ∈ w'.allLoansShr, ℓ ∉ sp'.map Prod.fst → F_f ℓ = none ∧ F_k ℓ = none := by
      intro ℓ hm hn
      refine hzero ℓ (List.mem_cons_of_mem _ hm) fun hms => ?_
      rcases List.mem_cons.mp hms with rfl | hrest
      · exact hnd_v.1 hm
      · exact hn hrest
    simp only [embedLoans, hsw, ih hnd_v.2 hzero' (fun p hp => hswap p (List.mem_cons_of_mem _ hp))]


/-! ## Section 4: `SrvBound`, `ValMatchesLLBC`, `ShrSkelLeR`, and `EvalVal` Transport -/

/-- Generalizes `RbBound` to allow `.loanShr` wrappers in `v_f`. -/
inductive SrvBound (ρ : HLLCEnv) : Val → HLLC.Val → Prop where
  | sym {σ : SymId} {τ : Ty} {hv : HLLC.Val} (h : ρ.lookup? (symVar σ) = some hv) :
      SrvBound ρ (.sym σ τ) hv
  | lit (l : Lit) (hv : HLLC.Val) : SrvBound ρ (.lit l) hv
  | rawPtr (bi off : Nat) (τ : Ty) (hv : HLLC.Val) : SrvBound ρ (.rawPtr bi off τ) hv
  | borrowShr (ℓ : Loan) (τ : Ty) (hv : HLLC.Val) : SrvBound ρ (.borrowShr ℓ τ) hv
  | pair {a b : Val} {ha hb : HLLC.Val} :
      SrvBound ρ a ha → SrvBound ρ b hb → SrvBound ρ (.pair a b) (.pair ha hb)
  | left {a : Val} (τ : Ty) {ha : HLLC.Val} : SrvBound ρ a ha → SrvBound ρ (.left a τ) (.inl ha)
  | right {a : Val} (τ : Ty) {ha : HLLC.Val} : SrvBound ρ a ha → SrvBound ρ (.right a τ) (.inr ha)
  | loanShr (ℓ : Loan) {a : Val} {ha : HLLC.Val} : SrvBound ρ a ha → SrvBound ρ (.loanShr ℓ a) ha

theorem SrvBound.mono {ρ ρ' : HLLCEnv} {a : Val} {ha : HLLC.Val} (h : SrvBound ρ a ha)
    (hρ : ∀ σ, a.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    SrvBound ρ' a ha := by
  induction h with
  | sym h => exact .sym (by rw [hρ _ (by simp [Val.containsSym])]; exact h)
  | lit l hv => exact .lit l hv
  | rawPtr bi off τ hv => exact .rawPtr bi off τ hv
  | borrowShr ℓ τ hv => exact .borrowShr ℓ τ hv
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
      (ih₁ fun σ hc => hρ σ (by simp [Val.containsSym, hc]))
  | left τ _ ih => exact .left τ (ih fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
  | right τ _ ih => exact .right τ (ih fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun σ hc => hρ σ (by simpa [Val.containsSym] using hc))

theorem srv_bound_bind {Ω : State} {ρ : HLLCEnv} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∀ {hv : HLLC.Val}, EvalVal Ω ρ v (some hv) → ∀ ρ₀, SrvBound (bindValSymsEnv v_f hv ρ₀) v_f hv := by
  induction h with
  | lit l => intro hv _ ρ₀; exact .lit l hv
  | rawPtr bi off τ => intro hv _ ρ₀; exact .rawPtr bi off τ hv
  | borrowShr ℓ τ => intro hv _ ρ₀; exact .borrowShr ℓ τ hv
  | sym _ _ _ _ => intro hv _ ρ₀; exact .sym (by simp [bindValSymsEnv])
  | left τ _ ih =>
    intro hv hev ρ₀
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_left_inv hev
    exact .left τ (ih hev' ρ₀)
  | right τ _ ih =>
    intro hv hev ρ₀
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_right_inv hev
    exact .right τ (ih hev' ρ₀)
  | @pair a _ a_f b _ b_f _ _ _ _ hdisj iha ihb =>
    intro hv hev ρ₀
    obtain ⟨ha, hb, rfl, heva, hevb⟩ := rb_evalVal_pair_inv hev
    have h₀ := iha heva ρ₀
    have h₁ := ihb hevb (bindValSymsEnv a_f ha ρ₀)
    refine .pair (h₀.mono fun σ hcs => ?_) h₁
    refine lookup?_bindValSymsEnv_of_not_mem_allSyms b_f hb _ fun σ' hσ' heq => ?_
    rw [← symVar_inj.mp heq] at hσ'
    rcases hdisj σ with hd | hd
    · rw [hd] at hcs; cases hcs
    · rw [rb_mem_allSyms_iff, hd] at hσ'; cases hσ'
  | loanShr_keep _ ih =>
    intro hv hev ρ₀
    cases hev with | loanShr _ hw => exact ih hw ρ₀
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    intro hv hev ρ₀
    cases hev with | loanShr _ hw => exact .loanShr _ (ih hw ρ₀)

theorem srv_symWT_fresh {Ω : State} {ρ ρ' : HLLCEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hsym : ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
      ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)) :
    ∀ {hv : HLLC.Val}, EvalVal Ω ρ v (some hv) → SrvBound ρ' v_f hv →
      ∀ σ τ, valContainsSymWithTy v_f σ τ = Bool.true →
        ∃ hv', ρ'.lookup? (symVar σ) = some hv' ∧ HLLC.ValHasType [] hv' (eraseTySharp τ) := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => intro hv _ _ σ τ hcs; simp [valContainsSymWithTy] at hcs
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
      exact ih (fun σ τ h => hsym σ τ (by simpa [valContainsSymWithTy] using h)) hev' hb₀ σ τ'
        (by simpa [valContainsSymWithTy] using hcs)
  | right τ _ ih =>
    intro hv hev hb σ τ' hcs
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_right_inv hev
    cases hb with
    | right _ hb₀ =>
      exact ih (fun σ τ h => hsym σ τ (by simpa [valContainsSymWithTy] using h)) hev' hb₀ σ τ'
        (by simpa [valContainsSymWithTy] using hcs)
  | pair _ _ _ iha ihb =>
    intro hv hev hb σ τ hcs
    obtain ⟨ha, hb', rfl, heva, hevb⟩ := rb_evalVal_pair_inv hev
    cases hb with
    | pair hb₀ hb₁ =>
      simp only [valContainsSymWithTy, Bool.or_eq_true] at hcs
      rcases hcs with hcs | hcs
      · exact iha (fun σ τ h => hsym σ τ (by simp [valContainsSymWithTy, h])) heva hb₀ σ τ hcs
      · exact ihb (fun σ τ h => hsym σ τ (by simp [valContainsSymWithTy, h])) hevb hb₁ σ τ hcs
  | loanShr_keep _ ih =>
    intro hv hev hb σ τ hcs
    cases hev with | loanShr _ hw =>
      exact ih (fun σ τ h => hsym σ τ (by simpa [valContainsSymWithTy] using h)) hw hb σ τ hcs
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    intro hv hev hb σ τ hcs
    cases hev with | loanShr _ hw =>
      cases hb with | loanShr _ hb₀ =>
        exact ih (fun σ τ h => hsym σ τ (by simpa [valContainsSymWithTy] using h)) hw hb₀ σ τ
          (by simpa [valContainsSymWithTy] using hcs)

theorem ValMatchesLLBC.of_valRewrites {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {pairs : List (Loan × Loan)} (hp : ∀ p ∈ pairs, L p.2 = L p.1 ∧ S p.2 = S p.1)
    {w w' : Val} {u : LLBC.Val} {hv : HLLC.Val} (hr : ValRewrites pairs w w')
    (hm : ValMatchesLLBC L S ρ w u hv) : ValMatchesLLBC L S ρ w' u hv := by
  induction hr generalizing u hv with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _ => exact hm
  | pair _ _ iha ihb =>
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, iha hm₀, ihb hm₁⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ', hv₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', hv₀, rfl, hsz, rfl, ih hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ', hv₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', hv₀, rfl, hsz, rfl, ih hm₀⟩
  | borrowMut _ _ ih =>
    rcases hm with ⟨u₀, rfl, hm₀⟩; exact ⟨u₀, rfl, ih hm₀⟩
  | loanShr _ _ ih => exact ⟨hm.1, ih hm.2⟩
  | borrowShr_rew _ hmem =>
    rcases hm with ⟨u_s, rfl, hS⟩
    obtain ⟨hL, hS'⟩ := hp _ hmem
    exact ⟨u_s, by rw [hL], by rw [hS']; exact hS⟩
  | borrowRes_rew _ hmem =>
    rcases hm with ⟨u_s, rfl, hS⟩
    obtain ⟨hL, hS'⟩ := hp _ hmem
    exact ⟨u_s, by rw [hL], by rw [hS']; exact hS⟩

theorem ValMatchesLLBC.nested {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {w : Val} {ℓ : Loan} {p : LLBC.ValHole} {u : LLBC.Val} {hv : HLLC.Val},
      valShrNodes w ℓ p → ValMatchesLLBC L S ρ w u hv →
      ∃ u' hv', u.lookup p = some u' ∧ S ℓ = some (u', hv')
  | .loanShr ℓ₀ w₀, ℓ, p, u, hv, hn, hm => by
    rcases hn with ⟨rfl, rfl⟩ | hn
    · exact ⟨u, hv, rfl, hm.1⟩
    · exact ValMatchesLLBC.nested hn hm.2
  | .pair a b, ℓ, p, u, hv, hn, hm => by
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, _, hm₀, hm₁⟩
    rcases hn with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
    · have hlk : (LLBC.Val.pair u₀ u₁).lookup (LLBC.ValHole.here.step .fst) = some u₀ := rfl
      rw [agPrepend, llbc_lookup_append hlk q]
      exact ValMatchesLLBC.nested hq hm₀
    · have hlk : (LLBC.Val.pair u₀ u₁).lookup (LLBC.ValHole.here.step .snd) = some u₁ := rfl
      rw [agPrepend, llbc_lookup_append hlk q]
      exact ValMatchesLLBC.nested hq hm₁
  | .left a τ₁, ℓ, p, u, hv, hn, hm => by
    rcases hm with ⟨u₀, τ_llbc, _, rfl, _, _, hm₀⟩
    obtain ⟨q, rfl, hq⟩ := hn
    have hlk : (LLBC.Val.left u₀ τ_llbc).lookup (LLBC.ValHole.here.step .left) = some u₀ := rfl
    rw [agPrepend, llbc_lookup_append hlk q]
    exact ValMatchesLLBC.nested hq hm₀
  | .right a τ₀, ℓ, p, u, hv, hn, hm => by
    rcases hm with ⟨u₀, τ_llbc, _, rfl, _, _, hm₀⟩
    obtain ⟨q, rfl, hq⟩ := hn
    have hlk : (LLBC.Val.right u₀ τ_llbc).lookup (LLBC.ValHole.here.step .right) = some u₀ := rfl
    rw [agPrepend, llbc_lookup_append hlk q]
    exact ValMatchesLLBC.nested hq hm₀
  | .borrowMut ℓ' a, ℓ, p, u, hv, hn, hm => by
    rcases hm with ⟨u₀, rfl, hm₀⟩
    obtain ⟨q, rfl, hq⟩ := hn
    have hlk : (LLBC.Val.borrowMut (L ℓ') u₀).lookup (LLBC.ValHole.here.step .borrowMut) = some u₀ := rfl
    rw [agPrepend, llbc_lookup_append hlk q]
    exact ValMatchesLLBC.nested hq hm₀
  | .lit _, _, _, _, _, hn, _ | .rawPtr _ _ _, _, _, _, _, hn, _ | .bot _, _, _, _, _, hn, _ | .loanMut _ _, _, _, _, _, hn, _
  | .borrowShr _ _, _, _, _, _, hn, _ | .borrowRes _ _, _, _, _, _, hn, _
  | .sym _ _, _, _, _, _, hn, _ | .ignored _, _, _, _, _, hn, _ => by cases hn

theorem srv_valMatches_both {Ω : State} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {ρ ρ' : HLLCEnv}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : SharedReborrowVal Ω v v_k v_f splits)
    (hLS_bor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ ∧ S' ℓ = S ℓ)
    (hS_keep : ∀ ℓ, ℓ ∈ v.allLoansShr → S' ℓ = S ℓ)
    (hS_split : ∀ p ∈ splits, S' p.2 = S p.1)
    (hρ_keep : ∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hm : ValMatchesLLBC L S ρ v u_pl hv) (hb : SrvBound ρ' v_f hv) :
    ValMatchesLLBC L' S' ρ' v_k u_pl hv ∧
    ValMatchesLLBC L' S' ρ' v_f u_pl hv ∧
    (∀ ℓ w_k, v_k.findSharedLoan? ℓ = some w_k →
      ∃ u_sub hv_sub, S' ℓ = some (u_sub, hv_sub) ∧ u_sub.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L' S' ρ' w_k u_sub hv_sub) ∧
    (∀ ℓ w_f, v_f.findSharedLoan? ℓ = some w_f →
      ∃ u_sub hv_sub, S' ℓ = some (u_sub, hv_sub) ∧ u_sub.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L' S' ρ' w_f u_sub hv_sub) := by
  induction h generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ =>
    exact ⟨hm, hm, fun _ _ hf => by simp [Val.findSharedLoan?] at hf,
      fun _ _ hf => by simp [Val.findSharedLoan?] at hf⟩
  | borrowShr ℓ τ =>
    obtain ⟨hL, hS⟩ := hLS_bor ℓ (by simp [Val.containsBorrowShrRes])
    obtain ⟨u_s, hu, hs⟩ := hm
    have hm' : ValMatchesLLBC L' S' ρ' (.borrowShr ℓ τ) u_pl hv := ⟨u_s, by rw [hL]; exact hu, by rw [hS]; exact hs⟩
    exact ⟨hm', hm', fun _ _ hf => by simp [Val.findSharedLoan?] at hf,
      fun _ _ hf => by simp [Val.findSharedLoan?] at hf⟩
  | @sym w σ τ hplain _ hsize hty =>
    have hL' : ∀ ℓ, w.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc => by
      rw [(rb_plain_props hplain).2 ℓ] at hc; cases hc
    have hS' : ∀ ℓ, w.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc => by
      rw [(rb_plain_props hplain).2 ℓ] at hc; cases hc
    have hm_k := ((hm.congr_loanMap (L₁ := L') hL').congr_shrCtx (S₁ := S') hS').congr_env
      (fun σ' hc => (hρ_keep σ' hc).symm)
    cases hb with
    | sym hl =>
      have hm_f : ValMatchesLLBC L' S' ρ' (.sym σ τ) u_pl hv :=
        ⟨hl, by rw [← hty]; exact rb_plain_ownPlainValTy hplain hm, by rw [ValMatchesLLBC.sizeof_eq hm, hsize]⟩
      have hnone_k : ∀ ℓ', w.findSharedLoan? ℓ' = none := fun ℓ' =>
        rb_findSharedLoan?_none (by
          cases hcs : w.containsLoanShr ℓ' with
          | false => rfl
          | true =>
            have ht := Val.containsLoan_of_containsLoanShr hcs
            rw [(rb_plain_props hplain).2 ℓ'] at ht; cases ht)
      refine ⟨hm_k, hm_f, fun _ _ hf => ?_, fun _ _ hf => ?_⟩
      · rw [hnone_k] at hf; cases hf
      · simp [Val.findSharedLoan?] at hf
  | left τ _ ih =>
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hm₀⟩
    cases hb with | left _ hb₀ =>
      obtain ⟨hk, hf, hfk, hff⟩ := ih hLS_bor hS_keep hS_split hρ_keep hm₀ hb₀
      exact ⟨⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hk⟩, ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hf⟩, hfk, hff⟩
  | right τ _ ih =>
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hm₀⟩
    cases hb with | right _ hb₀ =>
      obtain ⟨hk, hf, hfk, hff⟩ := ih hLS_bor hS_keep hS_split hρ_keep hm₀ hb₀
      exact ⟨⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hk⟩, ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hf⟩, hfk, hff⟩
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb _ iha ihb =>
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    cases hb with | pair hb₀ hb₁ =>
      obtain ⟨hka, hfa, hfka, hffa⟩ := iha
        (fun ℓ hc => hLS_bor ℓ (by simp [Val.containsBorrowShrRes, hc]))
        (fun ℓ hm => hS_keep ℓ (by simp [Val.allLoansShr, hm]))
        (fun p hp => hS_split p (List.mem_append_left _ hp))
        (fun σ hc => hρ_keep σ (by simp [Val.containsSym, hc])) hm₀ hb₀
      obtain ⟨hkb, hfb, hfkb, hffb⟩ := ihb
        (fun ℓ hc => hLS_bor ℓ (by simp [Val.containsBorrowShrRes, hc]))
        (fun ℓ hm => hS_keep ℓ (by simp [Val.allLoansShr, hm]))
        (fun p hp => hS_split p (List.mem_append_right _ hp))
        (fun σ hc => hρ_keep σ (by simp [Val.containsSym, hc])) hm₁ hb₁
      refine ⟨⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hka, hkb⟩, ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hfa, hfb⟩,
        fun ℓ wk hf => ?_, fun ℓ wf hf => ?_⟩
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases h0 : a_k.findSharedLoan? ℓ with
        | some z => rw [h0] at hf; cases hf; exact hfka ℓ wk h0
        | none => rw [h0] at hf; exact hfkb ℓ wk hf
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases h0 : a_f.findSharedLoan? ℓ with
        | some z => rw [h0] at hf; cases hf; exact hffa ℓ wf h0
        | none => rw [h0] at hf; exact hffb ℓ wf hf
  | @loanShr_keep ℓ₀ w w_k w_f sp hinner ih =>
    have hS0 : S' ℓ₀ = S ℓ₀ := hS_keep ℓ₀ (by simp [Val.allLoansShr])
    obtain ⟨hk, hf, hfk, hff⟩ := ih hLS_bor
      (fun ℓ hm' => hS_keep ℓ (by simp [Val.allLoansShr, hm'])) hS_split hρ_keep hm.2 hb
    refine ⟨⟨by rw [hS0]; exact hm.1, hk⟩, hf, fun ℓ wk hlk => ?_, hff⟩
    simp only [Val.findSharedLoan?] at hlk
    by_cases he : ℓ₀ = ℓ
    · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
      exact ⟨u_pl, hv, by rw [hS0]; exact hm.1, hm.2.hasNoLoanShr, hk⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hlk
      exact hfk ℓ wk hlk
  | @loanShr_fresh ℓ₀ w w_k w_f sp hinner ih =>
    have hS0 : S' ℓ₀ = S ℓ₀ := hS_keep ℓ₀ (by simp [Val.allLoansShr])
    cases hb with | loanShr _ hb₀ =>
      obtain ⟨hk, hf, hfk, hff⟩ := ih hLS_bor
        (fun ℓ hm' => hS_keep ℓ (by simp [Val.allLoansShr, hm'])) hS_split hρ_keep hm.2 hb₀
      refine ⟨hk, ⟨by rw [hS0]; exact hm.1, hf⟩, hfk, fun ℓ wf hlf => ?_⟩
      simp only [Val.findSharedLoan?] at hlf
      by_cases he : ℓ₀ = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlf; subst hlf
        exact ⟨u_pl, hv, by rw [hS0]; exact hm.1, hm.2.hasNoLoanShr, hf⟩
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hlf
        exact hff ℓ wf hlf
  | @loanShr_split_keep ℓ_a ℓ_r w w_k w_f sp hinner ih =>
    have hSa : S' ℓ_a = S ℓ_a := hS_keep ℓ_a (by simp [Val.allLoansShr])
    have hSr : S' ℓ_r = S ℓ_a := hS_split (ℓ_a, ℓ_r) List.mem_cons_self
    cases hb with | loanShr _ hb₀ =>
      obtain ⟨hk, hf, hfk, hff⟩ := ih hLS_bor
        (fun ℓ hm' => hS_keep ℓ (by simp [Val.allLoansShr, hm']))
        (fun p hp => hS_split p (List.mem_cons_of_mem _ hp)) hρ_keep hm.2 hb₀
      refine ⟨⟨by rw [hSa]; exact hm.1, hk⟩, ⟨by rw [hSr]; exact hm.1, hf⟩,
        fun ℓ wk hlk => ?_, fun ℓ wf hlf => ?_⟩
      · simp only [Val.findSharedLoan?] at hlk
        by_cases he : ℓ_a = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
          exact ⟨u_pl, hv, by rw [hSa]; exact hm.1, hm.2.hasNoLoanShr, hk⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hlk
          exact hfk ℓ wk hlk
      · simp only [Val.findSharedLoan?] at hlf
        by_cases he : ℓ_r = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlf; subst hlf
          exact ⟨u_pl, hv, by rw [hSr]; exact hm.1, hm.2.hasNoLoanShr, hf⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hlf
          exact hff ℓ wf hlf
  | @loanShr_split_fresh ℓ_a ℓ_r w w_k w_f sp hinner ih =>
    have hSa : S' ℓ_a = S ℓ_a := hS_keep ℓ_a (by simp [Val.allLoansShr])
    have hSr : S' ℓ_r = S ℓ_a := hS_split (ℓ_a, ℓ_r) List.mem_cons_self
    cases hb with | loanShr _ hb₀ =>
      obtain ⟨hk, hf, hfk, hff⟩ := ih hLS_bor
        (fun ℓ hm' => hS_keep ℓ (by simp [Val.allLoansShr, hm']))
        (fun p hp => hS_split p (List.mem_cons_of_mem _ hp)) hρ_keep hm.2 hb₀
      refine ⟨⟨by rw [hSr]; exact hm.1, hk⟩, ⟨by rw [hSa]; exact hm.1, hf⟩,
        fun ℓ wk hlk => ?_, fun ℓ wf hlf => ?_⟩
      · simp only [Val.findSharedLoan?] at hlk
        by_cases he : ℓ_r = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
          exact ⟨u_pl, hv, by rw [hSr]; exact hm.1, hm.2.hasNoLoanShr, hk⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hlk
          exact hfk ℓ wk hlk
      · simp only [Val.findSharedLoan?] at hlf
        by_cases he : ℓ_a = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlf; subst hlf
          exact ⟨u_pl, hv, by rw [hSa]; exact hm.1, hm.2.hasNoLoanShr, hf⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hlf
          exact hff ℓ wf hlf

theorem shrSkelLeR_of_srv_gen {Ω : State} {r : Loan → Loan} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hr_v : ∀ ℓ ∈ v.allLoansShr, r ℓ = ℓ)
    (hr_sp : ∀ p ∈ splits, r p.2 = p.1) :
    ShrSkelLeR r v_k v ∧ ShrSkelLeR r v_f v := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨ShrSkelLeR.self_of_fix (fun _ hc => by simp [Val.containsLoanShr] at hc),
      ShrSkelLeR.self_of_fix (fun _ hc => by simp [Val.containsLoanShr] at hc)⟩
  | @sym w _ _ hplain _ _ _ =>
    refine ⟨ShrSkelLeR.self_of_fix fun ℓ hc => hr_v ℓ (Val.mem_allLoansShr_iff.mpr hc),
      ⟨fun _ _ hn => False.elim (by simp [valShrNodes] at hn),
       fun _ _ _ ht => False.elim (by simp [valShrTriples] at ht)⟩⟩
  | left τ _ ih | right τ _ ih =>
    obtain ⟨⟨hnk, htk⟩, ⟨hnf, htf⟩⟩ := ih hr_v hr_sp
    exact ⟨⟨fun ℓ p ⟨q, hq, h⟩ => ⟨q, hq, hnk _ _ h⟩, htk⟩,
      ⟨fun ℓ p ⟨q, hq, h⟩ => ⟨q, hq, hnf _ _ h⟩, htf⟩⟩
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb _ iha ihb =>
    obtain ⟨⟨hnka, htka⟩, ⟨hnfa, htfa⟩⟩ := iha
      (fun ℓ hm => hr_v ℓ (by simp [Val.allLoansShr, hm]))
      (fun p hp => hr_sp p (List.mem_append_left _ hp))
    obtain ⟨⟨hnkb, htkb⟩, ⟨hnfb, htfb⟩⟩ := ihb
      (fun ℓ hm => hr_v ℓ (by simp [Val.allLoansShr, hm]))
      (fun p hp => hr_sp p (List.mem_append_right _ hp))
    refine ⟨⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩, ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩⟩
    · rcases h with ⟨q, hq, h⟩ | ⟨q, hq, h⟩
      · exact .inl ⟨q, hq, hnka _ _ h⟩
      · exact .inr ⟨q, hq, hnkb _ _ h⟩
    · rcases h with h | h
      · exact .inl (htka _ _ _ h)
      · exact .inr (htkb _ _ _ h)
    · rcases h with ⟨q, hq, h⟩ | ⟨q, hq, h⟩
      · exact .inl ⟨q, hq, hnfa _ _ h⟩
      · exact .inr ⟨q, hq, hnfb _ _ h⟩
    · rcases h with h | h
      · exact .inl (htfa _ _ _ h)
      · exact .inr (htfb _ _ _ h)
  | @loanShr_keep ℓ' w _ _ sp' _ ih =>
    have hℓ : r ℓ' = ℓ' := hr_v ℓ' (by simp [Val.allLoansShr])
    obtain ⟨⟨hnk, htk⟩, ⟨hnf, htf⟩⟩ := ih (fun ℓ hm => hr_v ℓ (by simp [Val.allLoansShr, hm])) hr_sp
    refine ⟨⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩,
      ⟨fun ℓ p h => .inr (hnf _ _ h), fun ℓs p ℓ h => .inr (htf _ _ _ h)⟩⟩
    · rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨hℓ, rfl⟩
      · exact .inr (hnk _ _ h)
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inl ⟨hℓ, hnk _ _ hn⟩
      · exact .inr (htk _ _ _ h)
  | @loanShr_fresh ℓ' w _ _ sp' _ ih =>
    have hℓ : r ℓ' = ℓ' := hr_v ℓ' (by simp [Val.allLoansShr])
    obtain ⟨⟨hnk, htk⟩, ⟨hnf, htf⟩⟩ := ih (fun ℓ hm => hr_v ℓ (by simp [Val.allLoansShr, hm])) hr_sp
    refine ⟨⟨fun ℓ p h => .inr (hnk _ _ h), fun ℓs p ℓ h => .inr (htk _ _ _ h)⟩,
      ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩⟩
    · rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨hℓ, rfl⟩
      · exact .inr (hnf _ _ h)
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inl ⟨hℓ, hnf _ _ hn⟩
      · exact .inr (htf _ _ _ h)
  | @loanShr_split_keep ℓ_a ℓ_r w _ _ sp' _ ih =>
    have ha : r ℓ_a = ℓ_a := hr_v ℓ_a (by simp [Val.allLoansShr])
    have hr' : r ℓ_r = ℓ_a := hr_sp (ℓ_a, ℓ_r) List.mem_cons_self
    obtain ⟨⟨hnk, htk⟩, ⟨hnf, htf⟩⟩ := ih (fun ℓ hm => hr_v ℓ (by simp [Val.allLoansShr, hm]))
      (fun p hp => hr_sp p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩, ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩⟩
    · rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨ha, rfl⟩
      · exact .inr (hnk _ _ h)
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inl ⟨ha, hnk _ _ hn⟩
      · exact .inr (htk _ _ _ h)
    · rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨hr', rfl⟩
      · exact .inr (hnf _ _ h)
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inl ⟨hr', hnf _ _ hn⟩
      · exact .inr (htf _ _ _ h)
  | @loanShr_split_fresh ℓ_a ℓ_r w _ _ sp' _ ih =>
    have ha : r ℓ_a = ℓ_a := hr_v ℓ_a (by simp [Val.allLoansShr])
    have hr' : r ℓ_r = ℓ_a := hr_sp (ℓ_a, ℓ_r) List.mem_cons_self
    obtain ⟨⟨hnk, htk⟩, ⟨hnf, htf⟩⟩ := ih (fun ℓ hm => hr_v ℓ (by simp [Val.allLoansShr, hm]))
      (fun p hp => hr_sp p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩, ⟨fun ℓ p h => ?_, fun ℓs p ℓ h => ?_⟩⟩
    · rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨hr', rfl⟩
      · exact .inr (hnk _ _ h)
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inl ⟨hr', hnk _ _ hn⟩
      · exact .inr (htk _ _ _ h)
    · rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨ha, rfl⟩
      · exact .inr (hnf _ _ h)
    · rcases h with ⟨rfl, hn⟩ | h
      · exact .inl ⟨ha, hnf _ _ hn⟩
      · exact .inr (htf _ _ _ h)
theorem shrSkelLeR_of_srv {Ω : State} {ℓ₀ ℓ₁ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits)
    (hnd_sp : (splits.map Prod.snd).Nodup)
    (hfresh₁ : Ω.FreshLoan ℓ₁) (hfresh_sp : ∀ p ∈ splits, Ω.FreshLoan p.2)
    (hne_sp : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnot_fresh_v : ∀ ℓ ∈ v.allLoansShr, ¬ Ω.FreshLoan ℓ) :
    ShrSkelLeR (origLoan ℓ₀ ℓ₁ splits) v_k v ∧
    ShrSkelLeR (origLoan ℓ₀ ℓ₁ splits) v_f v :=
  shrSkelLeR_of_srv_gen h
    (fun ℓ hm => origLoan_eq_self_of_not_fresh hfresh₁ hfresh_sp (hnot_fresh_v ℓ hm))
    (fun ⟨ℓ_a, ℓ_r⟩ hp => by
      simp only [origLoan, beq_false_of_ne (hne_sp _ hp), Bool.false_eq_true, ↓reduceIte]
      exact origSplit_eq_of_mem hnd_sp hp)

theorem SharedReborrowVal.shrSkel {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits)
    (hnd_sp : (splits.map Prod.snd).Nodup)
    (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr) :
    ShrSkelLeR (splitRen splits) v_f v ∧ ShrSkelLeR (splitRen splits) v_k v :=
  (shrSkelLeR_of_srv_gen h
    (fun ℓ hm => origSplit_eq_self_of_not_mem fun hsp => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsp; exact hdisj_sp p hp hm)
    (fun ⟨_, _⟩ hp => origSplit_eq_of_mem hnd_sp hp)).symm

theorem shrSkelLeR_of_valRewrites {pairs : List (Loan × Loan)} {w w' : Val}
    (hr : ValRewrites pairs w w') : ShrSkelLeR id w' w := by
  have hnod : ∀ {a b}, ValRewrites pairs a b → ∀ ℓ p, valShrNodes b ℓ p → valShrNodes a ℓ p := by
    intro a b hab
    induction hab with
    | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _
    | borrowShr_keep _ _ | borrowRes_keep _ _ | borrowShr_rew _ _ | borrowRes_rew _ _ =>
      intro ℓ p hn; cases hn
    | pair _ _ iha ihb =>
      intro ℓ p hn
      rcases hn with ⟨q, rfl, h⟩ | ⟨q, rfl, h⟩
      · exact .inl ⟨q, rfl, iha _ _ h⟩
      · exact .inr ⟨q, rfl, ihb _ _ h⟩
    | left _ _ ih =>
      intro ℓ p hn; obtain ⟨q, rfl, h⟩ := hn; exact ⟨q, rfl, ih _ _ h⟩
    | right _ _ ih =>
      intro ℓ p hn; obtain ⟨q, rfl, h⟩ := hn; exact ⟨q, rfl, ih _ _ h⟩
    | borrowMut _ _ ih =>
      intro ℓ p hn; obtain ⟨q, rfl, h⟩ := hn; exact ⟨q, rfl, ih _ _ h⟩
    | loanShr _ _ ih =>
      intro ℓ p hn
      rcases hn with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (ih _ _ h)
  refine ⟨hnod hr, ?_⟩
  induction hr with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _
  | borrowShr_keep _ _ | borrowRes_keep _ _ | borrowShr_rew _ _ | borrowRes_rew _ _ =>
    intro ℓs p ℓ ht; cases ht
  | pair _ _ iha ihb =>
    intro ℓs p ℓ ht
    rcases ht with h | h
    · exact .inl (iha _ _ _ h)
    · exact .inr (ihb _ _ _ h)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    intro ℓs p ℓ ht; exact ih _ _ _ ht
  | loanShr _ h₀ ih =>
    intro ℓs p ℓ ht
    rcases ht with ⟨rfl, hn⟩ | h
    · exact .inl ⟨rfl, hnod h₀ _ _ hn⟩
    · exact .inr (ih _ _ _ h)

theorem SharedReborrowVal.valMatches_fresh {Ω : State} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {ρ ρ' : HLLCEnv} {v v_k v_f : Val} {splits : List (Loan × Loan)} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hb : SrvBound ρ' v_f hv)
    (hLS_bor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ ∧ S' ℓ = S ℓ)
    (hS_keep : ∀ ℓ, ℓ ∈ v.allLoansShr → S' ℓ = S ℓ)
    (hS_split : ∀ p ∈ splits, S' p.2 = S p.1)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ValMatchesLLBC L' S' ρ' v_f u_pl hv := by
  induction h generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => exact hm
  | borrowShr ℓ τ =>
    obtain ⟨hL, hS⟩ := hLS_bor ℓ (by simp [Val.containsBorrowShrRes])
    obtain ⟨u_s, hu, hs⟩ := hm
    exact ⟨u_s, by rw [hL]; exact hu, by rw [hS]; exact hs⟩
  | @sym w σ τ hplain _ hsize hty =>
    cases hb with | sym hl =>
      exact ⟨hl, by rw [← hty]; exact rb_plain_ownPlainValTy hplain hm,
        by rw [ValMatchesLLBC.sizeof_eq hm, hsize]⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hm₀⟩
    cases hb with | left _ hb₀ =>
      exact ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, ih hb₀ hLS_bor hS_keep hS_split hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hm₀⟩
    cases hb with | right _ hb₀ =>
      exact ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, ih hb₀ hLS_bor hS_keep hS_split hm₀⟩
  | pair _ _ _ iha ihb =>
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    cases hb with | pair hb₀ hb₁ =>
      exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl,
        iha hb₀ (fun ℓ hc => hLS_bor ℓ (by simp [Val.containsBorrowShrRes, hc]))
          (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
          (fun p hp => hS_split p (List.mem_append_left _ hp)) hm₀,
        ihb hb₁ (fun ℓ hc => hLS_bor ℓ (by simp [Val.containsBorrowShrRes, hc]))
          (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
          (fun p hp => hS_split p (List.mem_append_right _ hp)) hm₁⟩
  | loanShr_keep _ ih =>
    exact ih hb hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h])) hS_split hm.2
  | @loanShr_fresh ℓ₀ _ _ _ _ _ ih =>
    cases hb with | loanShr _ hb₀ =>
      exact ⟨by rw [hS_keep ℓ₀ (by simp [Val.allLoansShr])]; exact hm.1,
        ih hb₀ hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h])) hS_split hm.2⟩
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hb with | loanShr _ hb₀ =>
      exact ⟨by rw [hS_split (ℓ_a, ℓ_r) List.mem_cons_self]; exact hm.1,
        ih hb₀ hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
          (fun p hp => hS_split p (List.mem_cons_of_mem _ hp)) hm.2⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hb with | loanShr _ hb₀ =>
      exact ⟨by rw [hS_keep ℓ_a (by simp [Val.allLoansShr])]; exact hm.1,
        ih hb₀ hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
          (fun p hp => hS_split p (List.mem_cons_of_mem _ hp)) hm.2⟩

theorem SharedReborrowVal.valMatches_keep {Ω : State} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {ρ ρ' : HLLCEnv} {v v_k v_f : Val} {splits : List (Loan × Loan)} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : SharedReborrowVal Ω v v_k v_f splits)
    (hLS_bor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ ∧ S' ℓ = S ℓ)
    (hS_keep : ∀ ℓ, ℓ ∈ v.allLoansShr → S' ℓ = S ℓ)
    (hS_split : ∀ p ∈ splits, S' p.2 = S p.1)
    (hρ_keep : ∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ValMatchesLLBC L' S' ρ' v_k u_pl hv := by
  induction h generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => exact hm
  | borrowShr ℓ τ =>
    obtain ⟨hL, hS⟩ := hLS_bor ℓ (by simp [Val.containsBorrowShrRes])
    obtain ⟨u_s, hu, hs⟩ := hm
    exact ⟨u_s, by rw [hL]; exact hu, by rw [hS]; exact hs⟩
  | @sym w _ _ hplain _ _ _ =>
    have hL' : ∀ ℓ, w.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc => by
      rw [(rb_plain_props hplain).2 ℓ] at hc; cases hc
    have hS' : ∀ ℓ, w.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc => by
      rw [(rb_plain_props hplain).2 ℓ] at hc; cases hc
    exact ((hm.congr_loanMap (L₁ := L') hL').congr_shrCtx (S₁ := S') hS').congr_env
      (fun σ' hc => (hρ_keep σ' hc).symm)
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, ih hLS_bor hS_keep hS_split hρ_keep hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, ih hLS_bor hS_keep hS_split hρ_keep hm₀⟩
  | pair _ _ _ iha ihb =>
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl,
      iha (fun ℓ hc => hLS_bor ℓ (by simp [Val.containsBorrowShrRes, hc]))
        (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
        (fun p hp => hS_split p (List.mem_append_left _ hp))
        (fun σ hc => hρ_keep σ (by simp [Val.containsSym, hc])) hm₀,
      ihb (fun ℓ hc => hLS_bor ℓ (by simp [Val.containsBorrowShrRes, hc]))
        (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
        (fun p hp => hS_split p (List.mem_append_right _ hp))
        (fun σ hc => hρ_keep σ (by simp [Val.containsSym, hc])) hm₁⟩
  | @loanShr_keep ℓ₀ _ _ _ _ _ ih =>
    exact ⟨by rw [hS_keep ℓ₀ (by simp [Val.allLoansShr])]; exact hm.1,
      ih hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h])) hS_split hρ_keep hm.2⟩
  | loanShr_fresh _ ih =>
    exact ih hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h])) hS_split hρ_keep hm.2
  | @loanShr_split_keep ℓ_a _ _ _ _ _ _ ih =>
    exact ⟨by rw [hS_keep ℓ_a (by simp [Val.allLoansShr])]; exact hm.1,
      ih hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
        (fun p hp => hS_split p (List.mem_cons_of_mem _ hp)) hρ_keep hm.2⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    exact ⟨by rw [hS_split (ℓ_a, ℓ_r) List.mem_cons_self]; exact hm.1,
      ih hLS_bor (fun ℓ h => hS_keep ℓ (by simp [Val.allLoansShr, h]))
        (fun p hp => hS_split p (List.mem_cons_of_mem _ hp)) hρ_keep hm.2⟩



/-! ## Section 5: Agreement Plumbing, Pure Address Witnesses, and `B2` -/

section SharedAddrAndB2

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem NodesAddrAgree.child_fst {L : Loan → LLBC.Loan} {a : PL.Addr} {u₀ u₁ : LLBC.Val}
    {w₀ w₁ : Val} :
    NodesAddrAgree (GF := GF) L a (.pair u₀ u₁) (valShrNodes (.pair w₀ w₁)) ⊢
      NodesAddrAgree L a u₀ (valShrNodes w₀) := by
  unfold NodesAddrAgree
  iintro #H; imodintro; iintro %ℓ %q %a' %hN #Hq
  have hu : (LLBC.Val.pair u₀ u₁).lookup (LLBC.ValHole.here.step .fst) = some u₀ := rfl
  ihave #Hj := hasShrHoleAddr_join (GF := GF) (a_root := a) (a_P := a) hu q $$ [] Hq
  · dsimp only [LLBC.Iris.HasShrHoleAddr]; ipureintro; rfl
  iapply H $$ %ℓ %((LLBC.ValHole.here.step .fst).append q) %a' [] Hj
  ipureintro; exact .inl ⟨q, rfl, hN⟩

theorem NodesAddrAgree.child_snd {L : Loan → LLBC.Loan} {a : PL.Addr} {u₀ u₁ : LLBC.Val}
    {w₀ w₁ : Val} :
    NodesAddrAgree (GF := GF) L a (.pair u₀ u₁) (valShrNodes (.pair w₀ w₁)) ⊢
      NodesAddrAgree L (a.shift u₀.sizeof) u₁ (valShrNodes w₁) := by
  unfold NodesAddrAgree
  iintro #H; imodintro; iintro %ℓ %q %a' %hN #Hq
  have hu : (LLBC.Val.pair u₀ u₁).lookup (LLBC.ValHole.here.step .snd) = some u₁ := rfl
  ihave #Hj := hasShrHoleAddr_join (GF := GF) (a_root := a) (a_P := a.shift u₀.sizeof) hu q $$ [] Hq
  · dsimp only [LLBC.Iris.HasShrHoleAddr, LLBC.Val.lookup]
    iexists a; ipureintro; exact ⟨rfl, rfl⟩
  iapply H $$ %ℓ %((LLBC.ValHole.here.step .snd).append q) %a' [] Hj
  ipureintro; exact .inr ⟨q, rfl, hN⟩

theorem NodesAddrAgree.child_left {L : Loan → LLBC.Loan} {a : PL.Addr} {u₀ : LLBC.Val} {τ₁ : LLBC.Ty}
    {w₀ : Val} {τ : Ty} :
    NodesAddrAgree (GF := GF) L a (.left u₀ τ₁) (valShrNodes (.left w₀ τ)) ⊢
      NodesAddrAgree L (a.shift 1) u₀ (valShrNodes w₀) := by
  unfold NodesAddrAgree
  iintro #H; imodintro; iintro %ℓ %q %a' %hN #Hq
  have hu : (LLBC.Val.left u₀ τ₁).lookup (LLBC.ValHole.here.step .left) = some u₀ := rfl
  ihave #Hj := hasShrHoleAddr_join (GF := GF) (a_root := a) (a_P := a.shift 1) hu q $$ [] Hq
  · dsimp only [LLBC.Iris.HasShrHoleAddr]; iexists a; ipureintro; exact ⟨rfl, rfl⟩
  iapply H $$ %ℓ %((LLBC.ValHole.here.step .left).append q) %a' [] Hj
  ipureintro; exact ⟨q, rfl, hN⟩

theorem NodesAddrAgree.child_right {L : Loan → LLBC.Loan} {a : PL.Addr} {u₀ : LLBC.Val} {τ₀ : LLBC.Ty}
    {w₀ : Val} {τ : Ty} :
    NodesAddrAgree (GF := GF) L a (.right u₀ τ₀) (valShrNodes (.right w₀ τ)) ⊢
      NodesAddrAgree L (a.shift 1) u₀ (valShrNodes w₀) := by
  unfold NodesAddrAgree
  iintro #H; imodintro; iintro %ℓ %q %a' %hN #Hq
  have hu : (LLBC.Val.right u₀ τ₀).lookup (LLBC.ValHole.here.step .right) = some u₀ := rfl
  ihave #Hj := hasShrHoleAddr_join (GF := GF) (a_root := a) (a_P := a.shift 1) hu q $$ [] Hq
  · dsimp only [LLBC.Iris.HasShrHoleAddr]; iexists a; ipureintro; exact ⟨rfl, rfl⟩
  iapply H $$ %ℓ %((LLBC.ValHole.here.step .right).append q) %a' [] Hj
  ipureintro; exact ⟨q, rfl, hN⟩

theorem NodesAddrAgree.child_loanShr {L : Loan → LLBC.Loan} {a : PL.Addr} {u : LLBC.Val}
    {ℓ₀ : Loan} {w : Val} :
    NodesAddrAgree (GF := GF) L a u (valShrNodes (.loanShr ℓ₀ w)) ⊢
      NodesAddrAgree L a u (valShrNodes w) := by
  unfold NodesAddrAgree
  iintro #H; imodintro; iintro %ℓ %p %a' %hN #Hp
  iapply H $$ %ℓ %p %a' [] Hp
  ipureintro; exact .inr hN

theorem NodesAddrAgree.transfer {L L' : Loan → LLBC.Loan} {a : PL.Addr} {u : LLBC.Val}
    {N N' : Loan → LLBC.ValHole → Prop}
    (h : ∀ ℓ' p, N' ℓ' p → ∃ ℓ, N ℓ p ∧ L' ℓ' = L ℓ) :
    NodesAddrAgree (GF := GF) L a u N ⊢ NodesAddrAgree L' a u N' := by
  unfold NodesAddrAgree
  iintro #H; imodintro; iintro %ℓ' %p %a' %hN' #Hh
  obtain ⟨ℓ, hN, hL⟩ := h ℓ' p hN'
  rw [hL]
  iapply H $$ %ℓ %p %a' [] Hh
  ipureintro; exact hN

theorem TriplesAddrAgree.at_root {L : Loan → LLBC.Loan} {S : ShrCtx}
    {R : Loan → LLBC.ValHole → Loan → Prop} {ℓ₀ : Loan} {a : PL.Addr} {u : LLBC.Val} {hv : HLLC.Val}
    (hS : S ℓ₀ = some (u, hv)) :
    TriplesAddrAgree (GF := GF) L S R ∗ (L ℓ₀ ↦addr a) ⊢
      NodesAddrAgree L a u (fun ℓ p => R ℓ₀ p ℓ) := by
  unfold TriplesAddrAgree NodesAddrAgree
  iintro ⟨#HT, #Ha⟩; imodintro; iintro %ℓ %p %a' %hR #Hh
  iapply HT $$ %ℓ₀ %ℓ %p %a %a' %u %hv [] Ha Hh
  ipureintro; exact ⟨hR, hS⟩

def noBorrowMutStep : LLBC.ValHole → Bool
  | .here => Bool.true
  | .step _ .borrowMut => Bool.false
  | .step q _ => noBorrowMutStep q

theorem hasShrHoleAddr_exists_of_noBorrowMut {a : PL.Addr} {u u' : LLBC.Val} {p : LLBC.ValHole}
    (hlook : u.lookup p = some u') (hnb : noBorrowMutStep p = Bool.true) :
    ⊢@{IProp GF} ∃ a', LLBC.Iris.HasShrHoleAddr a u p a' ∗ HasShrHoleAddrs a u p a' := by
  induction p generalizing u' with
  | here =>
    iexists a; isplit <;> (dsimp only [LLBC.Iris.HasShrHoleAddr, HasShrHoleAddrs]; ipureintro; rfl)
  | step q δ ih =>
    cases δ with
    | borrowMut => simp [noBorrowMutStep] at hnb
    | fst | loanShr | loc =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      exact ih ‹_› hnb
    | snd =>
      simp only [LLBC.Val.lookup] at hlook
      cases hq : u.lookup q with
      | none => rw [hq] at hlook; cases hlook
      | some w =>
        cases w with
        | pair v₀ v₁ =>
          rw [hq] at hlook; cases hlook
          icases ih hq hnb with ⟨%a₀, #H1, #H2⟩
          iexists (a₀.shift v₀.sizeof)
          isplit
          · dsimp only [LLBC.Iris.HasShrHoleAddr]; rw [hq]; iexists a₀; isplit; · iexact H1
            · ipureintro; rfl
          · dsimp only [HasShrHoleAddrs]; rw [hq]; iexists a₀; isplit; · iexact H2
            · ipureintro; rfl
        | _ => rw [hq] at hlook; cases hlook
    | left | right =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      icases ih ‹_› hnb with ⟨%a₀, #H1, #H2⟩
      iexists (a₀.shift 1)
      isplit
      · dsimp only [LLBC.Iris.HasShrHoleAddr]; iexists a₀; isplit; · iexact H1
        · ipureintro; rfl
      · dsimp only [HasShrHoleAddrs]; iexists a₀; isplit; · iexact H2
        · ipureintro; rfl

/-- **Lemma B2 (`shrValCellsN_embedLoans_equiv`)**: for any borrowMut-free `w` matching `(u, hv)`,
    given `NodesAddrAgree L a u (valShrNodes w)`, the embedded fractional cells `embedLoans F w` at
    `a` are equivalent to the separating conjunction of `optShrTok` over `w.allLoansShr`. -/
theorem shrValCellsN_embedLoans_equiv {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    (F : FracMap) (w : Val) {a : PL.Addr} {u : LLBC.Val} {hv : HLLC.Val}
    (hnb : valNoBorrowMutNode w = Bool.true) (hm : ValMatchesLLBC L S ρ w u hv) :
    NodesAddrAgree (GF := GF) L a u (valShrNodes w) ⊢
      (shrValCellsN (embedLoans F w) a u ∗-∗ [∗list] ℓ ∈ w.allLoansShr, optShrTok L S ℓ (F ℓ)) := by
  induction w generalizing a u hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    iintro _
    have hz := shrValCellsN_zero (GF := GF) a u
    simp only [embedLoans, Val.allLoansShr]
    isplit
    · iintro Hc; iapply BI.BigSepL.bigSepL_nil.mpr; iapply hz.mp $$ Hc
    · iintro Hl; iapply hz.mpr; iapply BI.BigSepL.bigSepL_nil.mp $$ Hl
  | borrowMut _ _ => simp [valNoBorrowMutNode] at hnb
  | left w₀ τ ih =>
    rcases hm with ⟨u₀, τ_llbc, _, rfl, _, _, hm₀⟩
    simp only [valNoBorrowMutNode] at hnb
    iintro #Hna
    have hc := shrValCellsN_embedStep_left (GF := GF) (embedLoans F w₀) a u₀ τ_llbc
    ihave Hih := ih hnb hm₀ $$ [Hna]
    · iapply NodesAddrAgree.child_left $$ Hna
    simp only [embedLoans, Val.allLoansShr]
    isplit
    · iintro Hc
      ihave Hmp : shrValCellsN (embedLoans F w₀) (a.shift 1) u₀ -∗
          ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) $$ [Hih]
      · iapply BI.and_elim_l $$ Hih
      iapply Hmp; iapply hc.mp $$ Hc
    · iintro Hl
      ihave Hmpr : ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) -∗
          shrValCellsN (embedLoans F w₀) (a.shift 1) u₀ $$ [Hih]
      · iapply BI.and_elim_r $$ Hih
      iapply hc.mpr; iapply Hmpr $$ Hl
  | right w₀ τ ih =>
    rcases hm with ⟨u₀, τ_llbc, _, rfl, _, _, hm₀⟩
    simp only [valNoBorrowMutNode] at hnb
    iintro #Hna
    have hc := shrValCellsN_embedStep_right (GF := GF) (embedLoans F w₀) a u₀ τ_llbc
    ihave Hih := ih hnb hm₀ $$ [Hna]
    · iapply NodesAddrAgree.child_right $$ Hna
    simp only [embedLoans, Val.allLoansShr]
    isplit
    · iintro Hc
      ihave Hmp : shrValCellsN (embedLoans F w₀) (a.shift 1) u₀ -∗
          ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) $$ [Hih]
      · iapply BI.and_elim_l $$ Hih
      iapply Hmp; iapply hc.mp $$ Hc
    · iintro Hl
      ihave Hmpr : ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) -∗
          shrValCellsN (embedLoans F w₀) (a.shift 1) u₀ $$ [Hih]
      · iapply BI.and_elim_r $$ Hih
      iapply hc.mpr; iapply Hmpr $$ Hl
  | pair w₀ w₁ ih₀ ih₁ =>
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    simp only [valNoBorrowMutNode, Bool.and_eq_true] at hnb
    iintro #Hna
    ihave H0 := ih₀ hnb.1 hm₀ $$ [Hna]
    · iapply NodesAddrAgree.child_fst $$ Hna
    ihave H1 := ih₁ hnb.2 hm₁ $$ [Hna]
    · iapply NodesAddrAgree.child_snd $$ Hna
    have hadd := shrValCellsN_add (GF := GF)
      (NFrac.embedStep .fst (embedLoans F w₀)) (NFrac.embedStep .snd (embedLoans F w₁)) a (.pair u₀ u₁)
    have hfst := shrValCellsN_embedStep_fst (GF := GF) (embedLoans F w₀) a u₀ u₁
    have hsnd := shrValCellsN_embedStep_snd (GF := GF) (embedLoans F w₁) a u₀ u₁
    simp only [embedLoans, Val.allLoansShr]
    isplit
    · iintro Hc
      icases hadd.mp $$ Hc with ⟨Hc₀, Hc₁⟩
      iapply BI.BigSepL.bigSepL_append.mpr
      isplitl [Hc₀ H0]
      · ihave H0mp : shrValCellsN (embedLoans F w₀) a u₀ -∗
            ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) $$ [H0]
        · iapply BI.and_elim_l $$ H0
        iapply H0mp; iapply hfst.mp $$ Hc₀
      · ihave H1mp : shrValCellsN (embedLoans F w₁) (a.shift u₀.sizeof) u₁ -∗
            ([∗list] ℓ ∈ w₁.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) $$ [H1]
        · iapply BI.and_elim_l $$ H1
        iapply H1mp; iapply hsnd.mp $$ Hc₁
    · iintro Hl
      icases BI.BigSepL.bigSepL_append.mp $$ Hl with ⟨Hl₀, Hl₁⟩
      iapply hadd.mpr
      isplitl [Hl₀ H0]
      · ihave H0mpr : ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) -∗
            shrValCellsN (embedLoans F w₀) a u₀ $$ [H0]
        · iapply BI.and_elim_r $$ H0
        iapply hfst.mpr; iapply H0mpr $$ Hl₀
      · ihave H1mpr : ([∗list] ℓ ∈ w₁.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) -∗
            shrValCellsN (embedLoans F w₁) (a.shift u₀.sizeof) u₁ $$ [H1]
        · iapply BI.and_elim_r $$ H1
        iapply hsnd.mpr; iapply H1mpr $$ Hl₁
  | loanShr ℓ₀ w₀ ih =>
    simp only [valNoBorrowMutNode] at hnb
    iintro #Hna
    have haddr_lem : NodesAddrAgree (GF := GF) L a u (valShrNodes (.loanShr ℓ₀ w₀)) ⊢ (L ℓ₀ ↦addr a) := by
      unfold NodesAddrAgree
      iintro #H
      iapply H $$ %ℓ₀ %.here %a
      · ipureintro; exact .inl ⟨rfl, rfl⟩
      · dsimp only [LLBC.Iris.HasShrHoleAddr]; ipureintro; rfl
    ihave #Haddr := haddr_lem $$ Hna
    ihave Htok := (optShrTok_cells_equiv (GF := GF) L S ℓ₀ a u hv (F ℓ₀)) $$ Haddr %hm.1
    ihave Hih := ih hnb hm.2 $$ [Hna]
    · iapply NodesAddrAgree.child_loanShr $$ Hna
    have hadd := shrValCellsN_add (GF := GF) (optToNFrac (F ℓ₀)) (embedLoans F w₀) a u
    simp only [embedLoans, Val.allLoansShr]
    isplit
    · iintro Hc
      icases hadd.mp $$ Hc with ⟨Hhd, Htl⟩
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hhd Htok]
      · ihave Htmpr : shrValCellsN (optToNFrac (F ℓ₀)) a u -∗ optShrTok (GF := GF) L S ℓ₀ (F ℓ₀) $$ [Htok]
        · iapply BI.and_elim_r $$ Htok
        iapply Htmpr $$ Hhd
      · ihave Hmp : shrValCellsN (embedLoans F w₀) a u -∗
            ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) $$ [Hih]
        · iapply BI.and_elim_l $$ Hih
        iapply Hmp $$ Htl
    · iintro Hl
      icases BI.BigSepL.bigSepL_cons.mp $$ Hl with ⟨Hhd, Htl⟩
      iapply hadd.mpr
      isplitl [Hhd Htok]
      · ihave Htmp : optShrTok (GF := GF) L S ℓ₀ (F ℓ₀) -∗ shrValCellsN (optToNFrac (F ℓ₀)) a u $$ [Htok]
        · iapply BI.and_elim_l $$ Htok
        iapply Htmp $$ Hhd
      · ihave Hmpr : ([∗list] ℓ ∈ w₀.allLoansShr, optShrTok (GF := GF) L S ℓ (F ℓ)) -∗
            shrValCellsN (embedLoans F w₀) a u $$ [Hih]
        · iapply BI.and_elim_r $$ Hih
        iapply Hmpr $$ Htl

theorem shrTokBag_eq_bigSepL {L : Loan → LLBC.Loan} {S : ShrCtx} (F : FracMap) (ls : List Loan) :
    shrTokBag (GF := GF) L S F ls ⊣⊢ [∗list] ℓ ∈ ls, optShrTok L S ℓ (F ℓ) := by
  induction ls with
  | nil => exact BI.BigSepL.bigSepL_nil.symm
  | cons ℓ ls ih =>
    dsimp only [shrTokBag]
    exact (BI.sep_congr .rfl ih).trans (BI.BigSepL.bigSepL_cons (Φ := fun _ ℓ => optShrTok L S ℓ (F ℓ))).symm

end SharedAddrAndB2

/-! ## Section 6: Multi-Pair `RewriteBorrowShrList`, Pool Prep, and `EvalVal` Transport (`A4`) -/

/-- Multi-pair aggregate borrow-fraction accounting across `splits : List (Loan × Loan)`. -/
inductive rbAcctList : List (Loan × Loan) → FracMap → FracMap → Prop where
  | nil (T : FracMap) : rbAcctList [] T T
  | cons {ℓ_a ℓ_r : Loan} {rest : List (Loan × Loan)} {T₀ T₁ T₂ : FracMap} :
      rbAcct ℓ_a ℓ_r T₀ T₁ → rbAcctList rest T₁ T₂ → rbAcctList ((ℓ_a, ℓ_r) :: rest) T₀ T₂

theorem rb_rewrite_list_steps {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {LE : Ident → FracMap} {FR : AbsId → FracMap}
    {splits : List (Loan × Loan)} {Ωa Ωb : State}
    (hrew : RewriteBorrowShrList splits Ωa Ωb)
    (hpairs : ∀ p ∈ splits, p.2 ≠ p.1 ∧ L p.2 = L p.1 ∧ S p.2 = S p.1) :
    ∀ (FE : Ident → FracMap) (FO : AbsId → FracMap), (Ωa.abs.map RegionAbs.absId).Nodup →
      ([∗map] id ↦ v ∈ Ωa.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id v) ∗
        OwnAbsList E prog_hllc L S ρ FR FO Ωa.abs ⊢
      ∃ FE' FO', ⌜Ωb.abs.map RegionAbs.absId = Ωa.abs.map RegionAbs.absId ∧
          foldEnvFrac Ωb.env LE = foldEnvFrac Ωa.env LE ∧
          rbAcctList splits (FracMap.add (foldEnvFrac Ωa.env FE) (foldAbsFrac Ωa.abs FO))
            (FracMap.add (foldEnvFrac Ωb.env FE') (foldAbsFrac Ωb.abs FO'))⌝ ∗
        ([∗map] id ↦ v ∈ Ωb.env, OwnIdEntry L S ρ uMap bMap FE' LE id v) ∗
        OwnAbsList E prog_hllc L S ρ FR FO' Ωb.abs := by
  induction hrew with
  | nil Ω =>
    intro FE FO _
    iintro ⟨Henv, Habs⟩; iexists FE, FO
    isplitl []; · ipureintro; exact ⟨rfl, rfl, .nil _⟩
    iframe Henv Habs
  | @cons ℓ_a ℓ_r rest Ω₀ Ω₁ Ω₂ hstep _ ih =>
    intro FE FO hnd
    have hp0 := hpairs (ℓ_a, ℓ_r) List.mem_cons_self
    have hrew_res := rb_rewriteBorrowShr_toRes hstep
    iintro H
    icases (rb_rewrite_steps hp0.1 hp0.2.1 hp0.2.2 hrew_res FE FO hnd) $$ H with
      ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    have hle₁ : foldEnvFrac Ω₁.env LE = foldEnvFrac Ω₀.env LE := rb_rewrite_foldEnv hrew_res LE
    icases (ih (fun p hp => hpairs p (List.mem_cons_of_mem _ hp)) FE₁ FO₁ hnd₁) $$ [Henv₁ Habs₁] with
      ⟨%FE₂, %FO₂, ⟨%hid₂, %hle₂, %hacc₂⟩, Henv₂, Habs₂⟩
    · iframe Henv₁ Habs₁
    iexists FE₂, FO₂
    isplitl []
    · ipureintro; exact ⟨hid₂.trans hid₁, hle₂.trans hle₁, .cons hacc₁ hacc₂⟩
    · iframe Henv₂ Habs₂

theorem rbAcctList_disjoint {splits : List (Loan × Loan)} {T₀ T_end : FracMap}
    (hacct : rbAcctList splits T₀ T_end)
    (hnd_fst : (splits.map Prod.fst).Nodup) (hnd_snd : (splits.map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ splits, ∀ p₂ ∈ splits, p₁.2 ≠ p₂.1)
    (hnone : ∀ p ∈ splits, T₀ p.2 = none) :
    (∀ p ∈ splits, optQpAdd (T_end p.1) (T_end p.2) = T₀ p.1) ∧
    (∀ ℓ, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd → T_end ℓ = T₀ ℓ) := by
  induction hacct with
  | nil _ => exact ⟨fun _ hp => False.elim (List.not_mem_nil hp), fun _ _ _ => rfl⟩
  | @cons ℓ_a ℓ_r rest T₀ T₁ T₂ hstep hrest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd_fst hnd_snd
    have hdisj' : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
      hdisj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
    have hne_ar : ℓ_a ≠ ℓ_r := Ne.symm (hdisj _ List.mem_cons_self _ List.mem_cons_self)
    have hr_not_fst : ℓ_r ∉ rest.map Prod.fst := fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact hdisj _ List.mem_cons_self p (List.mem_cons_of_mem _ hp) hpe.symm
    have ha_not_snd : ℓ_a ∉ rest.map Prod.snd := fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact hdisj p (List.mem_cons_of_mem _ hp) _ List.mem_cons_self hpe
    have hnone' : ∀ p ∈ rest, T₁ p.2 = none := fun p hp => by
      have hne_a : p.2 ≠ ℓ_a := fun h => ha_not_snd (h ▸ List.mem_map.mpr ⟨_, hp, rfl⟩)
      have hne_r : p.2 ≠ ℓ_r := fun h => hnd_snd.1 (h ▸ List.mem_map.mpr ⟨_, hp, rfl⟩)
      rw [hstep.1 p.2 hne_a hne_r]; exact hnone p (List.mem_cons_of_mem _ hp)
    obtain ⟨ih1, ih2⟩ := ih hnd_fst.2 hnd_snd.2 hdisj' hnone'
    refine ⟨fun p hp => ?_, fun ℓ hf hs => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · rw [ih2 _ hnd_fst.1 ha_not_snd, ih2 _ hr_not_fst hnd_snd.1, hstep.2,
          hnone _ List.mem_cons_self, optQpAdd_none_right]
      · have hp1a : p.1 ≠ ℓ_a := fun h => hnd_fst.1 (h ▸ List.mem_map.mpr ⟨_, hp', rfl⟩)
        have hp1r : p.1 ≠ ℓ_r := fun h => hr_not_fst (h ▸ List.mem_map.mpr ⟨_, hp', rfl⟩)
        rw [ih1 p hp', hstep.1 p.1 hp1a hp1r]
    · simp only [List.map_cons, List.mem_cons, not_or] at hf hs
      rw [ih2 ℓ hf.2 hs.2, hstep.1 ℓ hf.1 hs.1]

theorem srv_evalVal_transport {Ω_l Ω_o : State} {ρ ρ' : HLLCEnv} {pairs : List (Loan × Loan)}
    (hfind : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option HLLC.Val},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalVal Ω_l ρ w hv? →
      ∃ w_d, Ω_o.findSharedLoanVal? ℓ_d = some w_d ∧
        (ValRewrites pairs w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites pairs w_k w_d ∨
            (∃ hv, hv? = some hv ∧ SrvBound ρ' w_f hv ∧ ValRewrites pairs w_f w_d))))
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ∀ {z : Val} {hv? : Option HLLC.Val}, (∀ σ, z.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ) →
      EvalVal Ω_l ρ z hv? →
      (∀ z', ValRewrites pairs z z' → EvalVal Ω_o ρ' z' hv?) ∧
      (∀ z_k z_f sp, SharedReborrowVal Ω_l z z_k z_f sp →
        (∀ z_k', ValRewrites pairs z_k z_k' → EvalVal Ω_o ρ' z_k' hv?) ∧
        (∀ hv, hv? = some hv → SrvBound ρ' z_f hv →
          ∀ z_f', ValRewrites pairs z_f z_f' → EvalVal Ω_o ρ' z_f' (some hv))) := by
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; exact .lit l
    · cases hs with
      | lit => cases hr; exact .lit l
      | sym hplain _ _ _ =>
        cases hr; exact .lit l
    · cases hs with
      | lit => cases hhv; cases hr; exact .lit l
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | rawPtr bi off τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; exact .rawPtr bi off τ
    · cases hs with
      | rawPtr => cases hr; exact .rawPtr bi off τ
      | sym _ _ _ _ => cases hr; exact .rawPtr bi off τ
    · cases hs with
      | rawPtr => cases hhv; cases hr; exact .rawPtr bi off τ
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | sym σ' τ' =>
    have hnf : ¬ Ω_l.FreshSym σ' := hns σ' (by simp [Val.containsSym])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; rw [← hρ σ' hnf]; exact .sym σ' τ'
    · cases hs with | sym _ _ _ _ => cases hr; rw [← hρ σ' hnf]; exact .sym σ' τ'
    · cases hs with | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | bot τ | loanMut _ τ | ignored τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr <;> constructor
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hhv
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    obtain ⟨ih0a, ih0b⟩ := ih₀ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    obtain ⟨ih1a, ih1b⟩ := ih₁ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with | pair r₀ r₁ => exact .pair (ih0a _ r₀) (ih1a _ r₁)
    · cases hs with
      | pair hs₀ hs₁ _ =>
        cases hr with | pair r₀ r₁ => exact .pair ((ih0b _ _ _ hs₀).1 _ r₀) ((ih1b _ _ _ hs₁).1 _ r₁)
      | sym hplain _ _ _ =>
        cases hr with | pair r₀ r₁ => exact .pair (ih0a _ r₀) (ih1a _ r₁)
    · cases hs with
      | pair hs₀ hs₁ _ =>
        cases hb with | pair hb₀ hb₁ =>
          cases hv₀? with
          | none => simp [pairHLLCOpt] at hhv
          | some a =>
            cases hv₁? with
            | none => simp [pairHLLCOpt] at hhv
            | some b =>
              simp only [pairHLLCOpt, Option.some.injEq, HLLC.Val.pair.injEq] at hhv
              obtain ⟨rfl, rfl⟩ := hhv
              cases hr with | pair r₀ r₁ =>
                exact .pair ((ih0b _ _ _ hs₀).2 _ rfl hb₀ _ r₀) ((ih1b _ _ _ hs₁).2 _ rfl hb₁ _ r₁)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @left w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with | left _ r => exact .left τ (iha _ r)
    · cases hs with
      | left _ hs₀ => cases hr with | left _ r => exact .left τ ((ihb _ _ _ hs₀).1 _ r)
      | sym _ _ _ _ => cases hr with | left _ r => exact .left τ (iha _ r)
    · cases hs with
      | left _ hs₀ =>
        cases hb with | left _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq, HLLC.Val.inl.injEq] at hhv; subst hhv
            cases hr with | left _ r => exact .left τ ((ihb _ _ _ hs₀).2 _ rfl hb₀ _ r)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @right w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with | right _ r => exact .right τ (iha _ r)
    · cases hs with
      | right _ hs₀ => cases hr with | right _ r => exact .right τ ((ihb _ _ _ hs₀).1 _ r)
      | sym _ _ _ _ => cases hr with | right _ r => exact .right τ (iha _ r)
    · cases hs with
      | right _ hs₀ =>
        cases hb with | right _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq, HLLC.Val.inr.injEq] at hhv; subst hhv
            cases hr with | right _ r => exact .right τ ((ihb _ _ _ hs₀).2 _ rfl hb₀ _ r)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @borrowMut ℓ' w hv? _ ih =>
    obtain ⟨iha, _⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun _ _ _ _ _ => ?_⟩⟩
    · cases hr with | borrowMut _ r => exact .borrowMut ℓ' (iha _ r)
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @loanShr ℓ' w hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with | loanShr _ r => exact .loanShr ℓ' (iha _ r)
    · cases hs with
      | sym hplain _ _ _ => cases hr with | loanShr _ r => exact .loanShr ℓ' (iha _ r)
      | loanShr_keep hs₀ =>
        cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).1 _ r)
      | loanShr_fresh hs₀ => exact (ihb _ _ _ hs₀).1 _ hr
      | @loanShr_split_keep ℓ_a _ _ _ _ _ hs₀ =>
        cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).1 _ r)
      | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ hs₀ =>
        cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).1 _ r)
    · cases hs with
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
      | loanShr_keep hs₀ => exact (ihb _ _ _ hs₀).2 _ hhv hb _ hr
      | loanShr_fresh hs₀ =>
        cases hb with | loanShr _ hb₀ =>
          cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).2 _ hhv hb₀ _ r)
      | loanShr_split_keep hs₀ =>
        cases hb with | loanShr _ hb₀ =>
          cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).2 _ hhv hb₀ _ r)
      | loanShr_split_fresh hs₀ =>
        cases hb with | loanShr _ hb₀ =>
          cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).2 _ hhv hb₀ _ r)
  | @borrowShr ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', ValRewrites pairs (.borrowShr ℓ' τ') z' → EvalVal Ω_o ρ' z' hv? := by
      intro z' hr
      have step : ∀ {ℓ_d : Loan}, (ℓ_d = ℓ' ∨ (ℓ', ℓ_d) ∈ pairs) →
          EvalVal Ω_o ρ' (.borrowShr ℓ_d τ') hv? := fun h_or => by
        obtain ⟨w_d, hf_d, hcases⟩ := hfind h_or hf hew
        refine .borrowShr τ' hf_d ?_
        rcases hcases with hr_w | ⟨w_k, w_f, sp, hsrv, h_or2⟩
        · exact iha _ hr_w
        · rcases h_or2 with hr_k | ⟨hv, rfl, hb_f, hr_f⟩
          · exact (ihb _ _ _ hsrv).1 _ hr_k
          · exact (ihb _ _ _ hsrv).2 _ rfl hb_f _ hr_f
      cases hr with
      | borrowShr_keep _ _ => exact step (.inl rfl)
      | borrowShr_rew _ hm => exact step (.inr hm)
    refine ⟨part1, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv _ z_f' hr => ?_⟩⟩
    · cases hs with
      | borrowShr _ _ => exact part1 _ hr
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with
      | borrowShr _ _ => rw [← hhv]; exact part1 _ hr
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @borrowRes ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', ValRewrites pairs (.borrowRes ℓ' τ') z' → EvalVal Ω_o ρ' z' hv? := by
      intro z' hr
      have step : ∀ {ℓ_d : Loan}, (ℓ_d = ℓ' ∨ (ℓ', ℓ_d) ∈ pairs) →
          EvalVal Ω_o ρ' (.borrowRes ℓ_d τ') hv? := fun h_or => by
        obtain ⟨w_d, hf_d, hcases⟩ := hfind h_or hf hew
        refine .borrowRes τ' hf_d ?_
        rcases hcases with hr_w | ⟨w_k, w_f, sp, hsrv, h_or2⟩
        · exact iha _ hr_w
        · rcases h_or2 with hr_k | ⟨hv, rfl, hb_f, hr_f⟩
          · exact (ihb _ _ _ hsrv).1 _ hr_k
          · exact (ihb _ _ _ hsrv).2 _ rfl hb_f _ hr_f
      cases hr with
      | borrowRes_keep _ _ => exact step (.inl rfl)
      | borrowRes_rew _ hm => exact step (.inr hm)
    refine ⟨part1, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun _ _ _ _ _ => ?_⟩⟩
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain

private theorem srv_findSharedLoan_none {Ω : State} {x x_k x_f : Val} {sp_x : List (Loan × Loan)}
    (hx : SharedReborrowVal Ω x x_k x_f sp_x) {ℓ' : Loan}
    (hnx : ℓ' ∉ x.allLoansShr) (hnsp : ℓ' ∉ sp_x.map Prod.snd) :
    x_k.findSharedLoan? ℓ' = none ∧ x_f.findSharedLoan? ℓ' = none := by
  have hc := srv_loansShr_characterization hx
  refine ⟨rb_findSharedLoan?_none ?_, rb_findSharedLoan?_none ?_⟩
  · cases hcs : x_k.containsLoanShr ℓ' with
    | false => rfl
    | true =>
      rcases hc.2.1 ℓ' hcs with h1 | h2
      · exact absurd h1 hnx
      · exact absurd h2 hnsp
  · cases hcs : x_f.containsLoanShr ℓ' with
    | false => rfl
    | true =>
      rcases hc.2.2.1 ℓ' hcs with h1 | h2
      · exact absurd h1 hnx
      · exact absurd h2 hnsp

theorem SharedReborrowVal.eval_bound_sub {Ω : State} {ρ ρ' : HLLCEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hnd_v : v.allLoansShr.Nodup) (hnd_sp : (splits.map Prod.snd).Nodup)
    (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    {hv : HLLC.Val} (hev : EvalVal Ω ρ v (some hv)) (hb : SrvBound ρ' v_f hv)
    {ℓ : Loan} {w : Val} (hf : v.findSharedLoan? ℓ = some w) :
    ∃ w_k w_f sp hv_w, SharedReborrowVal Ω w w_k w_f sp ∧ EvalVal Ω ρ w (some hv_w) ∧
      SrvBound ρ' w_f hv_w ∧
      ((v_k.findSharedLoan? ℓ = some w_k ∧ v_f.findSharedLoan? ℓ = none) ∨
       (v_f.findSharedLoan? ℓ = some w_f ∧ v_k.findSharedLoan? ℓ = none) ∨
       (∃ ℓ_r, (ℓ, ℓ_r) ∈ splits ∧ v_k.findSharedLoan? ℓ = some w_k ∧ v_f.findSharedLoan? ℓ_r = some w_f ∧
         v_f.findSharedLoan? ℓ = none ∧ v_k.findSharedLoan? ℓ_r = none) ∨
       (∃ ℓ_r, (ℓ, ℓ_r) ∈ splits ∧ v_f.findSharedLoan? ℓ = some w_f ∧ v_k.findSharedLoan? ℓ_r = some w_k ∧
         v_k.findSharedLoan? ℓ = none ∧ v_f.findSharedLoan? ℓ_r = none)) := by
  have hmem_ℓ : ℓ ∈ v.allLoansShr :=
    Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
  have hnot_sp_snd : ℓ ∉ splits.map Prod.snd := fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hdisj_sp p hp hmem_ℓ
  induction h generalizing hv with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => simp [Val.findSharedLoan?] at hf
  | @sym u _ _ hplain _ _ _ =>
    have hc : u.containsLoanShr ℓ = Bool.true := val_containsLoanShr_of_findSharedLoan? hf
    have hl := Val.containsLoan_of_containsLoanShr hc
    rw [(rb_plain_props hplain).2 ℓ] at hl; cases hl
  | left _ _ ih =>
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_left_inv hev
    cases hb with | left _ hb₀ =>
      exact ih hnd_v hnd_sp hdisj_sp hev' hb₀ (by simpa [Val.findSharedLoan?] using hf) hmem_ℓ hnot_sp_snd
  | right _ _ ih =>
    obtain ⟨hv', rfl, hev'⟩ := rb_evalVal_right_inv hev
    cases hb with | right _ hb₀ =>
      exact ih hnd_v hnd_sp hdisj_sp hev' hb₀ (by simpa [Val.findSharedLoan?] using hf) hmem_ℓ hnot_sp_snd
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb_rel _ iha ihb =>
    simp only [Val.allLoansShr, List.nodup_append] at hnd_v
    simp only [List.map_append, List.nodup_append] at hnd_sp
    obtain ⟨hva, hvb, rfl, heva, hevb⟩ := rb_evalVal_pair_inv hev
    cases hb with | pair hb₀ hb₁ =>
      have hda : ∀ p ∈ sp_a, p.2 ∉ a.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_append_left _ hp) (by simp [Val.allLoansShr, hm])
      have hdb : ∀ p ∈ sp_b, p.2 ∉ b.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_append_right _ hp) (by simp [Val.allLoansShr, hm])
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
      cases hfa : a.findSharedLoan? ℓ with
      | some wa =>
        rw [hfa] at hf; cases hf
        have hma : ℓ ∈ a.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hfa)
        have hnspa : ℓ ∉ sp_a.map Prod.snd := fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_left _ hm)
        have hnb_ℓ := srv_findSharedLoan_none hb_rel (fun hm => hnd_v.2.2 ℓ hma ℓ hm rfl) (fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_right _ hm))
        obtain ⟨wk, wf, sp, hvw, hsub, hevw, hbw, hcases⟩ := iha hnd_v.1 hnd_sp.1 hda heva hb₀ hfa hma hnspa
        refine ⟨wk, wf, sp, hvw, hsub, hevw, hbw, ?_⟩
        rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
        · exact .inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf', hnb_ℓ.2]⟩
        · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf'],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk, hnb_ℓ.1]⟩)
        · have hnr_b : ℓ_r ∉ b.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_left _ hm_r) (by simp [Val.allLoansShr, hm])
          have hnr_sp_b : ℓ_r ∉ sp_b.map Prod.snd := fun hm => hnd_sp.2.2 ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) ℓ_r hm rfl
          have hnb_r := srv_findSharedLoan_none hb_rel hnr_b hnr_sp_b
          exact .inr (.inr (.inl ⟨ℓ_r, List.mem_append_left _ hm_r,
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfr],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf', hnb_ℓ.2],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hkr, hnb_r.1]⟩))
        · have hnr_b : ℓ_r ∉ b.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_left _ hm_r) (by simp [Val.allLoansShr, hm])
          have hnr_sp_b : ℓ_r ∉ sp_b.map Prod.snd := fun hm => hnd_sp.2.2 ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) ℓ_r hm rfl
          have hnb_r := srv_findSharedLoan_none hb_rel hnr_b hnr_sp_b
          exact .inr (.inr (.inr ⟨ℓ_r, List.mem_append_left _ hm_r,
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf'],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hkr],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hk, hnb_ℓ.1],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfr, hnb_r.2]⟩))
      | none =>
        rw [hfa] at hf
        have hmb : ℓ ∈ b.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
        have hnspb : ℓ ∉ sp_b.map Prod.snd := fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_right _ hm)
        have hna_ℓ := srv_findSharedLoan_none ha (fun hm => hnd_v.2.2 ℓ hm ℓ hmb rfl) (fun hm => hnot_sp_snd (by rw [List.map_append]; exact List.mem_append_left _ hm))
        obtain ⟨wk, wf, sp, hvw, hsub, hevw, hbw, hcases⟩ := ihb hnd_v.2.1 hnd_sp.2.1 hdb hevb hb₁ hf hmb hnspb
        refine ⟨wk, wf, sp, hvw, hsub, hevw, hbw, ?_⟩
        rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
        · exact .inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf']⟩
        · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf'],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk]⟩)
        · have hnr_a : ℓ_r ∉ a.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_right _ hm_r) (by simp [Val.allLoansShr, hm])
          have hnr_sp_a : ℓ_r ∉ sp_a.map Prod.snd := fun hm => hnd_sp.2.2 ℓ_r hm ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) rfl
          have hna_r := srv_findSharedLoan_none ha hnr_a hnr_sp_a
          exact .inr (.inr (.inl ⟨ℓ_r, List.mem_append_right _ hm_r,
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.2, hfr],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf'],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.1, hkr]⟩))
        · have hnr_a : ℓ_r ∉ a.allLoansShr := fun hm => hdisj_sp _ (List.mem_append_right _ hm_r) (by simp [Val.allLoansShr, hm])
          have hnr_sp_a : ℓ_r ∉ sp_a.map Prod.snd := fun hm => hnd_sp.2.2 ℓ_r hm ℓ_r (List.mem_map.mpr ⟨_, hm_r, rfl⟩) rfl
          have hna_r := srv_findSharedLoan_none ha hnr_a hnr_sp_a
          exact .inr (.inr (.inr ⟨ℓ_r, List.mem_append_right _ hm_r,
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.2, hf'],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.1, hkr],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_ℓ.1, hk],
            by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hna_r.2, hfr]⟩))
  | @loanShr_keep ℓ' w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    cases hev with | loanShr _ hev' =>
      simp only [Val.findSharedLoan?] at hf
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
        have hnf := (srv_findSharedLoan_none hinner hnd_v.1 hnot_sp_snd).2
        exact ⟨wk', wf', sp', hv, hinner, hev', hb, .inl ⟨by simp [Val.findSharedLoan?], hnf⟩⟩
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
        have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm => hdisj_sp p hp (by simp [Val.allLoansShr, hm])
        have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
        obtain ⟨wk, wf, sp, hvw, hsub, hevw, hbw, hcases⟩ := ih hnd_v.2 hnd_sp hdj' hev' hb hf hm' hnot_sp_snd
        refine ⟨wk, wf, sp, hvw, hsub, hevw, hbw, ?_⟩
        rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
        · exact .inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], hf'⟩
        · exact .inr (.inl ⟨hf', by simp [Val.findSharedLoan?, beq_false_of_ne he, hk]⟩)
        · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
          exact .inr (.inr (.inl ⟨ℓ_r, hm_r, by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], hfr, hf',
            by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hkr]⟩))
        · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
          exact .inr (.inr (.inr ⟨ℓ_r, hm_r, hf', by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hkr],
            by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], hfr⟩))
  | @loanShr_fresh ℓ' w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    cases hev with | loanShr _ hev' =>
      cases hb with | loanShr _ hb₀ =>
        simp only [Val.findSharedLoan?] at hf
        by_cases he : ℓ' = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
          have hnk := (srv_findSharedLoan_none hinner hnd_v.1 hnot_sp_snd).1
          exact ⟨wk', wf', sp', hv, hinner, hev', hb₀, .inr (.inl ⟨by simp [Val.findSharedLoan?], hnk⟩)⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
          have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm => hdisj_sp p hp (by simp [Val.allLoansShr, hm])
          have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
          obtain ⟨wk, wf, sp, hvw, hsub, hevw, hbw, hcases⟩ := ih hnd_v.2 hnd_sp hdj' hev' hb₀ hf hm' hnot_sp_snd
          refine ⟨wk, wf, sp, hvw, hsub, hevw, hbw, ?_⟩
          rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_r, hm_r, hk, hfr, hf', hkr⟩ | ⟨ℓ_r, hm_r, hf', hkr, hk, hfr⟩
          · exact .inl ⟨hk, by simp [Val.findSharedLoan?, beq_false_of_ne he, hf']⟩
          · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], hk⟩)
          · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
            exact .inr (.inr (.inl ⟨ℓ_r, hm_r, hk, by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hfr],
              by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], hkr⟩))
          · have hne_r : ℓ' ≠ ℓ_r := fun hr => hdisj_sp _ hm_r (hr ▸ by simp [Val.allLoansShr])
            exact .inr (.inr (.inr ⟨ℓ_r, hm_r, by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], hkr, hk,
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_r, hfr]⟩))
  | @loanShr_split_keep ℓ_a ℓ_r w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_sp_snd
    cases hev with | loanShr _ hev' =>
      cases hb with | loanShr _ hb₀ =>
        simp only [Val.findSharedLoan?] at hf
        by_cases he : ℓ_a = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
          have hne_ar : ℓ_a ≠ ℓ_r := hnot_sp_snd.1
          have hnr_w : ℓ_r ∉ w'.allLoansShr := fun hm => hdisj_sp _ List.mem_cons_self (by simp [Val.allLoansShr, hm])
          have hn_a := srv_findSharedLoan_none hinner hnd_v.1 hnot_sp_snd.2
          have hn_r := srv_findSharedLoan_none hinner hnr_w hnd_sp.1
          exact ⟨wk', wf', sp', hv, hinner, hev', hb₀, .inr (.inr (.inl ⟨ℓ_r, List.mem_cons_self,
            by simp [Val.findSharedLoan?], by simp [Val.findSharedLoan?],
            by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne_ar), hn_a.2],
            by simp [Val.findSharedLoan?, beq_false_of_ne hne_ar, hn_r.1]⟩))⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
          have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm => hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
          have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
          obtain ⟨wk, wf, sp, hvw, hsub, hevw, hbw, hcases⟩ := ih hnd_v.2 hnd_sp.2 hdj' hev' hb₀ hf hm' hnot_sp_snd.2
          refine ⟨wk, wf, sp, hvw, hsub, hevw, hbw, ?_⟩
          have hne_rℓ : ℓ_r ≠ ℓ := Ne.symm hnot_sp_snd.1
          rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_s, hm_s, hk, hfr, hf', hkr⟩ | ⟨ℓ_s, hm_s, hf', hkr, hk, hfr⟩
          · exact .inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hk], by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf']⟩
          · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf'], by simp [Val.findSharedLoan?, beq_false_of_ne he, hk]⟩)
          · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
            have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
            exact .inr (.inr (.inl ⟨ℓ_s, List.mem_cons_of_mem _ hm_s, by simp [Val.findSharedLoan?, beq_false_of_ne he, hk],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hfr], by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf'],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hkr]⟩))
          · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
            have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
            exact .inr (.inr (.inr ⟨ℓ_s, List.mem_cons_of_mem _ hm_s, by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hf'],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hkr], by simp [Val.findSharedLoan?, beq_false_of_ne he, hk],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hfr]⟩))
  | @loanShr_split_fresh ℓ_a ℓ_r w' wk' wf' sp' hinner ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd_v
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_sp_snd
    cases hev with | loanShr _ hev' =>
      cases hb with | loanShr _ hb₀ =>
        simp only [Val.findSharedLoan?] at hf
        by_cases he : ℓ_a = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
          have hne_ar : ℓ_a ≠ ℓ_r := hnot_sp_snd.1
          have hnr_w : ℓ_r ∉ w'.allLoansShr := fun hm => hdisj_sp _ List.mem_cons_self (by simp [Val.allLoansShr, hm])
          have hn_a := srv_findSharedLoan_none hinner hnd_v.1 hnot_sp_snd.2
          have hn_r := srv_findSharedLoan_none hinner hnr_w hnd_sp.1
          exact ⟨wk', wf', sp', hv, hinner, hev', hb₀, .inr (.inr (.inr ⟨ℓ_r, List.mem_cons_self,
            by simp [Val.findSharedLoan?], by simp [Val.findSharedLoan?],
            by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne_ar), hn_a.1],
            by simp [Val.findSharedLoan?, beq_false_of_ne hne_ar, hn_r.2]⟩))⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hf
          have hdj' : ∀ p ∈ sp', p.2 ∉ w'.allLoansShr := fun p hp hm => hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
          have hm' : ℓ ∈ w'.allLoansShr := Val.mem_allLoansShr_iff.mpr (val_containsLoanShr_of_findSharedLoan? hf)
          obtain ⟨wk, wf, sp, hvw, hsub, hevw, hbw, hcases⟩ := ih hnd_v.2 hnd_sp.2 hdj' hev' hb₀ hf hm' hnot_sp_snd.2
          refine ⟨wk, wf, sp, hvw, hsub, hevw, hbw, ?_⟩
          have hne_rℓ : ℓ_r ≠ ℓ := Ne.symm hnot_sp_snd.1
          rcases hcases with ⟨hk, hf'⟩ | ⟨hf', hk⟩ | ⟨ℓ_s, hm_s, hk, hfr, hf', hkr⟩ | ⟨ℓ_s, hm_s, hf', hkr, hk, hfr⟩
          · exact .inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk], by simp [Val.findSharedLoan?, beq_false_of_ne he, hf']⟩
          · exact .inr (.inl ⟨by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'], by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk]⟩)
          · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
            have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
            exact .inr (.inr (.inl ⟨ℓ_s, List.mem_cons_of_mem _ hm_s, by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hfr], by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hkr]⟩))
          · have hne_as : ℓ_a ≠ ℓ_s := fun h => hdisj_sp _ (List.mem_cons_of_mem _ hm_s) (h ▸ by simp [Val.allLoansShr])
            have hne_rs : ℓ_r ≠ ℓ_s := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hm_s, rfl⟩)
            exact .inr (.inr (.inr ⟨ℓ_s, List.mem_cons_of_mem _ hm_s, by simp [Val.findSharedLoan?, beq_false_of_ne he, hf'],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_rs, hkr], by simp [Val.findSharedLoan?, beq_false_of_ne hne_rℓ, hk],
              by simp [Val.findSharedLoan?, beq_false_of_ne hne_as, hfr]⟩))

/-- Splits each `(ℓ_a, ℓ_r) ∈ pairs` in `f` in half across `ℓ_a` and `ℓ_r`, leaving other loans unchanged. -/
def splitPairsOnly : List (Loan × Loan) → FracMap → FracMap
  | [], f => f
  | (ℓ_a, ℓ_r) :: rest, f => fun ℓ =>
      if ℓ = ℓ_a then (f ℓ_a).map ShrFrac.half
      else if ℓ = ℓ_r then (f ℓ_a).map ShrFrac.half
      else splitPairsOnly rest f ℓ

/-- Pool fraction map after halving `c`-borrows into `fA` and splitting each `(ℓ_a, ℓ_r) ∈ pairs`
    in half across `ℓ_a` and `ℓ_r`. -/
def splitPoolMap (c : Loan → Bool) (pairs : List (Loan × Loan)) (f : FracMap) : FracMap :=
  splitPairsOnly pairs (fun ℓ => if c ℓ = Bool.true then (f ℓ).map ShrFrac.half else f ℓ)

theorem splitPairsOnly_isPos {pairs : List (Loan × Loan)} {f : FracMap}
    (hpos : ∀ p ∈ pairs, optFracIsPos (f p.1))
    {ℓ : Loan} (hℓ : optFracIsPos (f ℓ)) :
    optFracIsPos (splitPairsOnly pairs f ℓ) := by
  induction pairs with
  | nil => exact hℓ
  | cons p rest ih =>
    rcases p with ⟨ℓ_a, ℓ_r⟩
    dsimp only [splitPairsOnly]; split
    · exact optFracIsPos_map_half (hpos _ List.mem_cons_self)
    · split
      · exact optFracIsPos_map_half (hpos _ List.mem_cons_self)
      · exact ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))

theorem splitPoolMap_isPos {c : Loan → Bool} {pairs : List (Loan × Loan)} {f : FracMap}
    (hpos : ∀ p ∈ pairs, optFracIsPos (f p.1))
    {ℓ : Loan} (hℓ : optFracIsPos (f ℓ)) :
    optFracIsPos (splitPoolMap c pairs f ℓ) := by
  refine splitPairsOnly_isPos (fun p hp => ?_) ?_
  · split
    · exact optFracIsPos_map_half (hpos p hp)
    · exact hpos p hp
  · split
    · exact optFracIsPos_map_half hℓ
    · exact hℓ

private theorem shrTokBag_clear_pairs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {pairs : List (Loan × Loan)} {f : FracMap} {ls : List Loan}
    (hL : ∀ ℓ, ℓ ∉ pairs.map Prod.snd → L' ℓ = L ℓ)
    (hS : ∀ ℓ, ℓ ∉ pairs.map Prod.snd → S' ℓ = S ℓ) :
    shrTokBag (GF := GF) L S f ls ⊢
      shrTokBag L' S' (fun ℓ => if ℓ ∈ pairs.map Prod.snd then none else f ℓ) ls := by
  let f_keep : FracMap := fun ℓ => if ℓ ∈ pairs.map Prod.snd then none else f ℓ
  let f_drop : FracMap := fun ℓ => if ℓ ∈ pairs.map Prod.snd then f ℓ else none
  have hadd : f = FracMap.add f_keep f_drop := by
    funext ℓ; by_cases hm : ℓ ∈ pairs.map Prod.snd <;> simp [f_keep, f_drop, hm]
  iintro H
  have H_split : shrTokBag (GF := GF) L S f ls ⊢ shrTokBag L S f_keep ls ∗ shrTokBag L S f_drop ls := by
    rw [hadd]
    exact (shrTokBag_add L S f_keep f_drop ls).mp
  icases H_split $$ H with ⟨Hk, _⟩
  ihave Hk1 : shrTokBag (GF := GF) L' S f_keep ls $$ [Hk]
  · iapply (shrTokBag_congr_loanMap fun ℓ _ his => by
      have hnot : ℓ ∉ pairs.map Prod.snd := fun hm => by simp [f_keep, hm] at his
      exact (hL ℓ hnot).symm) $$ Hk
  iapply (shrTokBag_congr_shrCtx fun ℓ _ his => by
    have hnot : ℓ ∉ pairs.map Prod.snd := fun hm => by simp [f_keep, hm] at his
    exact (hS ℓ hnot).symm) $$ Hk1

theorem splitPairsOnly_eq_of_not_mem {pairs : List (Loan × Loan)} {f : FracMap} {ℓ : Loan}
    (h1 : ℓ ∉ pairs.map Prod.fst) (h2 : ℓ ∉ pairs.map Prod.snd) :
    splitPairsOnly pairs f ℓ = f ℓ := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    simp only [splitPairsOnly, h1.1, ↓reduceIte, h2.1]
    exact ih h1.2 h2.2

private theorem splitPairsOnly_congr_fst {pairs : List (Loan × Loan)} {f g : FracMap} {ℓ : Loan}
    (hf : ∀ p ∈ pairs, f p.1 = g p.1)
    (hℓ : ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd → f ℓ = g ℓ) :
    splitPairsOnly pairs f ℓ = splitPairsOnly pairs g ℓ := by
  induction pairs with
  | nil => exact hℓ (by simp) (by simp)
  | cons p rest ih =>
    simp only [splitPairsOnly]
    split
    · rw [hf p List.mem_cons_self]
    · split
      · rw [hf p List.mem_cons_self]
      · rename_i h1 h2
        exact ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
          (fun hm1 hm2 => hℓ (by simp [List.map_cons, h1, hm1]) (by simp [List.map_cons, h2, hm2]))

private theorem rb_bag_move_half_list {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {pairs : List (Loan × Loan)}
    (hnd_fst : (pairs.map Prod.fst).Nodup) (hnd_snd : (pairs.map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (hLS : ∀ p ∈ pairs, L p.2 = L p.1 ∧ S p.2 = S p.1) :
    ∀ {pool : FracMap} {ls : List Loan},
      ls.Nodup → (∀ ℓ, (pool ℓ).isSome = Bool.true → ℓ ∈ ls) →
      (∀ p ∈ pairs, (pool p.1).isSome = Bool.true ∧ pool p.2 = none) →
      shrTokBag (GF := GF) L S pool ls ⊢
        ∃ ls₃, ⌜ls₃.Nodup ∧ ∀ ℓ, (splitPairsOnly pairs pool ℓ).isSome = Bool.true → ℓ ∈ ls₃⌝ ∗
          shrTokBag L S (splitPairsOnly pairs pool) ls₃ := by
  induction pairs with
  | nil =>
    intro pool ls hls hcov _
    iintro H; iexists ls; isplitl []; · ipureintro; exact ⟨hls, hcov⟩
    · rw [show splitPairsOnly [] pool = pool from rfl]; iexact H
  | cons p rest ih =>
    rcases p with ⟨ℓ_a, ℓ_r⟩
    simp only [List.map_cons, List.nodup_cons] at hnd_fst hnd_snd
    have hdisj' : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
      hdisj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
    have hne_ar : ℓ_r ≠ ℓ_a := hdisj _ List.mem_cons_self _ List.mem_cons_self
    have hr_fst : ℓ_r ∉ rest.map Prod.fst := fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      exact hdisj _ List.mem_cons_self q (List.mem_cons_of_mem _ hq) hqe.symm
    have ha_snd : ℓ_a ∉ rest.map Prod.snd := fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      exact hdisj q (List.mem_cons_of_mem _ hq) _ List.mem_cons_self hqe
    intro pool ls hls hcov hpairs
    obtain ⟨hpa_some, hpr⟩ := hpairs (ℓ_a, ℓ_r) List.mem_cons_self
    obtain ⟨p_a, hpa⟩ := Option.isSome_iff_exists.mp hpa_some
    let pool_mid : FracMap := fun ℓ =>
      if ℓ = ℓ_a then some p_a.half else if ℓ = ℓ_r then some p_a.half else pool ℓ
    have hLS₀ := hLS (ℓ_a, ℓ_r) List.mem_cons_self
    have hmid_rest : ∀ q ∈ rest, (pool_mid q.1).isSome = Bool.true ∧ pool_mid q.2 = none := fun q hq => by
      have h1a : q.1 ≠ ℓ_a := fun h => hnd_fst.1 (h ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
      have h1r : q.1 ≠ ℓ_r := fun h => hr_fst (h ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
      have h2a : q.2 ≠ ℓ_a := fun h => ha_snd (h ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
      have h2r : q.2 ≠ ℓ_r := fun h => hnd_snd.1 (h ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
      simpa [pool_mid, h1a, h1r, h2a, h2r] using hpairs q (List.mem_cons_of_mem _ hq)
    have heq_target : splitPairsOnly rest pool_mid = splitPairsOnly ((ℓ_a, ℓ_r) :: rest) pool := by
      funext ℓ; simp only [splitPairsOnly]
      by_cases ha : ℓ = ℓ_a
      · subst ha
        rw [splitPairsOnly_eq_of_not_mem hnd_fst.1 ha_snd]
        simp [pool_mid, hpa]
      · by_cases hr : ℓ = ℓ_r
        · subst hr
          rw [splitPairsOnly_eq_of_not_mem hr_fst hnd_snd.1]
          simp [pool_mid, hne_ar, hpa]
        · simp only [ha, ↓reduceIte, hr]
          exact splitPairsOnly_congr_fst (fun q hq => by
            have h1a : q.1 ≠ ℓ_a := fun h => hnd_fst.1 (h ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
            have h1r : q.1 ≠ ℓ_r := fun h => hr_fst (h ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
            simp [pool_mid, h1a, h1r]) (fun _ _ => by simp [pool_mid, ha, hr])
    iintro H
    icases (rb_bag_move_half hne_ar hLS₀.1 hLS₀.2 hls hcov hpa hpr (fun _ => rfl)) $$ H with
      ⟨%ls₁, ⟨%hls₁, %hcov₁⟩, H₁⟩
    icases (ih hnd_fst.2 hnd_snd.2 hdisj' (fun q hq => hLS q (List.mem_cons_of_mem _ hq))
      hls₁ hcov₁ hmid_rest) $$ H₁ with ⟨%ls₃, ⟨%hls₃, %hcov₃⟩, H₃⟩
    rw [heq_target] at hcov₃
    iexists ls₃; isplitl []; · ipureintro; exact ⟨hls₃, hcov₃⟩
    · rw [← heq_target]; iexact H₃

/-- Generalized pool preparation across `(ℓ₀, ℓ₁) :: splits`: clears junk at `pairs.map Prod.snd`,
    switches to `(L', S')`, carves half of `c`-borrows into `fA`, and splits each pair's pool half. -/
theorem rblg_pool_prep {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {f_pool fA : FracMap} {ls_pool : List Loan}
    {pairs : List (Loan × Loan)} {c : Loan → Bool}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_fst : (pairs.map Prod.fst).Nodup) (hnd_snd : (pairs.map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (hp_fst : ∀ p ∈ pairs, (f_pool p.1).isSome = Bool.true)
    (hc_snd : ∀ p ∈ pairs, c p.2 = Bool.false)
    (hL_other : ∀ ℓ, ℓ ∉ pairs.map Prod.snd → L' ℓ = L ℓ) (hL_pair : ∀ p ∈ pairs, L' p.2 = L' p.1)
    (hS_other : ∀ ℓ, ℓ ∉ pairs.map Prod.snd → S' ℓ = S ℓ) (hS_pair : ∀ p ∈ pairs, S' p.2 = S' p.1)
    (hfA : ∀ ℓ, fA ℓ = if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none) :
    shrTokBag (GF := GF) L S f_pool ls_pool ⊢
      (∃ ls₃, ⌜ls₃.Nodup ∧ ∀ ℓ, (splitPoolMap c pairs f_pool ℓ).isSome = Bool.true → ℓ ∈ ls₃⌝ ∗
          shrTokBag L' S' (splitPoolMap c pairs f_pool) ls₃) ∗
        shrTokBag L' S' fA ls_pool := by
  let pool₁ : FracMap := fun ℓ => if ℓ ∈ pairs.map Prod.snd then none else f_pool ℓ
  let pool₂ : FracMap := fun ℓ => if c ℓ = Bool.true then (pool₁ ℓ).map ShrFrac.half else pool₁ ℓ
  have hadd : ∀ ℓ, pool₁ ℓ = FracMap.add pool₂ fA ℓ := fun ℓ => by
    rw [FracMap.add_apply, hfA]
    by_cases hcℓ : c ℓ = Bool.true
    · have hnot : ℓ ∉ pairs.map Prod.snd := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        rw [hc_snd p hp] at hcℓ; cases hcℓ
      simp only [pool₂, pool₁, hcℓ, ↓reduceIte, hnot]; exact (optQpAdd_half_self _).symm
    · simp only [pool₂, hcℓ, Bool.false_eq_true, ↓reduceIte]; cases pool₁ ℓ <;> rfl
  have hcov₂ : ∀ ℓ, (pool₂ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    refine hcov ℓ ?_
    dsimp only [pool₂, pool₁] at h
    split at h <;> split at h <;> simp_all
  have hp₂_pairs : ∀ p ∈ pairs, (pool₂ p.1).isSome = Bool.true ∧ pool₂ p.2 = none := fun p hp => by
    have hp1_not : p.1 ∉ pairs.map Prod.snd := fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm; exact hdisj q hq p hp hqe
    have hp2_mem : p.2 ∈ pairs.map Prod.snd := List.mem_map.mpr ⟨_, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [pool₂, pool₁, hp1_not, ↓reduceIte]
      split
      · simpa using hp_fst p hp
      · exact hp_fst p hp
    · simp [pool₂, pool₁, hc_snd p hp, hp2_mem]
  have heq_pool : splitPairsOnly pairs pool₂ = splitPoolMap c pairs f_pool := by
    funext ℓ
    refine splitPairsOnly_congr_fst (fun p hp => ?_) (fun _ hns => by simp [pool₂, pool₁, hns])
    have hp1_not : p.1 ∉ pairs.map Prod.snd := fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm; exact hdisj q hq p hp hqe
    simp [pool₂, pool₁, hp1_not]
  iintro Hpool
  ihave H1 := (shrTokBag_clear_pairs hL_other hS_other) $$ Hpool
  ihave H2 := (rb_bag_congr (GF := GF) (L := L') (S := S') (ls := ls_pool) hadd) $$ H1
  icases (shrTokBag_add L' S' pool₂ fA ls_pool).mp $$ H2 with ⟨H₂, HA⟩
  iframe HA
  have Hmv := rb_bag_move_half_list (GF := GF) (L := L') (S := S') hnd_fst hnd_snd hdisj
    (fun p hp => ⟨hL_pair p hp, hS_pair p hp⟩) hls hcov₂ hp₂_pairs
  rw [heq_pool] at Hmv
  exact Hmv

/-! ## Section 7: Multi-Pair State Renaming, WF, and Total Accounting (`A4`) -/

theorem rb_valRewrites_refl (pairs : List (Loan × Loan)) (w : Val) : ValRewrites pairs w w := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => constructor
  | borrowShr _ _ => exact .borrowShr_keep _ _
  | borrowRes _ _ => exact .borrowRes_keep _ _
  | pair _ _ iha ihb => exact .pair iha ihb
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih

theorem rb_valRewrites_trans {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {a b c : Val} (h1 : ValRewrites pairs a b) (h2 : ValRewrites pairs b c) :
    ValRewrites pairs a c := by
  induction h1 generalizing c with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => cases h2; constructor
  | borrowShr_keep ℓ τ => exact h2
  | @borrowShr_rew ℓ_a ℓ_r τ hm =>
    cases h2 with
    | borrowShr_keep _ _ => exact .borrowShr_rew τ hm
    | borrowShr_rew _ hm2 => exact False.elim (hdisj _ hm _ hm2 rfl)
  | borrowRes_keep ℓ τ => exact h2
  | @borrowRes_rew ℓ_a ℓ_r τ hm =>
    cases h2 with
    | borrowRes_keep _ _ => exact .borrowRes_rew τ hm
    | borrowRes_rew _ hm2 => exact False.elim (hdisj _ hm _ hm2 rfl)
  | pair _ _ iha ihb => cases h2 with | pair h2a h2b => exact .pair (iha h2a) (ihb h2b)
  | left _ _ ih => cases h2 with | left _ h2' => exact .left _ (ih h2')
  | right _ _ ih => cases h2 with | right _ h2' => exact .right _ (ih h2')
  | borrowMut _ _ ih => cases h2 with | borrowMut _ h2' => exact .borrowMut _ (ih h2')
  | loanShr _ _ ih => cases h2 with | loanShr _ h2' => exact .loanShr _ (ih h2')

theorem rb_valRewrites_props {pairs : List (Loan × Loan)} {w w' : Val} (h : ValRewrites pairs w w') :
    (∀ ℓ, ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd →
      w'.containsBorrowShrRes ℓ = w.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, w'.containsLoanShr ℓ = w.containsLoanShr ℓ) ∧
    (∀ ℓ, w'.containsLoanMut ℓ = w.containsLoanMut ℓ) ∧
    (∀ ℓ, w'.containsBorrowMut ℓ = w.containsBorrowMut ℓ) ∧
    (∀ ℓ, ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd →
      w'.containsLoan ℓ = w.containsLoan ℓ) ∧
    (∀ ℓ, w'.countLoanShr ℓ = w.countLoanShr ℓ) ∧
    (∀ σ τ, valContainsSymWithTy w' σ τ = valContainsSymWithTy w σ τ) ∧
    absValNoNestedRef w' = absValNoNestedRef w ∧
    absBorrowMutPayloadOK w' = absBorrowMutPayloadOK w ∧
    activeLoanMutTys w' = activeLoanMutTys w ∧
    activeBorrowMutTys w' = activeBorrowMutTys w ∧
    w'.ty = w.ty := by
  induction h with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _
  | borrowShr_keep _ _ | borrowRes_keep _ _ =>
    exact ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @borrowShr_rew ℓ_a ℓ_r τ hm | @borrowRes_rew ℓ_a ℓ_r τ hm =>
    have hf : ℓ_a ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨_, hm, rfl⟩
    have hs : ℓ_r ∈ pairs.map Prod.snd := List.mem_map.mpr ⟨_, hm, rfl⟩
    refine ⟨fun ℓ h1 h2 => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun ℓ h1 h2 => ?_,
      fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hne1 : ℓ ≠ ℓ_a := fun e => h1 (e ▸ hf)
      have hne2 : ℓ ≠ ℓ_r := fun e => h2 (e ▸ hs)
      simp [Val.containsBorrowShrRes, beq_false_of_ne hne1, beq_false_of_ne hne2]
    · have hne1 : ℓ ≠ ℓ_a := fun e => h1 (e ▸ hf)
      have hne2 : ℓ ≠ ℓ_r := fun e => h2 (e ▸ hs)
      simp [Val.containsLoan, beq_false_of_ne hne1, beq_false_of_ne hne2]
  | pair _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := iha
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := ihb
    exact ⟨fun ℓ h1 h2 => by simp [Val.containsBorrowShrRes, a1 ℓ h1 h2, b1 ℓ h1 h2],
      fun ℓ => by simp [Val.containsLoanShr, a2, b2],
      fun ℓ => by simp [Val.containsLoanMut, a3, b3],
      fun ℓ => by simp [Val.containsBorrowMut, a4, b4],
      fun ℓ h1 h2 => by simp [Val.containsLoan, a5 ℓ h1 h2, b5 ℓ h1 h2],
      fun ℓ => by simp [Val.countLoanShr, a6, b6],
      fun σ τ => by simp [valContainsSymWithTy, a7, b7],
      by simp [absValNoNestedRef, a8, b8], by simp [absBorrowMutPayloadOK, a9, b9],
      by simp [activeLoanMutTys, a10, b10], by simp [activeBorrowMutTys, a11, b11], by simp [Val.ty, a12, b12]⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := ih
    exact ⟨fun ℓ h1 h2 => by simpa [Val.containsBorrowShrRes] using a1 ℓ h1 h2,
      fun ℓ => by simpa [Val.containsLoanShr] using a2 ℓ,
      fun ℓ => by simpa [Val.containsLoanMut] using a3 ℓ,
      fun ℓ => by simp [Val.containsBorrowMut, a4 ℓ],
      fun ℓ h1 h2 => by simpa [Val.containsLoan] using a5 ℓ h1 h2,
      fun ℓ => by simpa [Val.countLoanShr] using a6 ℓ,
      fun σ τ => by simpa [valContainsSymWithTy] using a7 σ τ,
      by simpa [absValNoNestedRef] using a8, by simpa [absBorrowMutPayloadOK] using a9,
      by simpa [activeLoanMutTys] using a10, by simpa [activeBorrowMutTys] using a11, by simp [Val.ty, a12]⟩
  | borrowMut _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := ih
    exact ⟨fun ℓ h1 h2 => by simpa [Val.containsBorrowShrRes] using a1 ℓ h1 h2,
      fun ℓ => by simpa [Val.containsLoanShr] using a2 ℓ,
      fun ℓ => by simpa [Val.containsLoanMut] using a3 ℓ,
      fun ℓ => by simp [Val.containsBorrowMut, a4 ℓ],
      fun ℓ h1 h2 => by simp [Val.containsLoan, a5 ℓ h1 h2],
      fun ℓ => by simpa [Val.countLoanShr] using a6 ℓ,
      fun σ τ => by simpa [valContainsSymWithTy] using a7 σ τ,
      by simpa [absValNoNestedRef] using a9, rfl,
      by simpa [activeLoanMutTys] using a10, by simp [activeBorrowMutTys, a12], by simp [Val.ty, a12]⟩
  | loanShr _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := ih
    exact ⟨fun ℓ h1 h2 => by simpa [Val.containsBorrowShrRes] using a1 ℓ h1 h2,
      fun ℓ => by simp [Val.containsLoanShr, a2],
      fun ℓ => by simpa [Val.containsLoanMut] using a3 ℓ,
      fun ℓ => by simp [Val.containsBorrowMut, a4 ℓ],
      fun ℓ h1 h2 => by simp [Val.containsLoan, a5 ℓ h1 h2],
      fun ℓ => by simp [Val.countLoanShr, a6],
      fun σ τ => by simpa [valContainsSymWithTy] using a7 σ τ,
      by simpa [absValNoNestedRef] using a8, by simpa [absBorrowMutPayloadOK] using a9,
      by simpa [activeLoanMutTys] using a10, by simpa [activeBorrowMutTys] using a11, by simp [Val.ty, a12]⟩

private theorem srv_extra_props {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    absValNoNestedRef v = Bool.true ∧ absBorrowMutPayloadOK v_f = absBorrowMutPayloadOK v ∧
    v_k.ty = v.ty ∧ v_f.ty = v.ty := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | @sym w _ _ hplain _ _ hty =>
    obtain ⟨_, hm2, hm3, _, _⟩ := srv_plain_no_mut hplain
    exact ⟨hm2, hm3.symm, rfl, hty.symm⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [absValNoNestedRef, absBorrowMutPayloadOK, Val.ty] using ih
  | pair _ _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4⟩ := iha; obtain ⟨b1, b2, b3, b4⟩ := ihb
    exact ⟨by simp [absValNoNestedRef, a1, b1], by simp [absBorrowMutPayloadOK, a2, b2],
      by simp [Val.ty, a3, b3], by simp [Val.ty, a4, b4]⟩

/-- Generalization of `RblRen` allowing multi-pair borrow rewrites across `(ℓ₀, ℓ₁) :: splits`. -/
inductive RblgRen (ℓ₀ ℓ₁ : Loan) (pairs : List (Loan × Loan)) (v v_f : Val) : Val → Val → Prop where
  | refl (w : Val) : RblgRen ℓ₀ ℓ₁ pairs v v_f w w
  | shr {ℓ_a ℓ_r : Loan} (hm : (ℓ_a, ℓ_r) ∈ pairs) (τ : Ty) :
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.borrowShr ℓ_a τ) (.borrowShr ℓ_r τ)
  | res {ℓ_a ℓ_r : Loan} (hm : (ℓ_a, ℓ_r) ∈ pairs) (τ : Ty) :
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.borrowRes ℓ_a τ) (.borrowRes ℓ_r τ)
  | node {v_f' : Val} (hrew : ValRewrites pairs v_f v_f') :
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.loanShr ℓ₀ v) (.loanShr ℓ₁ v_f')
  | pair {a a' b b' : Val} : RblgRen ℓ₀ ℓ₁ pairs v v_f a a' → RblgRen ℓ₀ ℓ₁ pairs v v_f b b' →
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.pair a b) (.pair a' b')
  | left {a a' : Val} (τ : Ty) : RblgRen ℓ₀ ℓ₁ pairs v v_f a a' →
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.left a τ) (.left a' τ)
  | right {a a' : Val} (τ : Ty) : RblgRen ℓ₀ ℓ₁ pairs v v_f a a' →
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.right a τ) (.right a' τ)
  | borrowMut {a a' : Val} (ℓ : Loan) : RblgRen ℓ₀ ℓ₁ pairs v v_f a a' →
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.borrowMut ℓ a) (.borrowMut ℓ a')
  | loanShr {a a' : Val} (ℓ : Loan) : RblgRen ℓ₀ ℓ₁ pairs v v_f a a' →
      RblgRen ℓ₀ ℓ₁ pairs v v_f (.loanShr ℓ a) (.loanShr ℓ a')

theorem RblgRen.of_valRewrites {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f w w' : Val}
    (h : ValRewrites pairs w w') : RblgRen ℓ₀ ℓ₁ pairs v v_f w w' := by
  induction h with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _
  | borrowShr_keep _ _ | borrowRes_keep _ _ => exact .refl _
  | borrowShr_rew τ hm => exact .shr hm τ
  | borrowRes_rew τ hm => exact .res hm τ
  | pair _ _ iha ihb => exact .pair iha ihb
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih

theorem RblgRen.trans_valRewrites {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f a b c : Val}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (h₁ : RblgRen ℓ₀ ℓ₁ pairs v v_f a b) (h₂ : ValRewrites pairs b c) :
    RblgRen ℓ₀ ℓ₁ pairs v v_f a c := by
  induction h₁ generalizing c with
  | refl => exact .of_valRewrites h₂
  | shr hm τ =>
    cases h₂ with
    | borrowShr_keep _ _ => exact .shr hm τ
    | borrowShr_rew _ hm2 => exact False.elim (hdisj _ hm _ hm2 rfl)
  | res hm τ =>
    cases h₂ with
    | borrowRes_keep _ _ => exact .res hm τ
    | borrowRes_rew _ hm2 => exact False.elim (hdisj _ hm _ hm2 rfl)
  | node hrew =>
    cases h₂ with | loanShr _ h2' => exact .node (rb_valRewrites_trans hdisj hrew h2')
  | pair _ _ ih₀ ih₁ => cases h₂ with | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | left τ _ ih => cases h₂ with | left _ h' => exact .left τ (ih h')
  | right τ _ ih => cases h₂ with | right _ h' => exact .right τ (ih h')
  | borrowMut ℓ _ ih => cases h₂ with | borrowMut _ h' => exact .borrowMut ℓ (ih h')
  | loanShr ℓ _ ih => cases h₂ with | loanShr _ h' => exact .loanShr ℓ (ih h')

theorem RblgRen.of_update {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f u u' w w' : Val} {vh : ValHole}
    (hw : RblgRen ℓ₀ ℓ₁ pairs v v_f w w') (hvl : u.lookup vh = some w) (hvu : u.update vh w' = some u') :
    RblgRen ℓ₀ ℓ₁ pairs v v_f u u' := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

private theorem rb_containsLoan_eq_or (w : Val) (ℓ : Loan) :
    w.containsLoan ℓ = (w.containsLoanShr ℓ || w.containsLoanMut ℓ ||
      w.containsBorrowShrRes ℓ || w.containsBorrowMut ℓ) := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsLoanMut, Val.containsBorrowShrRes, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.containsLoan, Val.containsLoanShr, Val.containsLoanMut, Val.containsBorrowShrRes, Val.containsBorrowMut] using ih
  | borrowMut _ _ ih =>
    rw [Val.containsLoan, Val.containsLoanShr, Val.containsLoanMut, Val.containsBorrowShrRes, Val.containsBorrowMut, ih]
    cases ℓ == _ <;> cases Val.containsLoanShr _ _ <;> cases Val.containsLoanMut _ _ <;>
      cases Val.containsBorrowShrRes _ _ <;> cases Val.containsBorrowMut _ _ <;> rfl
  | loanShr _ _ ih =>
    rw [Val.containsLoan, Val.containsLoanShr, Val.containsLoanMut, Val.containsBorrowShrRes, Val.containsBorrowMut, ih]
    cases ℓ == _ <;> cases Val.containsLoanShr _ _ <;> cases Val.containsLoanMut _ _ <;>
      cases Val.containsBorrowShrRes _ _ <;> cases Val.containsBorrowMut _ _ <;> rfl
  | pair _ _ iha ihb =>
    rw [Val.containsLoan, Val.containsLoanShr, Val.containsLoanMut, Val.containsBorrowShrRes, Val.containsBorrowMut, iha, ihb]
    cases Val.containsLoanShr ℓ _ <;> cases Val.containsLoanMut ℓ _ <;> cases Val.containsBorrowShrRes ℓ _ <;>
      cases Val.containsBorrowMut ℓ _ <;> cases Val.containsLoanShr ℓ _ <;> cases Val.containsLoanMut ℓ _ <;>
      cases Val.containsBorrowShrRes ℓ _ <;> cases Val.containsBorrowMut ℓ _ <;> rfl

private theorem rb_countLoanShr_zero {w : Val} {ℓ : Loan} (h : w.containsLoanShr ℓ = Bool.false) :
    w.countLoanShr ℓ = 0 := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | loanShr _ _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    simp [Val.countLoanShr, h.1, ih h.2]
  | pair _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    simp [Val.countLoanShr, iha h.1, ihb h.2]

theorem RblgRen.props {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {Ω_s : State}
    {v v_k v_f w w' : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (h : RblgRen ℓ₀ ℓ₁ pairs v v_f w w') :
    (∀ ℓ, ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd → ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → w'.containsLoanShr ℓ = w.containsLoanShr ℓ) ∧
    (∀ ℓ, w'.containsLoanMut ℓ = w.containsLoanMut ℓ) ∧
    (∀ ℓ, ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd →
      w'.containsBorrowShrRes ℓ = w.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, w'.containsBorrowMut ℓ = w.containsBorrowMut ℓ) ∧
    (∀ ℓ, ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd → ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → w'.containsLoan ℓ = w.containsLoan ℓ) ∧
    (∀ ℓ, ℓ ∉ pairs.map Prod.fst → ℓ ∉ pairs.map Prod.snd → ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → w'.countLoanShr ℓ = w.countLoanShr ℓ) ∧
    absValNoNestedRef w' = absValNoNestedRef w ∧
    absBorrowMutPayloadOK w' = absBorrowMutPayloadOK w ∧
    activeLoanMutTys w' = activeLoanMutTys w ∧
    activeBorrowMutTys w' = activeBorrowMutTys w ∧
    w'.ty = w.ty := by
  obtain ⟨_, hp2, hp3, hp4, hp5, hp6, -, -, -, hp10, hp11, hp12, hp13, hp14⟩ := srv_general_props hpart
  obtain ⟨he1, he2, _, he4⟩ := srv_extra_props hpart
  have hnm := (SharedReborrowVal.noMut hpart).2.2.2.2.2.2.2.2
  have hm_no := SharedReborrowVal.noMut hpart
  have hchar := srv_loansShr_characterization hpart
  induction h with
  | refl _ =>
    exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @shr ℓ_a ℓ_r hm τ | @res ℓ_a ℓ_r hm τ =>
    have hf : ℓ_a ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨_, hm, rfl⟩
    have hs : ℓ_r ∈ pairs.map Prod.snd := List.mem_map.mpr ⟨_, hm, rfl⟩
    refine ⟨fun _ _ _ _ _ _ _ => rfl, fun _ => rfl, fun ℓ h1 h2 => ?_, fun _ => rfl,
      fun ℓ h1 h2 _ _ _ _ => ?_, fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have ha : ℓ ≠ ℓ_a := fun e => h1 (e ▸ hf)
      have hr : ℓ ≠ ℓ_r := fun e => h2 (e ▸ hs)
      simp [Val.containsBorrowShrRes, beq_false_of_ne ha, beq_false_of_ne hr]
    · have ha : ℓ ≠ ℓ_a := fun e => h1 (e ▸ hf)
      have hr : ℓ ≠ ℓ_r := fun e => h2 (e ▸ hs)
      simp [Val.containsLoan, beq_false_of_ne ha, beq_false_of_ne hr]
  | node hrew =>
    obtain ⟨r1, r2, r3, r4, _, r6, _, r8, r9, r10, r11, r12⟩ := rb_valRewrites_props hrew
    have hns_v : ∀ ℓ, ℓ ∉ v.allLoansShr → v.containsLoanShr ℓ = Bool.false := fun ℓ h => by
      cases hc : v.containsLoanShr ℓ with
      | false => rfl
      | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) h
    have hns_vf : ∀ ℓ, ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → v_f.containsLoanShr ℓ = Bool.false :=
      fun ℓ h1 h2 => by
      cases hc : v_f.containsLoanShr ℓ with
      | false => rfl
      | true =>
        rcases hchar.2.2.1 ℓ hc with hm | hm
        · exact absurd hm h1
        · exact absurd hm h2
    refine ⟨fun ℓ _ _ h0 h1 hnv hns => ?_, fun ℓ => ?_, fun ℓ h1 h2 => ?_, fun ℓ => ?_,
      fun ℓ h1 h2 h0 h1' hnv hns => ?_, fun ℓ _ _ h0 h1 hnv hns => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1, r2 ℓ, hns_v ℓ hnv, hns_vf ℓ hnv hns]
    · simp [Val.containsLoanMut, r3 ℓ, hp4 ℓ, (hnm ℓ).1]
    · simp [Val.containsBorrowShrRes, r1 ℓ h1 h2, hp2 ℓ]
    · simp [Val.containsBorrowMut, r4 ℓ, hp6 ℓ, (hnm ℓ).2]
    · simp only [rb_containsLoan_eq_or, Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1',
        r2 ℓ, hns_v ℓ hnv, hns_vf ℓ hnv hns, Val.containsLoanMut, r3 ℓ, hp4 ℓ, (hnm ℓ).1,
        Val.containsBorrowShrRes, r1 ℓ h1 h2, hp2 ℓ, Val.containsBorrowMut, r4 ℓ, hp6 ℓ, (hnm ℓ).2]
    · simp [Val.countLoanShr, beq_false_of_ne h0, beq_false_of_ne h1,
        rb_countLoanShr_zero (by rw [r2 ℓ]; exact hns_vf ℓ hnv hns), rb_countLoanShr_zero (hns_v ℓ hnv)]
    · simp [absValNoNestedRef, r8, hp10, he1]
    · simp [absBorrowMutPayloadOK, r9, he2]
    · simp [activeLoanMutTys, r10, hp13, hm_no.1]
    · simp [activeBorrowMutTys, r11, hp14, hm_no.2.1]
    · simp [Val.ty, r12, he4]
  | pair _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := iha
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := ihb
    exact ⟨fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.containsLoanShr, a1 ℓ h1 h2 h0 h1' hnv hns, b1 ℓ h1 h2 h0 h1' hnv hns],
      fun ℓ => by simp [Val.containsLoanMut, a2, b2],
      fun ℓ h1 h2 => by simp [Val.containsBorrowShrRes, a3 ℓ h1 h2, b3 ℓ h1 h2],
      fun ℓ => by simp [Val.containsBorrowMut, a4, b4],
      fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.containsLoan, a5 ℓ h1 h2 h0 h1' hnv hns, b5 ℓ h1 h2 h0 h1' hnv hns],
      fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.countLoanShr, a6 ℓ h1 h2 h0 h1' hnv hns, b6 ℓ h1 h2 h0 h1' hnv hns],
      by simp [absValNoNestedRef, a7, b7], by simp [absBorrowMutPayloadOK, a8, b8],
      by simp [activeLoanMutTys, a9, b9], by simp [activeBorrowMutTys, a10, b10], by simp [Val.ty, a11, b11]⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih
    exact ⟨fun ℓ h1 h2 h0 h1' hnv hns => by simpa [Val.containsLoanShr] using a1 ℓ h1 h2 h0 h1' hnv hns,
      fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ h1 h2 => by simpa [Val.containsBorrowShrRes] using a3 ℓ h1 h2,
      fun ℓ => by simpa [Val.containsBorrowMut] using a4 ℓ,
      fun ℓ h1 h2 h0 h1' hnv hns => by simpa [Val.containsLoan] using a5 ℓ h1 h2 h0 h1' hnv hns,
      fun ℓ h1 h2 h0 h1' hnv hns => by simpa [Val.countLoanShr] using a6 ℓ h1 h2 h0 h1' hnv hns,
      by simpa [absValNoNestedRef] using a7, by simpa [absBorrowMutPayloadOK] using a8,
      by simpa [activeLoanMutTys] using a9, by simpa [activeBorrowMutTys] using a10, by simp [Val.ty, a11]⟩
  | borrowMut _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih
    exact ⟨fun ℓ h1 h2 h0 h1' hnv hns => by simpa [Val.containsLoanShr] using a1 ℓ h1 h2 h0 h1' hnv hns,
      fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ h1 h2 => by simpa [Val.containsBorrowShrRes] using a3 ℓ h1 h2,
      fun ℓ => by simp [Val.containsBorrowMut, a4 ℓ],
      fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.containsLoan, a5 ℓ h1 h2 h0 h1' hnv hns],
      fun ℓ h1 h2 h0 h1' hnv hns => by simpa [Val.countLoanShr] using a6 ℓ h1 h2 h0 h1' hnv hns,
      by simpa [absValNoNestedRef] using a8, rfl,
      by simpa [activeLoanMutTys] using a9, by simp [activeBorrowMutTys, a11], by simp [Val.ty, a11]⟩
  | loanShr _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih
    exact ⟨fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.containsLoanShr, a1 ℓ h1 h2 h0 h1' hnv hns],
      fun ℓ => by simpa [Val.containsLoanMut] using a2 ℓ,
      fun ℓ h1 h2 => by simpa [Val.containsBorrowShrRes] using a3 ℓ h1 h2,
      fun ℓ => by simpa [Val.containsBorrowMut] using a4 ℓ,
      fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.containsLoan, a5 ℓ h1 h2 h0 h1' hnv hns],
      fun ℓ h1 h2 h0 h1' hnv hns => by simp [Val.countLoanShr, a6 ℓ h1 h2 h0 h1' hnv hns],
      by simpa [absValNoNestedRef] using a7, by simpa [absBorrowMutPayloadOK] using a8,
      by simpa [activeLoanMutTys] using a9, by simpa [activeBorrowMutTys] using a10, by simp [Val.ty, a11]⟩

def rblgOptRel (ℓ₀ ℓ₁ : Loan) (pairs : List (Loan × Loan)) (v v_f : Val) : Option Val → Option Val → Prop
  | none, none => True
  | some x, some x' => RblgRen ℓ₀ ℓ₁ pairs v v_f x x'
  | _, _ => False

theorem rblgOptRel_refl (ℓ₀ ℓ₁ : Loan) (pairs : List (Loan × Loan)) (v v_f : Val) :
    ∀ o : Option Val, rblgOptRel ℓ₀ ℓ₁ pairs v v_f o o
  | none => trivial
  | some x => .refl x

theorem RblgRen.findSharedLoan? {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {Ω_s : State}
    {v v_k v_f w w' : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits)
    (h : RblgRen ℓ₀ ℓ₁ pairs v v_f w w') (ℓ : Loan)
    (h0 : ℓ ≠ ℓ₀) (h1 : ℓ ≠ ℓ₁) (hnv : ℓ ∉ v.allLoansShr) (hns : ℓ ∉ splits.map Prod.snd) :
    rblgOptRel ℓ₀ ℓ₁ pairs v v_f (w.findSharedLoan? ℓ) (w'.findSharedLoan? ℓ) := by
  have hchar := srv_loansShr_characterization hpart
  have hnv' : v.containsLoanShr ℓ = Bool.false := by
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) hnv
  have hnvf' : v_f.containsLoanShr ℓ = Bool.false := by
    cases hc : v_f.containsLoanShr ℓ with
    | false => rfl
    | true =>
      rcases hchar.2.2.1 ℓ hc with hm | hm
      · exact absurd hm hnv
      · exact absurd hm hns
  induction h with
  | refl _ => exact rblgOptRel_refl _ _ _ _ _ _
  | shr _ _ | res _ _ => trivial
  | node hrew =>
    have hvf'' : _ := (rb_valRewrites_props hrew).2.1 ℓ
    rw [hnvf'] at hvf''
    simp only [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), beq_false_of_ne (Ne.symm h1),
      Bool.false_eq_true, ↓reduceIte, rb_findSharedLoan?_none hnv', rb_findSharedLoan?_none hvf'']
    trivial
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?]
    revert ih₀ ih₁
    cases (Val.findSharedLoan? ℓ _) <;> cases (Val.findSharedLoan? ℓ _) <;>
      cases (Val.findSharedLoan? ℓ _) <;> cases (Val.findSharedLoan? ℓ _) <;>
      simp [rblgOptRel, Option.orElse] <;> intros <;> assumption
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | @loanShr a a' ℓ' hren ih =>
    simp only [Val.findSharedLoan?]
    split
    · exact hren
    · exact ih

theorem rblg_ren_valContainsSymWithTy {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f w w' : Val}
    (h : RblgRen ℓ₀ ℓ₁ pairs v v_f w w') (σ : SymId) (τ : Ty) :
    valContainsSymWithTy w' σ τ = Bool.true →
      valContainsSymWithTy w σ τ = Bool.true ∨ valContainsSymWithTy v_f σ τ = Bool.true := by
  induction h with
  | refl => exact .inl
  | shr _ _ | res _ _ => intro hc; simp [valContainsSymWithTy] at hc
  | node hrew =>
    intro hc; refine .inr ?_
    simpa [valContainsSymWithTy, (rb_valRewrites_props hrew).2.2.2.2.2.2.1 σ τ] using hc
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

/-- State-level relation: node replacement at `(ℓ₀, ℓ₁)` plus multi-pair borrow renaming `pairs`. -/
structure RblgStRen (ℓ₀ ℓ₁ : Loan) (pairs : List (Loan × Loan)) (v v_f : Val) (Ωa Ωb : State) : Prop where
  env : ∀ id, rblgOptRel ℓ₀ ℓ₁ pairs v v_f (Ωa id) (Ωb id)
  abs : List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals)
    Ωa.abs Ωb.abs

private theorem forall₂_rblgRen_refl {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ (xs : List Val), List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (forall₂_rblgRen_refl xs)

private theorem forall₂_set_rblgRen {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ {xs : List Val} {i : Nat} {a b : Val},
      xs[i]? = some a → RblgRen ℓ₀ ℓ₁ pairs v v_f a b → List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs (xs.set i b)
  | [], _, _, _, h, _ => by simp at h
  | _ :: xs, 0, _, _, h, hr => by simp at h; subst h; exact .cons hr (forall₂_rblgRen_refl xs)
  | x :: xs, i + 1, _, _, h, hr => .cons (.refl x) (forall₂_set_rblgRen (by simpa using h) hr)

private theorem rblg_forall₂_abs_refl {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ (As₀ : List RegionAbs),
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals) As₀ As₀
  | [] => .nil
  | _ :: As => .cons ⟨rfl, forall₂_rblgRen_refl _⟩ (rblg_forall₂_abs_refl As)

theorem RblgStRen.of_step {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {Ω Ω' : State}
    {h : Hole} {w w' : Val} (hw : RblgRen ℓ₀ ℓ₁ pairs v v_f w w')
    (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ω Ω' := by
  cases hia : h.insideAbs
  · obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => ?_, rblg_forall₂_abs_refl _⟩
    simp only [State.set_apply]; split
    · rename_i he; have : id' = id := by simpa using he
      subst this; rw [hget]; exact RblgRen.of_update hw hvl hvu
    · exact rblgOptRel_refl _ _ _ _ _ _
  · obtain ⟨absId, idx, B, _, _, _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'
    refine ⟨fun _ => rblgOptRel_refl _ _ _ _ _ _, ?_⟩
    simp only [State.updateAbsVals]
    have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have hBid : B.absId = absId := by simpa using List.find?_some hfind
    refine rb_forall₂_map fun C hC => ?_
    by_cases hCid : C.absId = absId
    · have hCB : C = B := abs_eq_of_nodup_absId hnd hC hB (hCid.trans hBid.symm)
      subst hCB; simp only [hCid, beq_self_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_set_rblgRen hidx (RblgRen.of_update hw hvl hvu)⟩
    · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_rblgRen_refl _⟩

theorem rb_valRewrites_of_rbRen {pairs : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    (hm : (ℓ_a, ℓ_r) ∈ pairs) {w w' : Val} (h : RbRen ℓ_a ℓ_r w w') : ValRewrites pairs w w' := by
  induction h with
  | refl => exact rb_valRewrites_refl pairs _
  | shr τ => exact .borrowShr_rew τ hm
  | res τ => exact .borrowRes_rew τ hm
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem rblg_forall₂_trans_rb {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {pairs : List (Loan × Loan)} {v v_f : Val}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1) (hm : (ℓ_a, ℓ_r) ∈ pairs) :
    ∀ {xs ys zs : List Val}, List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs ys →
      List.Forall₂ (RbRen ℓ_a ℓ_r) ys zs → List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ =>
    .cons (h₁.trans_valRewrites hdisj (rb_valRewrites_of_rbRen hm h₂))
      (rblg_forall₂_trans_rb hdisj hm t₁ t₂)

private theorem rblgOptRel_trans_rb {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {pairs : List (Loan × Loan)} {v v_f : Val}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1) (hm : (ℓ_a, ℓ_r) ∈ pairs) :
    ∀ {a b c : Option Val}, rblgOptRel ℓ₀ ℓ₁ pairs v v_f a b → rbOptRel ℓ_a ℓ_r b c →
      rblgOptRel ℓ₀ ℓ₁ pairs v v_f a c
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h₁, h₂ => h₁.trans_valRewrites hdisj (rb_valRewrites_of_rbRen hm h₂)
  | none, some _, _, h, _ => h.elim
  | some _, none, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, some _, none, _, h => h.elim

theorem RblgStRen.trans_rbStRen {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {pairs : List (Loan × Loan)}
    {v v_f : Val} {Ωa Ωb Ωc : State}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1) (hm : (ℓ_a, ℓ_r) ∈ pairs)
    (h₁ : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) (h₂ : RbStRen ℓ_a ℓ_r Ωb Ωc) :
    RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωc := by
  refine ⟨fun id => rblgOptRel_trans_rb hdisj hm (h₁.env id) (h₂.env id), ?_⟩
  have key : ∀ {Aa Ab Ac : List RegionAbs},
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals) Aa Ab →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ_a ℓ_r) A.vals B.vals) Ab Ac →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals) Aa Ac := by
    intro Aa Ab Ac ha hb
    induction ha generalizing Ac with
    | nil => cases hb; exact .nil
    | cons hab _ ih => cases hb with
      | cons hbc t => exact .cons ⟨hab.1.trans hbc.1, rblg_forall₂_trans_rb hdisj hm hab.2 hbc.2⟩ (ih t)
  exact key h₁.abs h₂.abs

theorem RblgStRen.trans_rewriteList {ℓ₀ ℓ₁ : Loan} {pairs sub : List (Loan × Loan)}
    {v v_f : Val} {Ωa Ωb Ωc : State}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (hsub : ∀ p ∈ sub, p ∈ pairs) (hrew : RewriteBorrowShrList sub Ωb Ωc)
    (hnd : (Ωb.abs.map RegionAbs.absId).Nodup)
    (h₁ : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωc := by
  induction hrew generalizing Ωa with
  | nil => exact h₁
  | @cons ℓ_a ℓ_r rest Ω₀ Ω₁ Ω₂ hstep _ ih =>
    have hres := rb_rewriteBorrowShr_toRes hstep
    have hst := RbStRen.of_rewrite hres hnd
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by
      have heq : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ_a ℓ_r) A.vals B.vals) xs ys →
          ys.map RegionAbs.absId = xs.map RegionAbs.absId := fun h2 => by
        induction h2 with | nil => rfl | cons h' _ ih' => simp [h'.1, ih']
      rw [heq hst.abs]; exact hnd
    exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd₁
      (h₁.trans_rbStRen hdisj (hsub _ List.mem_cons_self) hst)

theorem RblgStRen.env_fwd {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {Ωa Ωb : State}
    (h : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) {id : Ident} {w : Val} (hg : Ωa id = some w) :
    ∃ w', Ωb id = some w' ∧ RblgRen ℓ₀ ℓ₁ pairs v v_f w w' := by
  have := h.env id; rw [hg] at this
  cases hb : Ωb id with
  | none => rw [hb] at this; exact this.elim
  | some w' => rw [hb] at this; exact ⟨w', rfl, this⟩

theorem RblgStRen.env_bwd {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {Ωa Ωb : State}
    (h : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) {id : Ident} {w' : Val} (hg : Ωb id = some w') :
    ∃ w, Ωa id = some w ∧ RblgRen ℓ₀ ℓ₁ pairs v v_f w w' := by
  have := h.env id; rw [hg] at this
  cases ha : Ωa id with
  | none => rw [ha] at this; exact this.elim
  | some w => rw [ha] at this; exact ⟨w, rfl, this⟩

theorem rblg_forall₂_mem_left {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ {xs ys : List RegionAbs},
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals) xs ys →
      ∀ B ∈ ys, ∃ A ∈ xs, A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals
  | [], [], .nil => fun _ h => nomatch h
  | A :: _, _ :: _, .cons h t => fun B hB => by
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact ⟨A, List.mem_cons_self .., h⟩
    · obtain ⟨A', hA', h'⟩ := rblg_forall₂_mem_left t B hB'; exact ⟨A', List.mem_cons_of_mem _ hA', h'⟩

theorem rblg_forall₂_mem_right {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ {xs ys : List RegionAbs},
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals) xs ys →
      ∀ A ∈ xs, ∃ B ∈ ys, A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, B :: _, .cons h t => fun A hA => by
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ⟨B, List.mem_cons_self .., h⟩
    · obtain ⟨B', hB', h'⟩ := rblg_forall₂_mem_right t A hA'; exact ⟨B', List.mem_cons_of_mem _ hB', h'⟩

theorem rblg_forall₂_val_mem_left {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ {xs ys : List Val}, List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs ys →
      ∀ y ∈ ys, ∃ x ∈ xs, RblgRen ℓ₀ ℓ₁ pairs v v_f x y
  | [], [], .nil => fun _ h => nomatch h
  | x :: _, _ :: _, .cons h t => fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨x', hx', h'⟩ := rblg_forall₂_val_mem_left t y hy'; exact ⟨x', List.mem_cons_of_mem _ hx', h'⟩

theorem rblg_forall₂_val_mem_right {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} :
    ∀ {xs ys : List Val}, List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs ys →
      ∀ x ∈ xs, ∃ y ∈ ys, RblgRen ℓ₀ ℓ₁ pairs v v_f x y
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, y :: _, .cons h t => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y, List.mem_cons_self .., h⟩
    · obtain ⟨y', hy', h'⟩ := rblg_forall₂_val_mem_right t x hx'; exact ⟨y', List.mem_cons_of_mem _ hy', h'⟩

private theorem rblg_forall₂_any_eq {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {P : Val → Bool}
    (hP : ∀ x y, RblgRen ℓ₀ ℓ₁ pairs v v_f x y → P y = P x) : ∀ {xs ys : List Val},
    List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs ys → ys.any P = xs.any P
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [hP _ _ h, rblg_forall₂_any_eq hP t]

private theorem rblg_forall₂_listSumCnt {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val}
    {cnt : Val → Nat} (hc : ∀ x y, RblgRen ℓ₀ ℓ₁ pairs v v_f x y → cnt y = cnt x) : ∀ {xs ys : List Val},
    List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) xs ys → listSumCnt cnt ys = listSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    simp only [listSumCnt, List.map_cons, List.sum_cons] at *
    rw [hc _ _ h]; have := rblg_forall₂_listSumCnt hc t; simp only [listSumCnt] at this; omega

private theorem rblg_absSumCnt_eq {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {cnt : Val → Nat}
    (hc : ∀ x y, RblgRen ℓ₀ ℓ₁ pairs v v_f x y → cnt y = cnt x) : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RblgRen ℓ₀ ℓ₁ pairs v v_f) A.vals B.vals) xs ys →
    absSumCnt cnt ys = absSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [absSumCnt_cons, absSumCnt_cons, rblg_forall₂_listSumCnt hc h.2, rblg_absSumCnt_eq hc t]

theorem RblgStRen.contains_iff {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {Ωa Ωb : State}
    (h : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) {P : Val → Bool}
    (hP : ∀ x y, RblgRen ℓ₀ ℓ₁ pairs v v_f x y → P y = P x) :
    ((∃ id w, Ωb id = some w ∧ P w = Bool.true) ∨ (∃ A ∈ Ωb.abs, A.vals.any P = Bool.true)) ↔
    ((∃ id w, Ωa id = some w ∧ P w = Bool.true) ∨ (∃ A ∈ Ωa.abs, A.vals.any P = Bool.true)) := by
  constructor
  · rintro (⟨id, w', hg, hp⟩ | ⟨B, hB, hp⟩)
    · obtain ⟨w, hga, hr⟩ := h.env_bwd hg; exact .inl ⟨id, w, hga, by rw [← hP _ _ hr]; exact hp⟩
    · obtain ⟨A, hA, _, hr⟩ := rblg_forall₂_mem_left h.abs B hB
      exact .inr ⟨A, hA, by rw [← rblg_forall₂_any_eq hP hr]; exact hp⟩
  · rintro (⟨id, w, hg, hp⟩ | ⟨A, hA, hp⟩)
    · obtain ⟨w', hgb, hr⟩ := h.env_fwd hg; exact .inl ⟨id, w', hgb, by rw [hP _ _ hr]; exact hp⟩
    · obtain ⟨B, hB, _, hr⟩ := rblg_forall₂_mem_right h.abs A hA
      exact .inr ⟨B, hB, by rw [rblg_forall₂_any_eq hP hr]; exact hp⟩

theorem RblgStRen.atMostOne {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v_f : Val} {Ωa Ωb : State}
    (h : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) {cnt : Val → Nat}
    (hc : ∀ x y, RblgRen ℓ₀ ℓ₁ pairs v v_f x y → cnt y = cnt x)
    (ha : AtMostOneOf cnt Ωa) : AtMostOneOf cnt Ωb := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨fun id w hg => ?_, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => ?_, ?_, ?_⟩
  · obtain ⟨w₀, hga, hr⟩ := h.env_bwd hg; rw [hc _ _ hr]; exact h1 id w₀ hga
  · obtain ⟨u₁, hga₁, hr₁⟩ := h.env_bwd hg₁; obtain ⟨u₂, hga₂, hr₂⟩ := h.env_bwd hg₂
    rw [hc _ _ hr₂]; exact h2 id₁ id₂ u₁ u₂ hne hga₁ hga₂ (by rw [← hc _ _ hr₁]; exact hpos)
  · rw [rblg_absSumCnt_eq hc h.abs]; exact h3
  · rintro ⟨⟨id, w, hg, hpos⟩, habs⟩
    obtain ⟨w₀, hga, hr⟩ := h.env_bwd hg
    exact h4 ⟨⟨id, w₀, hga, by rw [← hc _ _ hr]; exact hpos⟩, by rw [← rblg_absSumCnt_eq hc h.abs]; exact habs⟩

theorem RblgStRen.findSharedLoanVal? {ℓ₀ ℓ₁ : Loan} {pairs splits : List (Loan × Loan)}
    {Ω_s : State} {v v_k v_f : Val} {Ωa Ωb : State}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits)
    (h : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ωa Ωb) {ℓ : Loan}
    (hfst : ℓ ∉ pairs.map Prod.fst) (hsnd : ℓ ∉ pairs.map Prod.snd)
    (h0 : ℓ ≠ ℓ₀) (h1 : ℓ ≠ ℓ₁) (hnv : ℓ ∉ v.allLoansShr) (hns : ℓ ∉ splits.map Prod.snd)
    (hua : AtMostOneOf (Val.countLoanShr ℓ) Ωa) :
    rblgOptRel ℓ₀ ℓ₁ pairs v v_f (Ωa.findSharedLoanVal? ℓ) (Ωb.findSharedLoanVal? ℓ) := by
  have hub := h.atMostOne (fun x y hr => (RblgRen.props hpart hr).2.2.2.2.2.1 ℓ hfst hsnd h0 h1 hnv hns) hua
  have fwd : ∀ w, Ωa.findSharedLoanVal? ℓ = some w →
      ∃ w', Ωb.findSharedLoanVal? ℓ = some w' ∧ RblgRen ℓ₀ ℓ₁ pairs v v_f w w' := fun w hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hua).mp hf with ⟨id, z, hg, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
    · obtain ⟨z', hgb, hr⟩ := h.env_fwd hg
      have hrel := RblgRen.findSharedLoan? hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inl ⟨id, z', hgb, hz'⟩), hrel⟩
    · obtain ⟨B, hB, _, hvals⟩ := rblg_forall₂_mem_right h.abs A hA
      obtain ⟨z', hz'_mem, hr⟩ := rblg_forall₂_val_mem_right hvals z hz_mem
      have hrel := RblgRen.findSharedLoan? hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inr ⟨B, hB, z', hz'_mem, hz'⟩), hrel⟩
  have bwd : ∀ w', Ωb.findSharedLoanVal? ℓ = some w' → ∃ w, Ωa.findSharedLoanVal? ℓ = some w := fun w' hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hub).mp hf with ⟨id, z', hg, hz⟩ | ⟨B, hB, z', hz_mem, hz⟩
    · obtain ⟨z, hga, hr⟩ := h.env_bwd hg
      have hrel := RblgRen.findSharedLoan? hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inl ⟨id, z, hga, hzz⟩)⟩
    · obtain ⟨A, hA, _, hvals⟩ := rblg_forall₂_mem_left h.abs B hB
      obtain ⟨z, hz_mem', hr⟩ := rblg_forall₂_val_mem_left hvals z' hz_mem
      have hrel := RblgRen.findSharedLoan? hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inr ⟨A, hA, z, hz_mem', hzz⟩)⟩
  cases hfa : Ωa.findSharedLoanVal? ℓ with
  | none =>
    cases hfb : Ωb.findSharedLoanVal? ℓ with
    | none => trivial
    | some w' => obtain ⟨w, hw⟩ := bwd w' hfb; rw [hfa] at hw; cases hw
  | some w =>
    obtain ⟨w', hfb, hr⟩ := fwd w hfa; rw [hfb]; exact hr

theorem srv_keep_valContainsSymWithTy {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) (τ : Ty) :
    valContainsSymWithTy v_k σ τ = Bool.true → valContainsSymWithTy v σ τ = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ _ _ => exact id
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    intro hc; simpa [valContainsSymWithTy] using ih (by simpa [valContainsSymWithTy] using hc)
  | pair _ _ _ iha ihb =>
    intro hc; simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
    exact hc.imp iha ihb

/-- `ReorgWF` of the general shared-loan reborrow target state (with nested shared loans). -/
theorem rblg_wf {Ω_l Ω₂ : State} {ρ ρ' : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {pairs splits : List (Loan × Loan)} {v v_k v_f : Val} {absId : AbsId}
    {regions : List RegionVar} {k_r k_l : HLLC.Expr} {hv_s : HLLC.Val}
    (hwf : ReorgWF Ω_l ρ)
    (hrel : StateRelHLLC Ω_l
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f.ty, .loanShr ℓ₀ v_k] }) k_r k_l)
    (hst : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ω_l Ω₂)
    (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalVal Ω_l ρ v (some hv_s)) (hbound : SrvBound ρ' v_f hv_s)
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ReorgWF (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f.ty, .loanShr ℓ₀ v_k] }) ρ' := by
  have hsymv : ∀ σ' τ', valContainsSymWithTy v σ' τ' = Bool.true →
      ∃ hv, ρ.lookup? (symVar σ') = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ') := fun σ' τ' h =>
    hwf.symWT σ' τ' (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using h))
  have hfc := srv_symWT_fresh hpart hsymv hev_v hbound
  refine reorgWF_of_stateRel hwf hrel (fun σ τ hc => ?_) ⟨fun _ _ _ => rfl, fun B hB w hw => ?_⟩
  · rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, w, hw, hws⟩
    · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
      rcases rblg_ren_valContainsSymWithTy hr σ τ hw with hw₀ | hwf'
      · have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (.inl ⟨id, w₀, hg₀, containsSym_of_valContainsSymWithTy hw₀⟩)
        rw [hρ σ hnf]; exact hwf.symWT σ τ (.inl ⟨id, w₀, hg₀, hw₀⟩)
      · exact hfc σ τ hwf'
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | hB
      · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
        obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
        rcases rblg_ren_valContainsSymWithTy hr σ τ hws with hws₀ | hwf'
        · have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
            hf (.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨w₀, hw₀, containsSym_of_valContainsSymWithTy hws₀⟩⟩)
          rw [hρ σ hnf]; exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w₀, hw₀, hws₀⟩)
        · exact hfc σ τ hwf'
      · subst B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp [valContainsSymWithTy] at hws
        · have hws' : valContainsSymWithTy v σ τ = Bool.true :=
            srv_keep_valContainsSymWithTy hpart σ τ (by simpa [valContainsSymWithTy] using hws)
          have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
            hf (EnvState.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hws'))
          rw [hρ σ hnf]; exact hsymv σ τ hws'
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | hB
    · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
      obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
      rw [(RblgRen.props hpart hr).2.2.2.2.2.2.1]; exact hwf.noNestedRef.2 B₀ hB₀ w₀ hw₀
    · subst B
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (SharedReborrowVal.noMut hpart).2.2.2.2.2.2.1

theorem splitPairsOnly_mem_pair {pairs : List (Loan × Loan)} {f : FracMap}
    (hnd_fst : (pairs.map Prod.fst).Nodup) (hnd_snd : (pairs.map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1) {p : Loan × Loan} (hp : p ∈ pairs) :
    splitPairsOnly pairs f p.1 = (f p.1).map ShrFrac.half ∧
    splitPairsOnly pairs f p.2 = (f p.1).map ShrFrac.half := by
  induction pairs with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q rest ih =>
    rcases q with ⟨ℓ_a, ℓ_r⟩
    simp only [List.map_cons, List.nodup_cons] at hnd_fst hnd_snd
    have hdisj' : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
      hdisj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hne : ℓ_r ≠ ℓ_a := hdisj _ List.mem_cons_self _ List.mem_cons_self
      simp [splitPairsOnly, hne]
    · have h1a : p.1 ≠ ℓ_a := fun e => hnd_fst.1 (e ▸ List.mem_map.mpr ⟨_, hp', rfl⟩)
      have h1r : p.1 ≠ ℓ_r := fun e => hdisj _ List.mem_cons_self p (List.mem_cons_of_mem _ hp') e.symm
      have h2a : p.2 ≠ ℓ_a := fun e => hdisj p (List.mem_cons_of_mem _ hp') _ List.mem_cons_self e
      have h2r : p.2 ≠ ℓ_r := fun e => hnd_snd.1 (e ▸ List.mem_map.mpr ⟨_, hp', rfl⟩)
      simpa [splitPairsOnly, h1a, h1r, h2a, h2r] using ih hnd_fst.2 hnd_snd.2 hdisj' hp'

/-- Total fraction accounting across `(ℓ₀, ℓ₁) :: splits` for `Le-Reborrow-SharedLoan`. -/
theorem rblg_total {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {f_pool pool₃ fA T T' : FracMap}
    {p₀ r : ShrFrac} {c : Loan → Bool}
    (hnd_fst : (((ℓ₀, ℓ₁) :: splits).map Prod.fst).Nodup)
    (hnd_snd : (((ℓ₀, ℓ₁) :: splits).map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ (ℓ₀, ℓ₁) :: splits, ∀ p₂ ∈ (ℓ₀, ℓ₁) :: splits, p₁.2 ≠ p₂.1)
    (hp₀ : f_pool ℓ₀ = some p₀) (hc₀ : c ℓ₀ = Bool.false)
    (hc_snd : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, c p.2 = Bool.false)
    (hfA : ∀ ℓ, fA ℓ = if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none)
    (hpool₃ : pool₃ = splitPoolMap c ((ℓ₀, ℓ₁) :: splits) f_pool)
    (hacct : rbAcctList ((ℓ₀, ℓ₁) :: splits) T T')
    (hT_none : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, T p.2 = none)
    (hr : optQpAdd (some p₀.half) (T' ℓ₀) = some r) :
    (∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      optQpAdd (pool₃ ℓ) (optQpAdd (T' ℓ) (optQpAdd (FracMap.single ℓ₁ r ℓ) (fA ℓ))) =
        optQpAdd (f_pool ℓ) (T ℓ)) ∧
    optQpAdd (pool₃ ℓ₁) (optQpAdd (T' ℓ₁) (optQpAdd (FracMap.single ℓ₁ r ℓ₁) (fA ℓ₁))) =
      optQpAdd (f_pool ℓ₀) (T ℓ₀) ∧
    optQpAdd (pool₃ ℓ₀) (optQpAdd (T' ℓ₀) (optQpAdd (FracMap.single ℓ₁ r ℓ₀) (fA ℓ₀))) = some r ∧
    ∀ p ∈ splits,
      optQpAdd (optQpAdd (pool₃ p.1) (optQpAdd (T' p.1) (optQpAdd (FracMap.single ℓ₁ r p.1) (fA p.1))))
               (optQpAdd (pool₃ p.2) (optQpAdd (T' p.2) (optQpAdd (FracMap.single ℓ₁ r p.2) (fA p.2)))) =
        optQpAdd (f_pool p.1) (T p.1) := by
  let pairs := (ℓ₀, ℓ₁) :: splits
  let pool₀ : FracMap := fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ
  have ⟨hd_pairs, hd_other⟩ := rbAcctList_disjoint hacct hnd_fst hnd_snd hdisj hT_none
  have hne : ℓ₁ ≠ ℓ₀ := hdisj _ List.mem_cons_self _ List.mem_cons_self
  have hmp0 := splitPairsOnly_mem_pair (f := pool₀) hnd_fst hnd_snd hdisj List.mem_cons_self
  have hp3₀ : pool₃ ℓ₀ = some p₀.half := by
    rw [hpool₃]; exact hmp0.1.trans (by simp [pool₀, hc₀, hp₀])
  have hp3₁ : pool₃ ℓ₁ = some p₀.half := by
    rw [hpool₃]; exact hmp0.2.trans (by simp [pool₀, hc₀, hp₀])
  refine ⟨fun ℓ h1 h2 => ?_, ?_, ?_, fun p hp => ?_⟩
  · have hne1 : ℓ ≠ ℓ₁ := fun e => h2 (e ▸ List.mem_cons_self)
    rw [hpool₃, splitPoolMap, splitPairsOnly_eq_of_not_mem h1 h2, hfA, hd_other ℓ h1 h2]
    simp only [FracMap.single_apply, beq_iff_eq, hne1, ↓reduceIte, optQpAdd_none_left]
    by_cases hcℓ : c ℓ = Bool.true
    · simp only [hcℓ, ↓reduceIte]
      apply srQv_inj; intro q
      have hh' := congrArg (fun x => srQv x q) (optQpAdd_half_self (f_pool ℓ))
      simp only [srQv_add] at hh' ⊢; grind
    · simp only [hcℓ, Bool.false_eq_true, ↓reduceIte, optQpAdd_none_right]
  · rw [hp3₁, hfA, hc_snd _ List.mem_cons_self, hp₀]
    simp only [Bool.false_eq_true, ↓reduceIte, FracMap.single_apply, beq_self_eq_true, optQpAdd_none_right]
    apply srQv_inj; intro q
    have hh := congrArg (fun x => srQv x q) (optQpAdd_half_self (some p₀))
    have h2 := congrArg (fun x => srQv x q) (hd_pairs _ List.mem_cons_self)
    have h3 := congrArg (fun x => srQv x q) hr
    simp only [Option.map_some, srQv_add] at hh h2 h3 ⊢; grind
  · rw [hp3₀, hfA, hc₀]
    simp only [Bool.false_eq_true, ↓reduceIte, FracMap.single_apply, beq_iff_eq, Ne.symm hne,
      optQpAdd_none_right]
    exact hr
  · have hpm := List.mem_cons_of_mem (ℓ₀, ℓ₁) hp
    have hmp := splitPairsOnly_mem_pair (f := pool₀) hnd_fst hnd_snd hdisj hpm
    have hp3_1 : pool₃ p.1 = (pool₀ p.1).map ShrFrac.half := hpool₃ ▸ hmp.1
    have hp3_2 : pool₃ p.2 = (pool₀ p.1).map ShrFrac.half := hpool₃ ▸ hmp.2
    have h1_not_snd : ℓ₁ ∉ splits.map Prod.snd := (List.nodup_cons.mp hnd_snd).1
    have hne_p1 : p.1 ≠ ℓ₁ := fun e => hdisj _ List.mem_cons_self p hpm e.symm
    have hne_p2 : p.2 ≠ ℓ₁ := fun e => h1_not_snd (e ▸ List.mem_map.mpr ⟨_, hp, rfl⟩)
    rw [hp3_1, hp3_2, hfA, hfA, hc_snd p hpm]
    simp only [Bool.false_eq_true, ↓reduceIte, FracMap.single_apply, beq_iff_eq, hne_p1, hne_p2,
      optQpAdd_none_left, optQpAdd_none_right]
    apply srQv_inj; intro q
    have hp0_add : optQpAdd (pool₀ p.1) (if c p.1 = Bool.true then (f_pool p.1).map ShrFrac.half else none) = f_pool p.1 := by
      by_cases hc1 : c p.1 = Bool.true
      · simp only [pool₀, hc1, ↓reduceIte]; exact optQpAdd_half_self _
      · simp only [pool₀, hc1, Bool.false_eq_true, ↓reduceIte, optQpAdd_none_right]
    have h0 := congrArg (fun x => srQv x q) hp0_add
    have h1 := congrArg (fun x => srQv x q) (optQpAdd_half_self (pool₀ p.1))
    have h2 := congrArg (fun x => srQv x q) (hd_pairs p hpm)
    simp only [srQv_add] at h0 h1 h2 ⊢; grind

