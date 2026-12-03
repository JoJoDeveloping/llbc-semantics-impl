import LeanDev.LLBCSharp.IrisWP.ReborrowEvalTransport

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

private theorem plain_keep_props {w : Val} (hp : w.isPlainVal = Bool.true) :
    (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false ∧
      w.containsBorrowMut ℓ = Bool.false) ∧
    absValNoNestedRef w = Bool.true ∧ activeLoanMutTys w = [] ∧ activeBorrowMutTys w = [] := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨a1, a2, a3, a4⟩ := ih₀ hp.1; obtain ⟨b1, b2, b3, b4⟩ := ih₁ hp.2
    exact ⟨fun ℓ => ⟨by simp [Val.containsBorrowShrRes, (a1 ℓ).1, (b1 ℓ).1],
      by simp [Val.containsLoanMut, (a1 ℓ).2.1, (b1 ℓ).2.1],
      by simp [Val.containsBorrowMut, (a1 ℓ).2.2, (b1 ℓ).2.2]⟩,
      by simp [absValNoNestedRef, a2, b2], by simp [activeLoanMutTys, a3, b3],
      by simp [activeBorrowMutTys, a4, b4]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem srv_keep_props {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    (∀ ℓ, v_k.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
      v.containsLoanMut ℓ = Bool.false ∧ v_k.containsLoanMut ℓ = Bool.false ∧
      v.containsBorrowMut ℓ = Bool.false ∧ v_k.containsBorrowMut ℓ = Bool.false) ∧
    absValNoNestedRef v = Bool.true ∧ absValNoNestedRef v_k = Bool.true ∧
    absValNoNestedRef v_f = Bool.true ∧ absBorrowMutPayloadOK v_k = absBorrowMutPayloadOK v ∧
    activeLoanMutTys v = [] ∧ activeLoanMutTys v_k = [] ∧
    activeBorrowMutTys v = [] ∧ activeBorrowMutTys v_k = [] ∧ v_k.ty = v.ty := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @sym _ _ _ hplain _ _ _ =>
    obtain ⟨hm1, hm2, hm3, hm4⟩ := plain_keep_props hplain
    exact ⟨fun ℓ => ⟨rfl, (hm1 ℓ).2.1, (hm1 ℓ).2.1, (hm1 ℓ).2.2, (hm1 ℓ).2.2⟩,
      hm2, hm2, rfl, rfl, hm3, hm3, hm4, hm4, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut,
      absValNoNestedRef, absBorrowMutPayloadOK, activeLoanMutTys, activeBorrowMutTys, Val.ty] using ih
  | pair _ _ _ iha ihb =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := iha
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := ihb
    exact ⟨fun ℓ => ⟨by simp [Val.containsBorrowShrRes, (a1 ℓ).1, (b1 ℓ).1],
      by simp [Val.containsLoanMut, (a1 ℓ).2.1, (b1 ℓ).2.1],
      by simp [Val.containsLoanMut, (a1 ℓ).2.2.1, (b1 ℓ).2.2.1],
      by simp [Val.containsBorrowMut, (a1 ℓ).2.2.2.1, (b1 ℓ).2.2.2.1],
      by simp [Val.containsBorrowMut, (a1 ℓ).2.2.2.2, (b1 ℓ).2.2.2.2]⟩,
      by simp [absValNoNestedRef, a2, b2], by simp [absValNoNestedRef, a3, b3],
      by simp [absValNoNestedRef, a4, b4], by simp [absBorrowMutPayloadOK, a5, b5],
      by simp [activeLoanMutTys, a6, b6], by simp [activeLoanMutTys, a7, b7],
      by simp [activeBorrowMutTys, a8, b8], by simp [activeBorrowMutTys, a9, b9],
      by simp [Val.ty, a10, b10]⟩

private theorem rb_containsLoan_eq_or' (ℓ : Loan) (w : Val) :
    w.containsLoan ℓ = (w.containsLoanShr ℓ || w.containsLoanMut ℓ ||
      w.containsBorrowShrRes ℓ || w.containsBorrowMut ℓ) := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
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

private theorem rb_countLoanShr_zero' {w : Val} {ℓ : Loan} (h : w.containsLoanShr ℓ = Bool.false) :
    w.countLoanShr ℓ = 0 := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | loanShr _ _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    simp [Val.countLoanShr, h.1, ih h.2]
  | pair _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    simp [Val.countLoanShr, iha h.1, ihb h.2]

theorem RblgRen.props_keep {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {Ω_s : State}
    {v v_k v_f w w' : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (h : RblgRen ℓ₀ ℓ₁ pairs v v_k w w') :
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
  obtain ⟨kp1, kp2, kp3, _, kp5, kp6, kp7, kp8, kp9, kp10⟩ := srv_keep_props hpart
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
    obtain ⟨r1, r2, r3, r4, _, _, _, r8, r9, r10, r11, r12⟩ := rb_valRewrites_props hrew
    have hns_v : ∀ ℓ, ℓ ∉ v.allLoansShr → v.containsLoanShr ℓ = Bool.false := fun ℓ h => by
      cases hc : v.containsLoanShr ℓ with
      | false => rfl
      | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) h
    have hns_vk : ∀ ℓ, ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → v_k.containsLoanShr ℓ = Bool.false :=
      fun ℓ h1 h2 => by
      cases hc : v_k.containsLoanShr ℓ with
      | false => rfl
      | true =>
        rcases hchar.2.1 ℓ hc with hm | hm
        · exact absurd hm h1
        · exact absurd hm h2
    refine ⟨fun ℓ _ _ h0 h1 hnv hns => ?_, fun ℓ => ?_, fun ℓ h1 h2 => ?_, fun ℓ => ?_,
      fun ℓ h1 h2 h0 h1' hnv hns => ?_, fun ℓ _ _ h0 h1 hnv hns => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1, r2 ℓ, hns_v ℓ hnv, hns_vk ℓ hnv hns]
    · simp [Val.containsLoanMut, r3 ℓ, (kp1 ℓ).2.1, (kp1 ℓ).2.2.1]
    · simp [Val.containsBorrowShrRes, r1 ℓ h1 h2, (kp1 ℓ).1]
    · simp [Val.containsBorrowMut, r4 ℓ, (kp1 ℓ).2.2.2.1, (kp1 ℓ).2.2.2.2]
    · simp only [rb_containsLoan_eq_or', Val.containsLoanShr, beq_false_of_ne h0, beq_false_of_ne h1',
        r2 ℓ, hns_v ℓ hnv, hns_vk ℓ hnv hns, Val.containsLoanMut, r3 ℓ, (kp1 ℓ).2.1, (kp1 ℓ).2.2.1,
        Val.containsBorrowShrRes, r1 ℓ h1 h2, (kp1 ℓ).1,
        Val.containsBorrowMut, r4 ℓ, (kp1 ℓ).2.2.2.1, (kp1 ℓ).2.2.2.2]
    · simp [Val.countLoanShr, beq_false_of_ne h0, beq_false_of_ne h1,
        rb_countLoanShr_zero' (by rw [r2 ℓ]; exact hns_vk ℓ hnv hns), rb_countLoanShr_zero' (hns_v ℓ hnv)]
    · simp [absValNoNestedRef, r8, kp2, kp3]
    · simp [absBorrowMutPayloadOK, r9, kp5]
    · simp [activeLoanMutTys, r10, kp6, kp7]
    · simp [activeBorrowMutTys, r11, kp8, kp9]
    · simp [Val.ty, r12, kp10]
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

private theorem RblgRen.findSharedLoan?_keep {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {Ω_s : State}
    {v v_k v_f w w' : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits)
    (h : RblgRen ℓ₀ ℓ₁ pairs v v_k w w') (ℓ : Loan)
    (h0 : ℓ ≠ ℓ₀) (h1 : ℓ ≠ ℓ₁) (hnv : ℓ ∉ v.allLoansShr) (hns : ℓ ∉ splits.map Prod.snd) :
    rblgOptRel ℓ₀ ℓ₁ pairs v v_k (w.findSharedLoan? ℓ) (w'.findSharedLoan? ℓ) := by
  have hchar := srv_loansShr_characterization hpart
  have hnv' : v.containsLoanShr ℓ = Bool.false := by
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) hnv
  have hnvk' : v_k.containsLoanShr ℓ = Bool.false := by
    cases hc : v_k.containsLoanShr ℓ with
    | false => rfl
    | true =>
      rcases hchar.2.1 ℓ hc with hm | hm
      · exact absurd hm hnv
      · exact absurd hm hns
  induction h with
  | refl _ => exact rblgOptRel_refl _ _ _ _ _ _
  | shr _ _ | res _ _ => trivial
  | node hrew =>
    have hvk'' : _ := (rb_valRewrites_props hrew).2.1 ℓ
    rw [hnvk'] at hvk''
    simp only [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), beq_false_of_ne (Ne.symm h1),
      Bool.false_eq_true, ↓reduceIte, rb_findSharedLoan?_none hnv', rb_findSharedLoan?_none hvk'']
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

theorem RblgStRen.findSharedLoanVal?_keep {ℓ₀ ℓ₁ : Loan} {pairs splits : List (Loan × Loan)}
    {Ω_s : State} {v v_k v_f : Val} {Ωa Ωb : State}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits)
    (h : RblgStRen ℓ₀ ℓ₁ pairs v v_k Ωa Ωb) {ℓ : Loan}
    (hfst : ℓ ∉ pairs.map Prod.fst) (hsnd : ℓ ∉ pairs.map Prod.snd)
    (h0 : ℓ ≠ ℓ₀) (h1 : ℓ ≠ ℓ₁) (hnv : ℓ ∉ v.allLoansShr) (hns : ℓ ∉ splits.map Prod.snd)
    (hua : AtMostOneOf (Val.countLoanShr ℓ) Ωa) :
    rblgOptRel ℓ₀ ℓ₁ pairs v v_k (Ωa.findSharedLoanVal? ℓ) (Ωb.findSharedLoanVal? ℓ) := by
  have hub := h.atMostOne (fun x y hr => (RblgRen.props_keep hpart hr).2.2.2.2.2.1 ℓ hfst hsnd h0 h1 hnv hns) hua
  have fwd : ∀ w, Ωa.findSharedLoanVal? ℓ = some w →
      ∃ w', Ωb.findSharedLoanVal? ℓ = some w' ∧ RblgRen ℓ₀ ℓ₁ pairs v v_k w w' := fun w hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hua).mp hf with ⟨id, z, hg, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
    · obtain ⟨z', hgb, hr⟩ := h.env_fwd hg
      have hrel := RblgRen.findSharedLoan?_keep hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inl ⟨id, z', hgb, hz'⟩), hrel⟩
    · obtain ⟨B, hB, _, hvals⟩ := rblg_forall₂_mem_right h.abs A hA
      obtain ⟨z', hz'_mem, hr⟩ := rblg_forall₂_val_mem_right hvals z hz_mem
      have hrel := RblgRen.findSharedLoan?_keep hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hz' : z'.findSharedLoan? ℓ with
      | none => rw [hz'] at hrel; exact hrel.elim
      | some w' =>
        rw [hz'] at hrel
        exact ⟨w', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inr ⟨B, hB, z', hz'_mem, hz'⟩), hrel⟩
  have bwd : ∀ w', Ωb.findSharedLoanVal? ℓ = some w' → ∃ w, Ωa.findSharedLoanVal? ℓ = some w := fun w' hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hub).mp hf with ⟨id, z', hg, hz⟩ | ⟨B, hB, z', hz_mem, hz⟩
    · obtain ⟨z, hga, hr⟩ := h.env_bwd hg
      have hrel := RblgRen.findSharedLoan?_keep hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
      cases hzz : z.findSharedLoan? ℓ with
      | none => rw [hzz] at hrel; exact hrel.elim
      | some w => exact ⟨w, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inl ⟨id, z, hga, hzz⟩)⟩
    · obtain ⟨A, hA, _, hvals⟩ := rblg_forall₂_mem_left h.abs B hB
      obtain ⟨z, hz_mem', hr⟩ := rblg_forall₂_val_mem_left hvals z' hz_mem
      have hrel := RblgRen.findSharedLoan?_keep hpart hr ℓ h0 h1 hnv hns; rw [hz] at hrel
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

theorem rblb_total {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {f_pool pool₃ fA T T' : FracMap}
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
    (hr : optQpAdd (some p₀.half) (T' ℓ₁) = some r) :
    (∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      optQpAdd (pool₃ ℓ) (optQpAdd (T' ℓ) (optQpAdd (FracMap.single ℓ₀ r ℓ) (fA ℓ))) =
        optQpAdd (f_pool ℓ) (T ℓ)) ∧
    optQpAdd (pool₃ ℓ₀) (optQpAdd (T' ℓ₀) (optQpAdd (FracMap.single ℓ₀ r ℓ₀) (fA ℓ₀))) =
      optQpAdd (f_pool ℓ₀) (T ℓ₀) ∧
    optQpAdd (pool₃ ℓ₁) (optQpAdd (T' ℓ₁) (optQpAdd (FracMap.single ℓ₀ r ℓ₁) (fA ℓ₁))) = some r ∧
    ∀ p ∈ splits,
      optQpAdd (optQpAdd (pool₃ p.1) (optQpAdd (T' p.1) (optQpAdd (FracMap.single ℓ₀ r p.1) (fA p.1))))
               (optQpAdd (pool₃ p.2) (optQpAdd (T' p.2) (optQpAdd (FracMap.single ℓ₀ r p.2) (fA p.2)))) =
        optQpAdd (f_pool p.1) (T p.1) := by
  let pool₀ : FracMap := fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ
  have ⟨hd_pairs, hd_other⟩ := rbAcctList_disjoint hacct hnd_fst hnd_snd hdisj hT_none
  have hne : ℓ₁ ≠ ℓ₀ := hdisj _ List.mem_cons_self _ List.mem_cons_self
  have hmp0 := splitPairsOnly_mem_pair (f := pool₀) hnd_fst hnd_snd hdisj List.mem_cons_self
  have hp3₀ : pool₃ ℓ₀ = some p₀.half := by
    rw [hpool₃]; exact hmp0.1.trans (by simp [pool₀, hc₀, hp₀])
  have hp3₁ : pool₃ ℓ₁ = some p₀.half := by
    rw [hpool₃]; exact hmp0.2.trans (by simp [pool₀, hc₀, hp₀])
  refine ⟨fun ℓ h1 h2 => ?_, ?_, ?_, fun p hp => ?_⟩
  · have hne0 : ℓ ≠ ℓ₀ := fun e => h1 (e ▸ List.mem_cons_self)
    rw [hpool₃, splitPoolMap, splitPairsOnly_eq_of_not_mem h1 h2, hfA, hd_other ℓ h1 h2]
    simp only [FracMap.single_apply, beq_iff_eq, hne0, ↓reduceIte, optQpAdd_none_left]
    by_cases hcℓ : c ℓ = Bool.true
    · simp only [hcℓ, ↓reduceIte]
      apply srQv_inj; intro q
      have hh' := congrArg (fun x => srQv x q) (optQpAdd_half_self (f_pool ℓ))
      simp only [srQv_add] at hh' ⊢; grind
    · simp only [hcℓ, Bool.false_eq_true, ↓reduceIte, optQpAdd_none_right]
  · rw [hp3₀, hfA, hc₀, hp₀]
    simp only [Bool.false_eq_true, ↓reduceIte, FracMap.single_apply, beq_self_eq_true, optQpAdd_none_right]
    apply srQv_inj; intro q
    have hh := congrArg (fun x => srQv x q) (optQpAdd_half_self (some p₀))
    have h2 := congrArg (fun x => srQv x q) (hd_pairs _ List.mem_cons_self)
    have h3 := congrArg (fun x => srQv x q) hr
    simp only [Option.map_some, srQv_add] at hh h2 h3 ⊢; grind
  · rw [hp3₁, hfA, hc_snd _ List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte, FracMap.single_apply, beq_iff_eq, hne,
      optQpAdd_none_right]
    exact hr
  · have hpm := List.mem_cons_of_mem (ℓ₀, ℓ₁) hp
    have hmp := splitPairsOnly_mem_pair (f := pool₀) hnd_fst hnd_snd hdisj hpm
    have hp3_1 : pool₃ p.1 = (pool₀ p.1).map ShrFrac.half := hpool₃ ▸ hmp.1
    have hp3_2 : pool₃ p.2 = (pool₀ p.1).map ShrFrac.half := hpool₃ ▸ hmp.2
    have h0_not_fst : ℓ₀ ∉ splits.map Prod.fst := (List.nodup_cons.mp hnd_fst).1
    have hne_p1 : p.1 ≠ ℓ₀ := fun e => h0_not_fst (e ▸ List.mem_map.mpr ⟨_, hp, rfl⟩)
    have hne_p2 : p.2 ≠ ℓ₀ := fun e => hdisj p hpm _ List.mem_cons_self e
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

theorem rblb_wf {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω₂ : State} {ρ ρ' : SemEnv Eff} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {pairs splits : List (Loan × Loan)} {v v_k v_f : Val} {absId : AbsId}
    {regions : List RegionVar} {k_r k_l : ContITree Eff R} {hv_s : DataVal}
    (hwf : ReorgWF Ω_l ρ)
    (hrel : StateRelITree Ω_l
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k.ty, .loanShr ℓ₁ v_f] }) k_r k_l)
    (hnonNested : hrel.IsNonNested)
    (hst : RblgStRen ℓ₀ ℓ₀ pairs v v_k Ω_l Ω₂)
    (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalValData Ω_l ρ.vars v (some hv_s)) (hbound : SrvBound ρ'.vars v_f hv_s)
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ))
    (hprojs : Ω₂.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs))) :
    ReorgWF (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k.ty, .loanShr ℓ₁ v_f] }) ρ' := by
  have hsymv : ∀ σ' τ', valContainsSymWithTy v σ' τ' = Bool.true →
      ∃ hv, ρ.vars.lookup? (.sym σ') = some hv ∧ DataValHasTy hv (eraseTyData τ') := fun σ' τ' h =>
    hwf.symWT σ' τ' (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using h))
  have hfc := srv_symWT_fresh hpart hsymv hev_v hbound
  have hno_sb := srv_no_symB hpart
  have hmut := srv_activeMutData_nil hpart
  have hty_vk := hpart.ty_eq.1
  have hany_vk : ∀ σ τ, valContainsAnySymWithTy v_k σ τ = Bool.true →
      stateContainsAnySymWithTy Ω_l σ τ ∨
        (∀ A ∈ Ω_l.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) := fun σ τ hc =>
    .inl (stateContainsAnySymWithTy_of_lookup hlook
      (by simpa [valContainsAnySymWithTy] using srv_keep_valContainsAnySymWithTy hpart σ τ hc))
  have hproj₂ : StateProjWF Ω₂ :=
    hst.stateProjWF hwf.wf.allUniqueAbs hwf.projWF hprojs hty_vk
      hno_sb.1 hno_sb.2.1 hmut.1 hmut.2.2.1 hmut.2.1 hmut.2.2.2.1 hany_vk
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k.ty, .loanShr ℓ₁ v_f] }
  have hproj_new : StateProjWF (Ω₂.pushAbs A_new) := by
    refine hproj₂.pushAbs_empty_projs rfl ?_ ?_ ?_ ?_
    · simp [A_new, RegionAbs.inSlotData, RegionAbs.loansMutData, Val.activeLoansMutData, hmut.2.2.2.2.1]
    · simp [A_new, RegionAbs.outSlotData, RegionAbs.borrowsMutData, Val.activeBorrowsMutData, hmut.2.2.2.2.2]
    · intro w hw σ
      simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · simpa [valContainsSymB] using hno_sb.2.2 σ
    · intro w hw σ τ hc B hB ℓ τ' hkp
      simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hB_orig : ∃ A₀ ∈ Ω_l.abs, A₀.projs = B.projs := by
        have hmem : (B.absId, B.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) := by
          rw [← hprojs]; exact List.mem_map_of_mem hB
        obtain ⟨A₀, hA₀, heq⟩ := List.mem_map.mp hmem
        exact ⟨A₀, hA₀, (Prod.mk.inj heq).2⟩
      obtain ⟨A₀, hA₀, hp_eq⟩ := hB_orig
      rcases hw with rfl | rfl
      · cases hc
      · rcases srv_fresh_valContainsAnySymWithTy hpart σ τ (by simpa [valContainsAnySymWithTy] using hc) with hv | hfresh
        · exact hwf.projWF.noKeyPresInValSyms A₀ hA₀ ℓ σ τ' (hp_eq ▸ hkp)
            ⟨τ, stateContainsAnySymWithTy_of_lookup hlook (by simpa [valContainsAnySymWithTy] using hv)⟩
        · exact rb_freshSym_not_keyPres hfresh A₀ hA₀ ℓ τ' (hp_eq ▸ hkp)
  refine reorgWF_of_stateRel hwf hrel hnonNested (fun σ τ hc => ?_) ⟨fun _ _ _ => rfl, fun B hB w hw => ?_⟩ hproj_new
  · rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, w, hw, hws⟩
    · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
      rcases rblg_ren_valContainsSymWithTy hr σ τ hw with hw₀ | hwk
      · have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (.inl ⟨id, w₀, hg₀, containsSym_of_valContainsSymWithTy hw₀⟩)
        change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
        rw [hρ σ hnf]; exact hwf.symWT σ τ (.inl ⟨id, w₀, hg₀, hw₀⟩)
      · have hwv := srv_keep_valContainsSymWithTy hpart σ τ hwk
        have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (EnvStateITree.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hwv))
        change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
        rw [hρ σ hnf]; exact hsymv σ τ hwv
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | hB
      · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
        obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
        rcases rblg_ren_valContainsSymWithTy hr σ τ hws with hws₀ | hwk
        · have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
            hf (.inr ⟨B₀, hB₀, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨w₀, hw₀, containsSym_of_valContainsSymWithTy hws₀⟩⟩)
          change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
          rw [hρ σ hnf]; exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w₀, hw₀, hws₀⟩)
        · have hwv := srv_keep_valContainsSymWithTy hpart σ τ hwk
          have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (EnvStateITree.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hwv))
          change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
          rw [hρ σ hnf]; exact hsymv σ τ hwv
      · subst B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp [valContainsSymWithTy] at hws
        · exact hfc σ τ (by simpa [valContainsSymWithTy] using hws)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | hB
    · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
      obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
      rw [(RblgRen.props_keep hpart hr).2.2.2.2.2.2.1]; exact hwf.noNestedRef.2 B₀ hB₀ w₀ hw₀
    · subst B
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (srv_keep_props hpart).2.2.2.1

theorem rblb_evalVal_transport {Ω_l Ω_o : State} {ρ ρ' : DataEnv} {ℓ₀ ℓ₁ : Loan}
    {pairs splits : List (Loan × Loan)} {v v_k v_f : Val} {hv_s : DataVal}
    (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hev_v : EvalValData Ω_l ρ v (some hv_s)) (hbound : SrvBound ρ' v_f hv_s)
    (hfind : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option DataVal},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) → Ω_l.findSharedLoanVal? ℓ_s = some w → EvalValData Ω_l ρ w hv? →
      ∃ w_d, Ω_o.findSharedLoanVal? ℓ_d = some w_d ∧
        (RblgRen ℓ₀ ℓ₀ pairs v v_k w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites pairs w_k w_d ∨ (∃ hv, hv? = some hv ∧ SrvBound ρ' w_f hv ∧ ValRewrites pairs w_f w_d))))
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ)) :
    ∀ {z : Val} {hv? : Option DataVal}, (∀ σ, z.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ) →
      EvalValData Ω_l ρ z hv? →
      (∀ z', RblgRen ℓ₀ ℓ₀ pairs v v_k z z' → EvalValData Ω_o ρ' z' hv?) ∧
      (∀ z_k z_f sp, SharedReborrowVal Ω_l z z_k z_f sp →
        (∀ z_k', ValRewrites pairs z_k z_k' → EvalValData Ω_o ρ' z_k' hv?) ∧
        (∀ hv, hv? = some hv → SrvBound ρ' z_f hv → ∀ z_f', ValRewrites pairs z_f z_f' → EvalValData Ω_o ρ' z_f' (some hv))) := by
  let _ := ℓ₁
  have _ := hev_v
  have _ := hbound
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; exact .lit l
    · cases hs with
      | lit => cases hr; exact .lit l
      | sym _ _ _ _ => cases hr; exact .lit l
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
  | symB σ' τ' =>
    have hnf : ¬ Ω_l.FreshSym σ' := hns σ' (by simp [Val.containsSym])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; rw [← hρ σ' hnf]; exact .symB σ' τ'
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | bot τ | loanMut _ τ | ignored τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr <;> constructor
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hhv
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    obtain ⟨ih0a, ih0b⟩ := ih₀ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    obtain ⟨ih1a, ih1b⟩ := ih₁ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .pair (ih0a _ (.refl _)) (ih1a _ (.refl _))
      | pair r₀ r₁ => exact .pair (ih0a _ r₀) (ih1a _ r₁)
    · cases hs with
      | pair hs₀ hs₁ _ =>
        cases hr with | pair r₀ r₁ => exact .pair ((ih0b _ _ _ hs₀).1 _ r₀) ((ih1b _ _ _ hs₁).1 _ r₁)
      | sym _ _ _ _ =>
        cases hr with | pair r₀ r₁ => exact .pair (ih0a _ (.of_valRewrites r₀)) (ih1a _ (.of_valRewrites r₁))
    · cases hs with
      | pair hs₀ hs₁ _ =>
        cases hb with | pair hb₀ hb₁ =>
          cases hv₀? with
          | none => simp [pairDataOpt] at hhv
          | some a =>
            cases hv₁? with
            | none => simp [pairDataOpt] at hhv
            | some b =>
              simp only [pairDataOpt_some_some, Option.some.injEq] at hhv
              cases hhv
              cases hr with | pair r₀ r₁ =>
                exact .pair ((ih0b _ _ _ hs₀).2 _ rfl hb₀ _ r₀) ((ih1b _ _ _ hs₁).2 _ rfl hb₁ _ r₁)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @left w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .left τ (iha _ (.refl _))
      | left _ r => exact .left τ (iha _ r)
    · cases hs with
      | left _ hs₀ => cases hr with | left _ r => exact .left τ ((ihb _ _ _ hs₀).1 _ r)
      | sym _ _ _ _ => cases hr with | left _ r => exact .left τ (iha _ (.of_valRewrites r))
    · cases hs with
      | left _ hs₀ =>
        cases hb with | left _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq] at hhv; cases hhv
            cases hr with | left _ r => exact .left τ ((ihb _ _ _ hs₀).2 _ rfl hb₀ _ r)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @right w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .right τ (iha _ (.refl _))
      | right _ r => exact .right τ (iha _ r)
    · cases hs with
      | right _ hs₀ => cases hr with | right _ r => exact .right τ ((ihb _ _ _ hs₀).1 _ r)
      | sym _ _ _ _ => cases hr with | right _ r => exact .right τ (iha _ (.of_valRewrites r))
    · cases hs with
      | right _ hs₀ =>
        cases hb with | right _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq] at hhv; cases hhv
            cases hr with | right _ r => exact .right τ ((ihb _ _ _ hs₀).2 _ rfl hb₀ _ r)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @borrowMut ℓ' w hv? _ ih =>
    obtain ⟨iha, _⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun _ _ _ _ _ => ?_⟩⟩
    · cases hr with
      | refl => exact .borrowMut ℓ' (iha _ (.refl _))
      | borrowMut _ r => exact .borrowMut ℓ' (iha _ r)
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @loanShr ℓ' w hv? hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .loanShr ℓ' (iha _ (.refl _))
      | node hrew => exact .loanShr ℓ₀ ((ihb _ _ _ hpart).1 _ hrew)
      | loanShr _ r => exact .loanShr ℓ' (iha _ r)
    · cases hs with
      | sym _ _ _ _ => cases hr with | loanShr _ r => exact .loanShr ℓ' (iha _ (.of_valRewrites r))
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
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvStateITree.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', RblgRen ℓ₀ ℓ₀ pairs v v_k (.borrowShr ℓ' τ') z' → EvalValData Ω_o ρ' z' hv? := by
      intro z' hr
      have step : ∀ {ℓ_d : Loan}, (ℓ_d = ℓ' ∨ (ℓ', ℓ_d) ∈ pairs) →
          EvalValData Ω_o ρ' (.borrowShr ℓ_d τ') hv? := fun h_or => by
        obtain ⟨w_d, hf_d, hcases⟩ := hfind h_or hf hew
        refine .borrowShr τ' hf_d ?_
        rcases hcases with hr_w | ⟨w_k, w_f, sp, hsrv, h_or2⟩
        · exact iha _ hr_w
        · rcases h_or2 with hr_k | ⟨hv, rfl, hb_f, hr_f⟩
          · exact (ihb _ _ _ hsrv).1 _ hr_k
          · exact (ihb _ _ _ hsrv).2 _ rfl hb_f _ hr_f
      cases hr with | refl => exact step (.inl rfl) | shr hm => exact step (.inr hm)
    refine ⟨part1, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv _ z_f' hr => ?_⟩⟩
    · cases hs with
      | borrowShr _ _ => exact part1 _ (.of_valRewrites hr)
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with
      | borrowShr _ _ => rw [← hhv]; exact part1 _ (.of_valRewrites hr)
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @borrowRes ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvStateITree.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', RblgRen ℓ₀ ℓ₀ pairs v v_k (.borrowRes ℓ' τ') z' → EvalValData Ω_o ρ' z' hv? := by
      intro z' hr
      have step : ∀ {ℓ_d : Loan}, (ℓ_d = ℓ' ∨ (ℓ', ℓ_d) ∈ pairs) →
          EvalValData Ω_o ρ' (.borrowRes ℓ_d τ') hv? := fun h_or => by
        obtain ⟨w_d, hf_d, hcases⟩ := hfind h_or hf hew
        refine .borrowRes τ' hf_d ?_
        rcases hcases with hr_w | ⟨w_k, w_f, sp, hsrv, h_or2⟩
        · exact iha _ hr_w
        · rcases h_or2 with hr_k | ⟨hv, rfl, hb_f, hr_f⟩
          · exact (ihb _ _ _ hsrv).1 _ hr_k
          · exact (ihb _ _ _ hsrv).2 _ rfl hb_f _ hr_f
      cases hr with | refl => exact step (.inl rfl) | res hm => exact step (.inr hm)
    refine ⟨part1, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun _ _ _ _ _ => ?_⟩⟩
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain

end LeanDev.LLBCSharp.IrisWP
