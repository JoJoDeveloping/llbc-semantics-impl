/-
  Milestone M2 (§4.5 of `AI/reborrow_shared_sorries_plan.md`):
  - Freshness transfer backward across `reborrowSharedBorrow` (`reborrowSB_freshLoan_back`)
    and `reborrowSharedLoan` (`reborrowSL_freshLoan_back`).
  - `RewriteBorrowShrList` split-insertion and split-membership helpers for `.var x`:
    `RewriteBorrowShrList.cons_split_step` and `RewriteBorrowShrList.mem_split_step`.
-/
import LeanDev.LLBCSharp.StateWF.Semantics

namespace LeanDev.LLBCSharp

/-! ## 1. `SharedReborrowVal` Tree-Sum and Split-Loan Helpers -/

theorem SharedReborrowVal.split_fst_has_loanShr {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) {p : Loan × Loan} (hp : p ∈ splits) :
    1 ≤ v_k.treeSum (fLoanShr p.1) ∨ 1 ≤ v_f.treeSum (fLoanShr p.1) := by
  induction hpart with
  | lit | borrowShr | sym => cases hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₁ ih₂ =>
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · rcases ih₁ hp₁ with h | h
      · left; simp only [Val.treeSum]; omega
      · right; simp only [Val.treeSum]; omega
    · rcases ih₂ hp₂ with h | h
      · left; simp only [Val.treeSum]; omega
      · right; simp only [Val.treeSum]; omega
  | loanShr_keep _ ih =>
    rcases ih hp with h | h
    · left; simp only [Val.treeSum]; omega
    · right; exact h
  | loanShr_fresh _ ih =>
    rcases ih hp with h | h
    · left; exact h
    · right; simp only [Val.treeSum]; omega
  | @loanShr_split_keep ℓ_a ℓ_r w wk wf splits' _ ih =>
    cases hp with
    | head =>
      left
      change 1 ≤ fLoanShr ℓ_a (.loanShr ℓ_a .unit) + wk.treeSum (fLoanShr ℓ_a)
      simp [fLoanShr]
    | tail _ hp' =>
      rcases ih hp' with h | h
      · left; simp only [Val.treeSum]; omega
      · right; simp only [Val.treeSum]; omega
  | @loanShr_split_fresh ℓ_a ℓ_r w wk wf splits' _ ih =>
    cases hp with
    | head =>
      right
      change 1 ≤ fLoanShr ℓ_a (.loanShr ℓ_a .unit) + wf.treeSum (fLoanShr ℓ_a)
      simp [fLoanShr]
    | tail _ hp' =>
      rcases ih hp' with h | h
      · left; simp only [Val.treeSum]; omega
      · right; simp only [Val.treeSum]; omega

theorem SharedReborrowVal.treeSum_le_add {f : Val → Nat} {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) :
    v.treeSum f ≤ v_k.treeSum f + v_f.treeSum f := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => omega
  | left _ _ ih | right _ _ ih =>
    simp only [Val.treeSum] at ih ⊢; omega
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.treeSum] at ih₁ ih₂ ⊢; omega
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp only [Val.treeSum] at ih ⊢; omega

theorem Val.treeSum_fLoanShr_le_fLoanAny (ℓ : Loan) (u : Val) :
    u.treeSum (fLoanShr ℓ) ≤ u.treeSum (fLoanAny ℓ) := by
  induction u with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.treeSum, fLoanShr, fLoanAny]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.treeSum] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.treeSum]; omega
  | borrowMut ℓ' _ ih =>
    simp only [Val.treeSum, fLoanShr, fLoanAny]; omega
  | loanShr ℓ' _ ih =>
    simp only [Val.treeSum, fLoanShr, fLoanAny]; omega

/-! ## 2. Forward `AnyValTree` Transfer Across `RewriteBorrowShr`, `RewriteBorrowShrRes`, and `RewriteBorrowShrList` -/

theorem RewriteBorrowShr.anyValTree_forward {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf : ∀ τ, f (.borrowShr ℓ₀ τ) = 0)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | @step Ω_a Ω_b h τ hprev hlook hupd huniq ih =>
    have hinv : Ω_b.update h (.borrowShr ℓ₀ τ) = some Ω_a :=
      (State.update_idem hupd (.borrowShr ℓ₀ τ)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    rcases State.AnyValTree.of_update hinv ih with h₂ | hpos
    · exact h₂
    · simp [Val.treeSum, hf] at hpos

theorem RewriteBorrowShrRes.anyValTree_forward {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf_s : ∀ τ, f (.borrowShr ℓ₀ τ) = 0)
    (hf_r : ∀ τ, f (.borrowRes ℓ₀ τ) = 0)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | @stepShr Ω_a Ω_b h τ hprev hlook hupd huniq ih =>
    have hinv : Ω_b.update h (.borrowShr ℓ₀ τ) = some Ω_a :=
      (State.update_idem hupd (.borrowShr ℓ₀ τ)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    rcases State.AnyValTree.of_update hinv ih with h₂ | hpos
    · exact h₂
    · simp [Val.treeSum, hf_s] at hpos
  | @stepRes Ω_a Ω_b h τ hprev hlook hupd huniq ih =>
    have hinv : Ω_b.update h (.borrowRes ℓ₀ τ) = some Ω_a :=
      (State.update_idem hupd (.borrowRes ℓ₀ τ)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    rcases State.AnyValTree.of_update hinv ih with h₂ | hpos
    · exact h₂
    · simp [Val.treeSum, hf_r] at hpos

theorem RewriteBorrowShrList.anyValTree_forward {f : Val → Nat}
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hf : ∀ p ∈ splits, ∀ τ, f (.borrowShr p.1 τ) = 0)
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | nil _ => exact hany
  | cons hstep _ ih =>
    exact ih (fun p hp => hf p (.tail _ hp))
      (hstep.anyValTree_forward (hf _ (.head _)) hany)

/-! ## 3. Freshness Transfer Backward (§4.5: `reborrowSB_freshLoan_back` and `reborrowSL_freshLoan_back`) -/

/-- Freshness transfer backward for `reborrowSharedBorrow` (§4.5):
    if `ℓ` is fresh in `Ω_r.pushAbs { absId, regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }`,
    then `ℓ` is fresh in `Ω_l`, `ℓ ≠ ℓ₀`, `ℓ ≠ ℓ₁`, and `ℓ` is distinct from both components of
    every pair in `splits`. -/
theorem reborrowSB_freshLoan_back
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_r :
      (Ω_r.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ_b, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ)
    (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide | assumption) :
    Ω_l.FreshLoan ℓ ∧ ℓ ≠ ℓ₀ ∧ ℓ ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ ≠ p.1 ∧ ℓ ≠ p.2) := by
  let A_new : RegionAbs :=
    { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ_b, .loanShr ℓ₁ v_fresh] }
  have hmem_A : A_new ∈ (Ω_r.pushAbs A_new).abs := by
    simp [State.pushAbs]
  have hnot_any_push : ¬ (Ω_r.pushAbs A_new).AnyValTree (fLoanAny ℓ) := by
    intro hany
    exact hfresh_r ((State.containsLoan_iff_anyValTree _ ℓ).mpr hany)
  have hnot_any_r : ¬ Ω_r.AnyValTree (fLoanAny ℓ) := by
    rintro (⟨id, u, hid, hpos⟩ | ⟨B, hB, u, hu, hpos⟩)
    · exact hnot_any_push (Or.inl ⟨id, u, hid, hpos⟩)
    · exact hnot_any_push (Or.inr ⟨B, List.mem_append_left _ hB, u, hu, hpos⟩)
  have hne₀ : ℓ ≠ ℓ₀ := by
    rintro rfl
    apply hnot_any_push
    refine Or.inr ⟨A_new, hmem_A, .borrowShr ℓ τ_b, by simp [A_new], ?_⟩
    simp [Val.treeSum, fLoanAny]
  have hne₁ : ℓ ≠ ℓ₁ := by
    rintro rfl
    apply hnot_any_push
    refine Or.inr ⟨A_new, hmem_A, .loanShr ℓ v_fresh, by simp [A_new], ?_⟩
    simp [Val.treeSum, fLoanAny]
  have hvf_zero : v_fresh.treeSum (fLoanAny ℓ) = 0 := by
    cases h : v_fresh.treeSum (fLoanAny ℓ) with
    | zero => rfl
    | succ n =>
      exfalso
      apply hnot_any_push
      refine Or.inr ⟨A_new, hmem_A, .loanShr ℓ₁ v_fresh, by simp [A_new], ?_⟩
      simp only [Val.treeSum]
      omega
  have hnot_any_loanShr₁ : ¬ Ω₁.AnyValTree (fLoanShr ℓ) := by
    intro hany₁
    have hany₂ : Ω₂.AnyValTree (fLoanShr ℓ) :=
      hrew.anyValTree_forward (fun _ => rfl) hany₁
    have hany_r : Ω_r.AnyValTree (fLoanShr ℓ) :=
      hrewSplits.anyValTree_forward (fun _ _ _ => rfl) hany₂
    rcases hany_r with ⟨id, u, hid, hpos⟩ | ⟨B, hB, u, hu, hpos⟩
    · exact hnot_any_r (Or.inl ⟨id, u, hid,
        Nat.le_trans hpos (Val.treeSum_fLoanShr_le_fLoanAny ℓ u)⟩)
    · exact hnot_any_r (Or.inr ⟨B, hB, u, hu,
        Nat.le_trans hpos (Val.treeSum_fLoanShr_le_fLoanAny ℓ u)⟩)
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) :=
    State.lookup_of_update hupd
  have hvk_loanShr_zero : v_keep.treeSum (fLoanShr ℓ) = 0 := by
    cases h : v_keep.treeSum (fLoanShr ℓ) with
    | zero => rfl
    | succ n =>
      exfalso
      apply hnot_any_loanShr₁
      refine State.AnyValTree.of_lookup hlook₁ ?_
      simp only [Val.treeSum]
      omega
  have hvf_loanShr_zero : v_fresh.treeSum (fLoanShr ℓ) = 0 := by
    have hle := Val.treeSum_fLoanShr_le_fLoanAny ℓ v_fresh
    omega
  have hsplits : ∀ p ∈ splits, ℓ ≠ p.1 ∧ ℓ ≠ p.2 := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases hpart.split_fst_has_loanShr hp with hk | hf
      · omega
      · omega
    · rintro rfl
      rcases hpart.split_has_loanShr hp with hk | hf
      · omega
      · omega
  have hnot_any₁ : ¬ Ω₁.AnyValTree (fLoanAny ℓ) := by
    intro hany₁
    have hf₀ : ∀ τ, fLoanAny ℓ (.borrowShr ℓ₀ τ) = 0 := fun _ => by
      simp [fLoanAny, beq_false_of_ne hne₀]
    have hany₂ : Ω₂.AnyValTree (fLoanAny ℓ) :=
      hrew.anyValTree_forward hf₀ hany₁
    have hany_r : Ω_r.AnyValTree (fLoanAny ℓ) :=
      hrewSplits.anyValTree_forward
        (fun p hp _ => by simp [fLoanAny, beq_false_of_ne (hsplits p hp).1])
        hany₂
    exact hnot_any_r hany_r
  have hvk_zero : v_keep.treeSum (fLoanAny ℓ) = 0 := by
    cases h : v_keep.treeSum (fLoanAny ℓ) with
    | zero => rfl
    | succ n =>
      exfalso
      apply hnot_any₁
      refine State.AnyValTree.of_lookup hlook₁ ?_
      simp only [Val.treeSum]
      omega
  have hv_zero : v.treeSum (fLoanAny ℓ) = 0 := by
    have hle := hpart.treeSum_le_add (f := fLoanAny ℓ)
    omega
  have hfresh_l : Ω_l.FreshLoan ℓ := by
    intro hcon_l
    have hany_l : Ω_l.AnyValTree (fLoanAny ℓ) :=
      (State.containsLoan_iff_anyValTree _ ℓ).mp hcon_l
    have hinv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd (.loanShr ℓ₀ v)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hloan)
    rcases State.AnyValTree.of_update hinv hany_l with hany₁ | hpos
    · exact hnot_any₁ hany₁
    · simp only [Val.treeSum, fLoanAny, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte,
        hv_zero] at hpos
      omega
  exact ⟨hfresh_l, hne₀, hne₁, hsplits⟩

/-- Freshness transfer backward for `reborrowSharedLoan` (§4.5):
    if `ℓ` is fresh in `Ω_r.pushAbs { absId, regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }`,
    then `ℓ` is fresh in `Ω_l`, `ℓ ≠ ℓ₀`, `ℓ ≠ ℓ₁`, and `ℓ` is distinct from both components of
    every pair in `splits`. -/
theorem reborrowSL_freshLoan_back
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_r :
      (Ω_r.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ_b, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ)
    (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide | assumption) :
    Ω_l.FreshLoan ℓ ∧ ℓ ≠ ℓ₀ ∧ ℓ ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ ≠ p.1 ∧ ℓ ≠ p.2) := by
  let A_new : RegionAbs :=
    { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ_b, .loanShr ℓ₀ v_keep] }
  have hmem_A : A_new ∈ (Ω_r.pushAbs A_new).abs := by
    simp [State.pushAbs]
  have hnot_any_push : ¬ (Ω_r.pushAbs A_new).AnyValTree (fLoanAny ℓ) := by
    intro hany
    exact hfresh_r ((State.containsLoan_iff_anyValTree _ ℓ).mpr hany)
  have hnot_any_r : ¬ Ω_r.AnyValTree (fLoanAny ℓ) := by
    rintro (⟨id, u, hid, hpos⟩ | ⟨B, hB, u, hu, hpos⟩)
    · exact hnot_any_push (Or.inl ⟨id, u, hid, hpos⟩)
    · exact hnot_any_push (Or.inr ⟨B, List.mem_append_left _ hB, u, hu, hpos⟩)
  have hne₁ : ℓ ≠ ℓ₁ := by
    rintro rfl
    apply hnot_any_push
    refine Or.inr ⟨A_new, hmem_A, .borrowShr ℓ τ_b, by simp [A_new], ?_⟩
    simp [Val.treeSum, fLoanAny]
  have hne₀ : ℓ ≠ ℓ₀ := by
    rintro rfl
    apply hnot_any_push
    refine Or.inr ⟨A_new, hmem_A, .loanShr ℓ v_keep, by simp [A_new], ?_⟩
    simp [Val.treeSum, fLoanAny]
  have hvk_zero : v_keep.treeSum (fLoanAny ℓ) = 0 := by
    cases h : v_keep.treeSum (fLoanAny ℓ) with
    | zero => rfl
    | succ n =>
      exfalso
      apply hnot_any_push
      refine Or.inr ⟨A_new, hmem_A, .loanShr ℓ₀ v_keep, by simp [A_new], ?_⟩
      simp only [Val.treeSum]
      omega
  have hnot_any_loanShr₁ : ¬ Ω₁.AnyValTree (fLoanShr ℓ) := by
    intro hany₁
    have hany₂ : Ω₂.AnyValTree (fLoanShr ℓ) :=
      hrew.anyValTree_forward (fun _ => rfl) (fun _ => rfl) hany₁
    have hany_r : Ω_r.AnyValTree (fLoanShr ℓ) :=
      hrewSplits.anyValTree_forward (fun _ _ _ => rfl) hany₂
    rcases hany_r with ⟨id, u, hid, hpos⟩ | ⟨B, hB, u, hu, hpos⟩
    · exact hnot_any_r (Or.inl ⟨id, u, hid,
        Nat.le_trans hpos (Val.treeSum_fLoanShr_le_fLoanAny ℓ u)⟩)
    · exact hnot_any_r (Or.inr ⟨B, hB, u, hu,
        Nat.le_trans hpos (Val.treeSum_fLoanShr_le_fLoanAny ℓ u)⟩)
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) :=
    State.lookup_of_update hupd
  have hvf_loanShr_zero : v_fresh.treeSum (fLoanShr ℓ) = 0 := by
    cases h : v_fresh.treeSum (fLoanShr ℓ) with
    | zero => rfl
    | succ n =>
      exfalso
      apply hnot_any_loanShr₁
      refine State.AnyValTree.of_lookup hlook₁ ?_
      simp only [Val.treeSum]
      omega
  have hvk_loanShr_zero : v_keep.treeSum (fLoanShr ℓ) = 0 := by
    have hle := Val.treeSum_fLoanShr_le_fLoanAny ℓ v_keep
    omega
  have hsplits : ∀ p ∈ splits, ℓ ≠ p.1 ∧ ℓ ≠ p.2 := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases hpart.split_fst_has_loanShr hp with hk | hf
      · omega
      · omega
    · rintro rfl
      rcases hpart.split_has_loanShr hp with hk | hf
      · omega
      · omega
  have hnot_any₁ : ¬ Ω₁.AnyValTree (fLoanAny ℓ) := by
    intro hany₁
    have hf₀_s : ∀ τ, fLoanAny ℓ (.borrowShr ℓ₀ τ) = 0 := fun _ => by
      simp [fLoanAny, beq_false_of_ne hne₀]
    have hf₀_r : ∀ τ, fLoanAny ℓ (.borrowRes ℓ₀ τ) = 0 := fun _ => by
      simp [fLoanAny, beq_false_of_ne hne₀]
    have hany₂ : Ω₂.AnyValTree (fLoanAny ℓ) :=
      hrew.anyValTree_forward hf₀_s hf₀_r hany₁
    have hany_r : Ω_r.AnyValTree (fLoanAny ℓ) :=
      hrewSplits.anyValTree_forward
        (fun p hp _ => by simp [fLoanAny, beq_false_of_ne (hsplits p hp).1])
        hany₂
    exact hnot_any_r hany_r
  have hvf_zero : v_fresh.treeSum (fLoanAny ℓ) = 0 := by
    cases h : v_fresh.treeSum (fLoanAny ℓ) with
    | zero => rfl
    | succ n =>
      exfalso
      apply hnot_any₁
      refine State.AnyValTree.of_lookup hlook₁ ?_
      simp only [Val.treeSum]
      omega
  have hv_zero : v.treeSum (fLoanAny ℓ) = 0 := by
    have hle := hpart.treeSum_le_add (f := fLoanAny ℓ)
    omega
  have hfresh_l : Ω_l.FreshLoan ℓ := by
    intro hcon_l
    have hany_l : Ω_l.AnyValTree (fLoanAny ℓ) :=
      (State.containsLoan_iff_anyValTree _ ℓ).mp hcon_l
    have hinv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd (.loanShr ℓ₀ v)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    rcases State.AnyValTree.of_update hinv hany_l with hany₁ | hpos
    · exact hnot_any₁ hany₁
    · simp only [Val.treeSum, fLoanAny, beq_false_of_ne hne₀, Bool.false_eq_true, ↓reduceIte,
        hv_zero] at hpos
      omega
  exact ⟨hfresh_l, hne₀, hne₁, hsplits⟩

/-! ## 4. `RewriteBorrowShrList` Split-Insertion and Split-Membership Helpers -/

theorem RewriteBorrowShr.set_ne_root {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {id : Ident}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hnone : Ω₀ id = none) (w : Val) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₀.set id w) (Ω₁.set id w) := by
  induction hrew with
  | refl => exact .refl _
  | @step Ω_a Ω_b h τ hprev hlook hupd huniq ih =>
    have hnone_a : Ω_a id = none := (hprev.eq_none_iff id).mp hnone
    have hne : h.root ≠ .id id := State.root_ne_id_of_lookup_of_eq_none hlook hnone_a
    exact .step ih
      (by rw [State.lookup_set_ne_root _ w hne, hlook])
      (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)

theorem RewriteBorrowShrRes.set_ne_root {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {id : Ident}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hnone : Ω₀ id = none) (w : Val) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₀.set id w) (Ω₁.set id w) := by
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_a Ω_b h τ hprev hlook hupd huniq ih =>
    have hnone_a : Ω_a id = none := (hprev.eq_none_iff id).mp hnone
    have hne : h.root ≠ .id id := State.root_ne_id_of_lookup_of_eq_none hlook hnone_a
    exact .stepShr ih
      (by rw [State.lookup_set_ne_root _ w hne, hlook])
      (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
  | @stepRes Ω_a Ω_b h τ hprev hlook hupd huniq ih =>
    have hnone_a : Ω_a id = none := (hprev.eq_none_iff id).mp hnone
    have hne : h.root ≠ .id id := State.root_ne_id_of_lookup_of_eq_none hlook hnone_a
    exact .stepRes ih
      (by rw [State.lookup_set_ne_root _ w hne, hlook])
      (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)

theorem RewriteBorrowShrList.set_ne_root {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} {id : Ident}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (hnone : Ω₀ id = none) (w : Val) :
    RewriteBorrowShrList splits (Ω₀.set id w) (Ω₁.set id w) := by
  induction hrew with
  | nil Ω => exact .nil (Ω.set id w)
  | cons hstep _ ih =>
    exact .cons (hstep.set_ne_root hnone w) (ih ((hstep.eq_none_iff id).mp hnone))

theorem RewriteBorrowShr.step_set_var {ℓ_a ℓ_r : Loan} {τ : Ty} {Ω₀ Ω₁ : State} {x : Var}
    (hrew : RewriteBorrowShr ℓ_a ℓ_r Ω₀ Ω₁) (hx : Ω₀ (.var x) = none) :
    RewriteBorrowShr ℓ_a ℓ_r
      (Ω₀.set (.var x) (.borrowShr ℓ_a τ))
      (Ω₁.set (.var x) (.borrowShr ℓ_r τ)) := by
  have hrew' := hrew.set_ne_root hx (.borrowShr ℓ_a τ)
  have hlook : (Ω₁.set (.var x) (.borrowShr ℓ_a τ)).lookup (.id (.var x)) = some (.borrowShr ℓ_a τ) := by
    simp [State.lookup]
  have hupd :
      (Ω₁.set (.var x) (.borrowShr ℓ_a τ)).update (.id (.var x)) (.borrowShr ℓ_r τ) =
        some (Ω₁.set (.var x) (.borrowShr ℓ_r τ)) :=
    State.update_idem (h := .id (.var x)) rfl (.borrowShr ℓ_r τ)
  exact .step hrew' hlook hupd trivial

theorem RewriteBorrowShrRes.stepShr_set_var {ℓ_a ℓ_r : Loan} {τ : Ty} {Ω₀ Ω₁ : State} {x : Var}
    (hrew : RewriteBorrowShrRes ℓ_a ℓ_r Ω₀ Ω₁) (hx : Ω₀ (.var x) = none) :
    RewriteBorrowShrRes ℓ_a ℓ_r
      (Ω₀.set (.var x) (.borrowShr ℓ_a τ))
      (Ω₁.set (.var x) (.borrowShr ℓ_r τ)) := by
  have hrew' := hrew.set_ne_root hx (.borrowShr ℓ_a τ)
  have hlook : (Ω₁.set (.var x) (.borrowShr ℓ_a τ)).lookup (.id (.var x)) = some (.borrowShr ℓ_a τ) := by
    simp [State.lookup]
  have hupd :
      (Ω₁.set (.var x) (.borrowShr ℓ_a τ)).update (.id (.var x)) (.borrowShr ℓ_r τ) =
        some (Ω₁.set (.var x) (.borrowShr ℓ_r τ)) :=
    State.update_idem (h := .id (.var x)) rfl (.borrowShr ℓ_r τ)
  exact .stepShr hrew' hlook hupd trivial

/-- Prepending a new split `(ℓ_a, ℓ_r)` to `RewriteBorrowShrList splits Ω₂ Ω_r` while simultaneously
    rewriting a fresh variable `x` from `.borrowShr ℓ_a τ` to `.borrowShr ℓ_r τ`. -/
theorem RewriteBorrowShrList.cons_split_step
    {splits : List (Loan × Loan)} {Ω₂ Ω_r : State} {x : Var} {ℓ_a ℓ_r : Loan} {τ : Ty}
    (hrew : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hx : Ω₂ (.var x) = none) :
    RewriteBorrowShrList ((ℓ_a, ℓ_r) :: splits)
      (Ω₂.set (.var x) (.borrowShr ℓ_a τ))
      (Ω_r.set (.var x) (.borrowShr ℓ_r τ)) := by
  exact .cons ((RewriteBorrowShr.refl Ω₂).step_set_var hx) (hrew.set_ne_root hx (.borrowShr ℓ_r τ))

/-- Given `(ℓ_a, ℓ_r) ∈ splits` and `RewriteBorrowShrList splits Ω₂ Ω_r`, a fresh variable `x`
    can be rewritten from `.borrowShr ℓ_a τ` to `.borrowShr ℓ_r τ` along the existing `splits` step. -/
theorem RewriteBorrowShrList.mem_split_step
    {splits : List (Loan × Loan)} {Ω₂ Ω_r : State} {x : Var} {ℓ_a ℓ_r : Loan} {τ : Ty}
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hrew : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hx : Ω₂ (.var x) = none) :
    RewriteBorrowShrList splits
      (Ω₂.set (.var x) (.borrowShr ℓ_a τ))
      (Ω_r.set (.var x) (.borrowShr ℓ_r τ)) := by
  induction hrew with
  | nil _ => cases hmem
  | @cons ℓ_a' ℓ_r' splits' Ω_a Ω_b Ω_c hstep hrest ih =>
    have hx_b : Ω_b (.var x) = none := (hstep.eq_none_iff (.var x)).mp hx
    cases hmem with
    | head =>
      exact .cons (hstep.step_set_var hx) (hrest.set_ne_root hx_b (.borrowShr ℓ_r τ))
    | tail _ hmem' =>
      exact .cons (hstep.set_ne_root hx (.borrowShr ℓ_a τ)) (ih hmem' hx_b)

/-! ## Section 5: Lookup Preservation & Disjointness across `RewriteBorrowShr*` -/

theorem Hole.Disjoint.append_right {h₁ h₂ : Hole} (vh : ValHole)
    (hd : h₁.Disjoint h₂) : h₁.Disjoint (h₂.append vh) := by
  induction vh generalizing h₂ with
  | here => simpa [Hole.append] using hd
  | step vh δ ih =>
    simpa [Hole.append] using Hole.Disjoint.step_right δ (ih hd)

theorem Hole.Disjoint.append_left {h₁ h₂ : Hole} (vh : ValHole)
    (hd : h₁.Disjoint h₂) : (h₁.append vh).Disjoint h₂ :=
  (Hole.Disjoint.append_right vh hd.symm).symm

theorem Hole.Disjoint.step_loanShr_append_right {h₁ h₂ : Hole} (vh : ValHole)
    (hd : h₁.Disjoint h₂) : h₁.Disjoint ((h₂.step .loanShr).append vh) :=
  Hole.Disjoint.append_right vh (Hole.Disjoint.step_right .loanShr hd)

theorem Val.containsBorrowShrRes_of_lookup
    {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u)
    (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan hcon

theorem Val.congr_of_lookup_update {α : Type} {f : Val → α}
    (hcong : ∀ {a a'}, f a' = f a →
      (∀ b, f (.pair a' b) = f (.pair a b) ∧ f (.pair b a') = f (.pair b a)) ∧
      (∀ τ, f (.left a' τ) = f (.left a τ) ∧ f (.right a' τ) = f (.right a τ)) ∧
      (∀ ℓ', f (.borrowMut ℓ' a') = f (.borrowMut ℓ' a) ∧ f (.loanShr ℓ' a') = f (.loanShr ℓ' a)))
    {u s w u' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some s) (hupd : u.update vh w = some u') (hfw : f w = f s) :
    f u' = f u := by
  induction vh generalizing s w u' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd; exact hfw
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).1 v₁).1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).1 v₀).2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.1 τ₁).1
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.1 τ₀).2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.2 ℓ').1
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.2 ℓ').2

theorem Val.canTakeImmBor_of_update
    {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (himm : w.canTakeImmBor = u.canTakeImmBor) :
    v'.canTakeImmBor = v.canTakeImmBor :=
  Val.congr_of_lookup_update (f := Val.canTakeImmBor)
    (by intro a a' h; simp [Val.canTakeImmBor, h]) hlook hupd himm

theorem Val.ty_of_update
    {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hty : w.ty = u.ty) :
    v'.ty = v.ty :=
  Val.congr_of_lookup_update (f := Val.ty)
    (by intro a a' h; simp [Val.ty, h]) hlook hupd hty

theorem Val.outerLoanShr?_of_update_prepend
    {v u' v' : Val} {δ₀ : ValStep} {vh : ValHole}
    (hupd : v.update (Hole.ValHole.prepend δ₀ vh) u' = some v') :
    v'.outerLoanShr? = v.outerLoanShr? := by
  induction vh generalizing u' v' with
  | here =>
    cases δ₀ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd <;>
      split at hupd <;> try contradiction
    all_goals rename_i hm; cases hm; simp only [Option.some.injEq] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem Val.outerLoanShr?_of_update_nonLoanShr
    {v u u' v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh u' = some v')
    (hu : u.outerLoanShr? = none)
    (hu' : u'.outerLoanShr? = none) :
    v'.outerLoanShr? = v.outerLoanShr? := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hu'.trans hu.symm
  · exact Val.outerLoanShr?_of_update_prepend hupd

/-- Backward exact lookup preservation across `RewriteBorrowShr`: if `Ω₂.lookup h = some v`
    and `v` does not contain `.borrowShr ℓ₁` or `.borrowRes ℓ₁`, then `Ω₁.lookup h = some v`. -/
theorem RewriteBorrowShr.lookup_eq_of_not_containsBorrowShr
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v)
    (hno : v.containsBorrowShrRes ℓ₁ = Bool.false) :
    Ω₁.lookup h = some v := by
  induction hrew generalizing v with
  | refl => exact hlook₂
  | @step Ω_a Ω_b h_s τ_s hrew_ab hlook_s hupd_s _ ih =>
    have hlook_s₂ : Ω_b.lookup h_s = some (.borrowShr ℓ₁ τ_s) :=
      State.lookup_of_update hupd_s
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s₂ (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook₂ vh] at hlook_s₂
      have hcon := Val.containsBorrowShrRes_of_lookup (ℓ := ℓ₁) hlook_s₂ (by simp [Val.containsBorrowShrRes])
      rw [hno] at hcon
      contradiction
    · have hlook_a : Ω_a.lookup h = some v := by
        rw [← State.lookup_of_update_disjoint hdisj hupd_s]
        exact hlook₂
      exact ih hlook_a hno

/-- Forward exact lookup preservation across `RewriteBorrowShr`: if `Ω₁.lookup h = some v`
    and `v` does not contain `.borrowShr ℓ₀` or `.borrowRes ℓ₀`, then `Ω₂.lookup h = some v`. -/
theorem RewriteBorrowShr.lookup_forward_eq_of_not_containsBorrowShr
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v)
    (hno : v.containsBorrowShrRes ℓ₀ = Bool.false) :
    Ω₂.lookup h = some v := by
  induction hrew with
  | refl => exact hlook₁
  | @step Ω_a Ω_b h_s τ_s hrew_ab hlook_s hupd_s _ ih =>
    have hlook_a : Ω_a.lookup h = some v := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook_a vh] at hlook_s
      have hcon := Val.containsBorrowShrRes_of_lookup (ℓ := ℓ₀) hlook_s (by simp [Val.containsBorrowShrRes])
      rw [hno] at hcon
      contradiction
    · rw [State.lookup_of_update_disjoint hdisj hupd_s]
      exact hlook_a

/-- Backward exact lookup preservation across `RewriteBorrowShrRes`: if `Ω₂.lookup h = some v`
    and `v` does not contain `.borrowShr ℓ₁` or `.borrowRes ℓ₁`, then `Ω₁.lookup h = some v`. -/
theorem RewriteBorrowShrRes.lookup_eq_of_not_containsBorrowShrRes
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v)
    (hno : v.containsBorrowShrRes ℓ₁ = Bool.false) :
    Ω₁.lookup h = some v := by
  induction hrew generalizing v with
  | refl => exact hlook₂
  | @stepShr Ω_a Ω_b h_s τ_s hrew_ab hlook_s hupd_s _ ih =>
    have hlook_s₂ : Ω_b.lookup h_s = some (.borrowShr ℓ₁ τ_s) :=
      State.lookup_of_update hupd_s
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s₂ (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook₂ vh] at hlook_s₂
      have hcon := Val.containsBorrowShrRes_of_lookup (ℓ := ℓ₁) hlook_s₂ (by simp [Val.containsBorrowShrRes])
      rw [hno] at hcon
      contradiction
    · have hlook_a : Ω_a.lookup h = some v := by
        rw [← State.lookup_of_update_disjoint hdisj hupd_s]
        exact hlook₂
      exact ih hlook_a hno
  | @stepRes Ω_a Ω_b h_s τ_s hrew_ab hlook_s hupd_s _ ih =>
    have hlook_s₂ : Ω_b.lookup h_s = some (.borrowRes ℓ₁ τ_s) :=
      State.lookup_of_update hupd_s
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s₂ (Val.isAtomic_borrowRes ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook₂ vh] at hlook_s₂
      have hcon := Val.containsBorrowShrRes_of_lookup (ℓ := ℓ₁) hlook_s₂ (by simp [Val.containsBorrowShrRes])
      rw [hno] at hcon
      contradiction
    · have hlook_a : Ω_a.lookup h = some v := by
        rw [← State.lookup_of_update_disjoint hdisj hupd_s]
        exact hlook₂
      exact ih hlook_a hno
/-- Forward exact lookup preservation across `RewriteBorrowShrRes`: if `Ω₁.lookup h = some v`
    and `v` does not contain `.borrowShr ℓ₀` or `.borrowRes ℓ₀`, then `Ω₂.lookup h = some v`. -/
theorem RewriteBorrowShrRes.lookup_forward_eq_of_not_containsBorrowShrRes
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v)
    (hno : v.containsBorrowShrRes ℓ₀ = Bool.false) :
    Ω₂.lookup h = some v := by
  induction hrew with
  | refl => exact hlook₁
  | @stepShr Ω_a Ω_b h_s τ_s hrew_ab hlook_s hupd_s _ ih =>
    have hlook_a : Ω_a.lookup h = some v := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook_a vh] at hlook_s
      have hcon := Val.containsBorrowShrRes_of_lookup (ℓ := ℓ₀) hlook_s (by simp [Val.containsBorrowShrRes])
      rw [hno] at hcon
      contradiction
    · rw [State.lookup_of_update_disjoint hdisj hupd_s]
      exact hlook_a
  | @stepRes Ω_a Ω_b h_s τ_s hrew_ab hlook_s hupd_s _ ih =>
    have hlook_a : Ω_a.lookup h = some v := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_s (Val.isAtomic_borrowRes ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook_a vh] at hlook_s
      have hcon := Val.containsBorrowShrRes_of_lookup (ℓ := ℓ₀) hlook_s (by simp [Val.containsBorrowShrRes])
      rw [hno] at hcon
      contradiction
    · rw [State.lookup_of_update_disjoint hdisj hupd_s]
      exact hlook_a

/-- Backward exact lookup preservation across `RewriteBorrowShrList`: if `Ω₂.lookup h = some v`
    and `v` does not contain any target borrow `p.2` of `p ∈ splits`, then `Ω₁.lookup h = some v`. -/
theorem RewriteBorrowShrList.lookup_eq_of_not_containsBorrowShr
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v)
    (hno : ∀ p ∈ splits, v.containsBorrowShrRes p.2 = Bool.false) :
    Ω₁.lookup h = some v := by
  induction hrew with
  | nil _ => exact hlook₂
  | @cons ℓ_a ℓ_r splits' Ω_a Ω_b Ω_c hstep hrest ih =>
    have hlook_b : Ω_b.lookup h = some v :=
      ih hlook₂ (fun p hp => hno p (List.mem_cons_of_mem _ hp))
    exact hstep.lookup_eq_of_not_containsBorrowShr hlook_b
      (hno (ℓ_a, ℓ_r) List.mem_cons_self)

/-- Forward exact lookup preservation across `RewriteBorrowShrList`: if `Ω₁.lookup h = some v`
    and `v` does not contain any source borrow `p.1` of `p ∈ splits`, then `Ω₂.lookup h = some v`. -/
theorem RewriteBorrowShrList.lookup_forward_eq_of_not_containsBorrowShr
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v)
    (hno : ∀ p ∈ splits, v.containsBorrowShrRes p.1 = Bool.false) :
    Ω₂.lookup h = some v := by
  induction hrew with
  | nil _ => exact hlook₁
  | @cons ℓ_a ℓ_r splits' Ω_a Ω_b Ω_c hstep hrest ih =>
    have hlook_b : Ω_b.lookup h = some v :=
      hstep.lookup_forward_eq_of_not_containsBorrowShr hlook₁
        (hno (ℓ_a, ℓ_r) List.mem_cons_self)
    exact ih hlook_b (fun p hp => hno p (List.mem_cons_of_mem _ hp))

/-- Unconditional backward structural lookup and domain preservation across `RewriteBorrowShr`. -/
theorem RewriteBorrowShr.lookup_preserve
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ x, Ω₂.inDom x → Ω₁.inDom x) ∧
    (∀ {h : Hole} {v₂ : Val}, Ω₂.lookup h = some v₂ →
      ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.sizeof = v₂.sizeof ∧ v₁.canTakeImmBor = v₂.canTakeImmBor ∧
        v₁.outerLoanShr? = v₂.outerLoanShr? ∧
        (∀ a b, v₂ = .pair a b → ∃ a' b', v₁ = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, v₂ = .left a τ → ∃ a', v₁ = .left a' τ) ∧
        (∀ b τ, v₂ = .right b τ → ∃ b', v₁ = .right b' τ) ∧
        (∀ ℓ a, v₂ = .borrowMut ℓ a → ∃ a', v₁ = .borrowMut ℓ a') ∧
        (∀ ℓ a, v₂ = .loanShr ℓ a → ∃ a', v₁ = .loanShr ℓ a') ∧
        (∀ ℓ τ, v₂ = .borrowShr ℓ τ → v₁ = .borrowShr ℓ τ ∨ (ℓ = ℓ₁ ∧ v₁ = .borrowShr ℓ₀ τ))) := by
  induction hrew with
  | refl =>
    refine ⟨fun _ h => h, fun hlook => ⟨_, hlook, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro a b rfl; exact ⟨a, b, rfl, rfl⟩
    · rintro a τ rfl; exact ⟨a, rfl⟩
    · rintro b τ rfl; exact ⟨b, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ τ rfl; exact Or.inl rfl
  | @step Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_dom, ih_look⟩ := ih
    refine ⟨fun x hx => ih_dom x (by
      simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hx ⊢
      rwa [← State.update_eq_none_iff hlook_b hupd_b (.var x)]), ?_⟩
    intro h v₂ hlook₂
    have hlook_b' := State.lookup_of_update hupd_b
    by_cases hp : h_b.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hlook_b' vh] at hlook₂
      obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hlook₂
      obtain ⟨v₁, hlook₁, hsz, himm, hout, _, _, _, _, _, hbor⟩ := ih_look (by simpa using hlook_b)
      refine ⟨v₁, by simpa using hlook₁, hsz, himm, hout, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · intro ℓ τ hEq; injection hEq with hEq_ℓ hEq_τ; subst hEq_ℓ hEq_τ
        rcases hbor ℓ₀ τ_b rfl with rfl | ⟨_, rfl⟩ <;> exact Or.inr ⟨rfl, rfl⟩
    · by_cases hp' : h.IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · exact False.elim (hp (Hole.isPrefixOf_refl _))
        · obtain ⟨v_a, hlook_a⟩ : ∃ v_a, Ω_a.lookup h = some v_a := by
            cases ha : Ω_a.lookup h with
            | none => rw [State.lookup_append_none ha] at hlook_b; cases hlook_b
            | some v_a => exact ⟨v_a, rfl⟩
          obtain ⟨v_b', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ₀ vh') hupd_b
          rw [State.lookup_of_update hΩ_upd] at hlook₂; injection hlook₂ with hEq; subst hEq
          have hva_sub : v_a.lookup (Hole.ValHole.prepend δ₀ vh') = some (.borrowShr ℓ₀ τ_b) := by
            rw [← State.lookup_append hlook_a, hlook_b]
          obtain ⟨v₁, hlook₁, hsz₁, himm₁, hout₁, hpr, hl, hr, hbm, hls, _⟩ := ih_look hlook_a
          have hsz_ab := Val.update_sizeof_eq hva_sub hv_upd rfl
          have himm_ab := Val.canTakeImmBor_of_update hva_sub hv_upd rfl
          have hout_ab := Val.outerLoanShr?_of_update_prepend hv_upd
          rw [Val.update_prepend] at hv_upd
          rw [Val.lookup_prepend] at hva_sub
          refine ⟨v₁, hlook₁, hsz₁.trans hsz_ab.symm, himm₁.trans himm_ab.symm, hout₁.trans hout_ab.symm,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro a b rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨u', hu'_upd, hEq'⟩ := hv_upd; try cases hEq'
            · simp only [Val.lookup, Option.bind_some] at hva_sub
              obtain ⟨a₁, b₁, rfl, hsz_a⟩ := hpr _ _ rfl
              exact ⟨a₁, b₁, rfl, hsz_a.trans (Val.update_sizeof_eq hva_sub hu'_upd rfl).symm⟩
            · exact hpr _ _ rfl
          · rintro a τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hl _ _ rfl
          · rintro b τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hr _ _ rfl
          · rintro ℓ a rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hbm _ _ rfl
          · rintro ℓ a rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hls _ _ rfl
          · rintro ℓ τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
      · rw [State.lookup_of_update_disjoint ⟨hp, hp'⟩ hupd_b] at hlook₂
        exact ih_look hlook₂

/-- Unconditional backward structural lookup and domain preservation across `RewriteBorrowShrRes`. -/
theorem RewriteBorrowShrRes.lookup_preserve
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ x, Ω₂.inDom x → Ω₁.inDom x) ∧
    (∀ {h : Hole} {v₂ : Val}, Ω₂.lookup h = some v₂ →
      ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.sizeof = v₂.sizeof ∧ v₁.canTakeImmBor = v₂.canTakeImmBor ∧
        v₁.outerLoanShr? = v₂.outerLoanShr? ∧
        (∀ a b, v₂ = .pair a b → ∃ a' b', v₁ = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, v₂ = .left a τ → ∃ a', v₁ = .left a' τ) ∧
        (∀ b τ, v₂ = .right b τ → ∃ b', v₁ = .right b' τ) ∧
        (∀ ℓ a, v₂ = .borrowMut ℓ a → ∃ a', v₁ = .borrowMut ℓ a') ∧
        (∀ ℓ a, v₂ = .loanShr ℓ a → ∃ a', v₁ = .loanShr ℓ a') ∧
        (∀ ℓ τ, v₂ = .borrowShr ℓ τ → v₁ = .borrowShr ℓ τ ∨ (ℓ = ℓ₁ ∧ v₁ = .borrowShr ℓ₀ τ))) := by
  induction hrew with
  | refl =>
    refine ⟨fun _ h => h, fun hlook => ⟨_, hlook, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro a b rfl; exact ⟨a, b, rfl, rfl⟩
    · rintro a τ rfl; exact ⟨a, rfl⟩
    · rintro b τ rfl; exact ⟨b, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ τ rfl; exact Or.inl rfl
  | @stepShr Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_dom, ih_look⟩ := ih
    refine ⟨fun x hx => ih_dom x (by
      simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hx ⊢
      rwa [← State.update_eq_none_iff hlook_b hupd_b (.var x)]), ?_⟩
    intro h v₂ hlook₂
    have hlook_b' := State.lookup_of_update hupd_b
    by_cases hp : h_b.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hlook_b' vh] at hlook₂
      obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hlook₂
      obtain ⟨v₁, hlook₁, hsz, himm, hout, _, _, _, _, _, hbor⟩ := ih_look (by simpa using hlook_b)
      refine ⟨v₁, by simpa using hlook₁, hsz, himm, hout, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · intro ℓ τ hEq; injection hEq with hEq_ℓ hEq_τ; subst hEq_ℓ hEq_τ
        rcases hbor ℓ₀ τ_b rfl with rfl | ⟨_, rfl⟩ <;> exact Or.inr ⟨rfl, rfl⟩
    · by_cases hp' : h.IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · exact False.elim (hp (Hole.isPrefixOf_refl _))
        · obtain ⟨v_a, hlook_a⟩ : ∃ v_a, Ω_a.lookup h = some v_a := by
            cases ha : Ω_a.lookup h with
            | none => rw [State.lookup_append_none ha] at hlook_b; cases hlook_b
            | some v_a => exact ⟨v_a, rfl⟩
          obtain ⟨v_b', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ₀ vh') hupd_b
          rw [State.lookup_of_update hΩ_upd] at hlook₂; injection hlook₂ with hEq; subst hEq
          have hva_sub : v_a.lookup (Hole.ValHole.prepend δ₀ vh') = some (.borrowShr ℓ₀ τ_b) := by
            rw [← State.lookup_append hlook_a, hlook_b]
          obtain ⟨v₁, hlook₁, hsz₁, himm₁, hout₁, hpr, hl, hr, hbm, hls, _⟩ := ih_look hlook_a
          have hsz_ab := Val.update_sizeof_eq hva_sub hv_upd rfl
          have himm_ab := Val.canTakeImmBor_of_update hva_sub hv_upd rfl
          have hout_ab := Val.outerLoanShr?_of_update_prepend hv_upd
          rw [Val.update_prepend] at hv_upd
          rw [Val.lookup_prepend] at hva_sub
          refine ⟨v₁, hlook₁, hsz₁.trans hsz_ab.symm, himm₁.trans himm_ab.symm, hout₁.trans hout_ab.symm,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro a b rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨u', hu'_upd, hEq'⟩ := hv_upd; try cases hEq'
            · simp only [Val.lookup, Option.bind_some] at hva_sub
              obtain ⟨a₁, b₁, rfl, hsz_a⟩ := hpr _ _ rfl
              exact ⟨a₁, b₁, rfl, hsz_a.trans (Val.update_sizeof_eq hva_sub hu'_upd rfl).symm⟩
            · exact hpr _ _ rfl
          · rintro a τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hl _ _ rfl
          · rintro b τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hr _ _ rfl
          · rintro ℓ a rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hbm _ _ rfl
          · rintro ℓ a rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hls _ _ rfl
          · rintro ℓ τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
      · rw [State.lookup_of_update_disjoint ⟨hp, hp'⟩ hupd_b] at hlook₂
        exact ih_look hlook₂
  | @stepRes Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_dom, ih_look⟩ := ih
    refine ⟨fun x hx => ih_dom x (by
      simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hx ⊢
      rwa [← State.update_eq_none_iff hlook_b hupd_b (.var x)]), ?_⟩
    intro h v₂ hlook₂
    have hlook_b' := State.lookup_of_update hupd_b
    by_cases hp : h_b.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hlook_b' vh] at hlook₂
      obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₁) hlook₂
      obtain ⟨v₁, hlook₁, hsz, himm, hout, _, _, _, _, _, _⟩ := ih_look (by simpa using hlook_b)
      refine ⟨v₁, by simpa using hlook₁, hsz, himm, hout, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
      · rintro _ _ ⟨⟩
    · by_cases hp' : h.IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · exact False.elim (hp (Hole.isPrefixOf_refl _))
        · obtain ⟨v_a, hlook_a⟩ : ∃ v_a, Ω_a.lookup h = some v_a := by
            cases ha : Ω_a.lookup h with
            | none => rw [State.lookup_append_none ha] at hlook_b; cases hlook_b
            | some v_a => exact ⟨v_a, rfl⟩
          obtain ⟨v_b', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ₀ vh') hupd_b
          rw [State.lookup_of_update hΩ_upd] at hlook₂; injection hlook₂ with hEq; subst hEq
          have hva_sub : v_a.lookup (Hole.ValHole.prepend δ₀ vh') = some (.borrowRes ℓ₀ τ_b) := by
            rw [← State.lookup_append hlook_a, hlook_b]
          obtain ⟨v₁, hlook₁, hsz₁, himm₁, hout₁, hpr, hl, hr, hbm, hls, _⟩ := ih_look hlook_a
          have hsz_ab := Val.update_sizeof_eq hva_sub hv_upd rfl
          have himm_ab := Val.canTakeImmBor_of_update hva_sub hv_upd rfl
          have hout_ab := Val.outerLoanShr?_of_update_prepend hv_upd
          rw [Val.update_prepend] at hv_upd
          rw [Val.lookup_prepend] at hva_sub
          refine ⟨v₁, hlook₁, hsz₁.trans hsz_ab.symm, himm₁.trans himm_ab.symm, hout₁.trans hout_ab.symm,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro a b rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨u', hu'_upd, hEq'⟩ := hv_upd; try cases hEq'
            · simp only [Val.lookup, Option.bind_some] at hva_sub
              obtain ⟨a₁, b₁, rfl, hsz_a⟩ := hpr _ _ rfl
              exact ⟨a₁, b₁, rfl, hsz_a.trans (Val.update_sizeof_eq hva_sub hu'_upd rfl).symm⟩
            · exact hpr _ _ rfl
          · rintro a τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hl _ _ rfl
          · rintro b τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hr _ _ rfl
          · rintro ℓ a rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hbm _ _ rfl
          · rintro ℓ a rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
            exact hls _ _ rfl
          · rintro ℓ τ rfl
            cases v_a <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hv_upd <;> try contradiction
            all_goals obtain ⟨_, _, hEq'⟩ := hv_upd; cases hEq'
      · rw [State.lookup_of_update_disjoint ⟨hp, hp'⟩ hupd_b] at hlook₂
        exact ih_look hlook₂

/-- Unconditional backward structural lookup and domain preservation across `RewriteBorrowShrList`. -/
theorem RewriteBorrowShrList.lookup_preserve
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) :
    (∀ x, Ω₂.inDom x → Ω₁.inDom x) ∧
    (∀ {h : Hole} {v₂ : Val}, Ω₂.lookup h = some v₂ →
      ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.sizeof = v₂.sizeof ∧ v₁.canTakeImmBor = v₂.canTakeImmBor ∧
        v₁.outerLoanShr? = v₂.outerLoanShr? ∧
        (∀ a b, v₂ = .pair a b → ∃ a' b', v₁ = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, v₂ = .left a τ → ∃ a', v₁ = .left a' τ) ∧
        (∀ b τ, v₂ = .right b τ → ∃ b', v₁ = .right b' τ) ∧
        (∀ ℓ a, v₂ = .borrowMut ℓ a → ∃ a', v₁ = .borrowMut ℓ a') ∧
        (∀ ℓ a, v₂ = .loanShr ℓ a → ∃ a', v₁ = .loanShr ℓ a') ∧
        (∀ ℓ τ, v₂ = .borrowShr ℓ τ → ∃ ℓ', v₁ = .borrowShr ℓ' τ)) := by
  induction hrew with
  | nil _ =>
    refine ⟨fun _ h => h, fun hlook => ⟨_, hlook, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro a b rfl; exact ⟨a, b, rfl, rfl⟩
    · rintro a τ rfl; exact ⟨a, rfl⟩
    · rintro b τ rfl; exact ⟨b, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ τ rfl; exact ⟨ℓ, rfl⟩
  | @cons ℓ_a ℓ_r splits' Ω_a Ω_b Ω_c hstep hrest ih =>
    obtain ⟨dom_ab, look_ab⟩ := hstep.lookup_preserve
    obtain ⟨dom_bc, look_bc⟩ := ih
    refine ⟨fun x hx => dom_ab x (dom_bc x hx), ?_⟩
    intro h v_c hlook_c
    obtain ⟨v_b, hlook_b, hsz_b, himm_b, hout_b, hpr_b, hl_b, hr_b, hbm_b, hls_b, hbs_b⟩ :=
      look_bc hlook_c
    obtain ⟨v_a, hlook_a, hsz_a, himm_a, hout_a, hpr_a, hl_a, hr_a, hbm_a, hls_a, hbs_a⟩ :=
      look_ab hlook_b
    refine ⟨v_a, hlook_a, hsz_a.trans hsz_b, himm_a.trans himm_b, hout_a.trans hout_b,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro a b rfl
      obtain ⟨a_b, b_b, rfl, hsz_ab⟩ := hpr_b a b rfl
      obtain ⟨a_a, b_a, rfl, hsz_aa⟩ := hpr_a a_b b_b rfl
      exact ⟨a_a, b_a, rfl, hsz_aa.trans hsz_ab⟩
    · rintro a τ rfl
      obtain ⟨a_b, rfl⟩ := hl_b a τ rfl
      exact hl_a a_b τ rfl
    · rintro b τ rfl
      obtain ⟨b_b, rfl⟩ := hr_b b τ rfl
      exact hr_a b_b τ rfl
    · rintro ℓ a rfl
      obtain ⟨a_b, rfl⟩ := hbm_b ℓ a rfl
      exact hbm_a ℓ a_b rfl
    · rintro ℓ a rfl
      obtain ⟨a_b, rfl⟩ := hls_b ℓ a rfl
      exact hls_a ℓ a_b rfl
    · rintro ℓ τ rfl
      obtain ⟨ℓ_b, rfl⟩ := hbs_b ℓ τ rfl
      rcases hbs_a ℓ_b τ rfl with rfl | ⟨_, rfl⟩
      · exact ⟨ℓ_b, rfl⟩
      · exact ⟨ℓ_a, rfl⟩

/-- Backward `.loanShr` lookup preservation across `RewriteBorrowShr`:
    if `Ω₂.lookup h = some (.loanShr ℓ_b w₂)`, then `Ω₁.lookup h = some (.loanShr ℓ_b w₁)`
    for some `w₁` with `w₁.sizeof = w₂.sizeof` and `w₁.canTakeImmBor = w₂.canTakeImmBor`. -/
theorem RewriteBorrowShr.lookup_loanShr_back
    {ℓ₀ ℓ₁ ℓ_b : Loan} {Ω₁ Ω₂ : State} {h : Hole} {w₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some (.loanShr ℓ_b w₂)) :
    ∃ w₁, Ω₁.lookup h = some (.loanShr ℓ_b w₁) ∧
      w₁.sizeof = w₂.sizeof ∧
      (∀ {vh : ValHole} {u₂ : Val}, w₂.lookup vh = some u₂ →
        ∃ u₁, w₁.lookup vh = some u₁ ∧ u₁.sizeof = u₂.sizeof ∧ u₁.canTakeImmBor = u₂.canTakeImmBor ∧
          u₁.outerLoanShr? = u₂.outerLoanShr?) := by
  obtain ⟨v₁, hlook₁, hsz, _, _, _, _, _, _, hls, _⟩ := hrew.lookup_preserve.2 hlook₂
  obtain ⟨w₁, rfl⟩ := hls ℓ_b w₂ rfl
  simp only [Val.sizeof] at hsz
  refine ⟨w₁, hlook₁, hsz, ?_⟩
  intro vh u₂ hlook_u₂
  have hstep₂ : Ω₂.lookup ((h.step .loanShr).append vh) = some u₂ := by
    rw [State.lookup_append (by simp [State.lookup, hlook₂] : Ω₂.lookup (h.step .loanShr) = some w₂) vh]
    exact hlook_u₂
  obtain ⟨u₁, hstep₁, hsz_u, himm_u, hout_u, _⟩ := hrew.lookup_preserve.2 hstep₂
  rw [State.lookup_append (by simp [State.lookup, hlook₁] : Ω₁.lookup (h.step .loanShr) = some w₁) vh] at hstep₁
  exact ⟨u₁, hstep₁, hsz_u, himm_u, hout_u⟩

/-- Backward `.loanShr` lookup preservation across `RewriteBorrowShrRes`. -/
theorem RewriteBorrowShrRes.lookup_loanShr_back
    {ℓ₀ ℓ₁ ℓ_b : Loan} {Ω₁ Ω₂ : State} {h : Hole} {w₂ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some (.loanShr ℓ_b w₂)) :
    ∃ w₁, Ω₁.lookup h = some (.loanShr ℓ_b w₁) ∧
      w₁.sizeof = w₂.sizeof ∧
      (∀ {vh : ValHole} {u₂ : Val}, w₂.lookup vh = some u₂ →
        ∃ u₁, w₁.lookup vh = some u₁ ∧ u₁.sizeof = u₂.sizeof ∧ u₁.canTakeImmBor = u₂.canTakeImmBor ∧
          u₁.outerLoanShr? = u₂.outerLoanShr?) := by
  obtain ⟨v₁, hlook₁, hsz, _, _, _, _, _, _, hls, _⟩ := hrew.lookup_preserve.2 hlook₂
  obtain ⟨w₁, rfl⟩ := hls ℓ_b w₂ rfl
  simp only [Val.sizeof] at hsz
  refine ⟨w₁, hlook₁, hsz, ?_⟩
  intro vh u₂ hlook_u₂
  have hstep₂ : Ω₂.lookup ((h.step .loanShr).append vh) = some u₂ := by
    rw [State.lookup_append (by simp [State.lookup, hlook₂] : Ω₂.lookup (h.step .loanShr) = some w₂) vh]
    exact hlook_u₂
  obtain ⟨u₁, hstep₁, hsz_u, himm_u, hout_u, _⟩ := hrew.lookup_preserve.2 hstep₂
  rw [State.lookup_append (by simp [State.lookup, hlook₁] : Ω₁.lookup (h.step .loanShr) = some w₁) vh] at hstep₁
  exact ⟨u₁, hstep₁, hsz_u, himm_u, hout_u⟩

/-- Backward `.loanShr` lookup preservation across `RewriteBorrowShrList`. -/
theorem RewriteBorrowShrList.lookup_loanShr_back
    {splits : List (Loan × Loan)} {ℓ_b : Loan} {Ω₁ Ω₂ : State} {h : Hole} {w₂ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some (.loanShr ℓ_b w₂)) :
    ∃ w₁, Ω₁.lookup h = some (.loanShr ℓ_b w₁) ∧
      w₁.sizeof = w₂.sizeof ∧
      (∀ {vh : ValHole} {u₂ : Val}, w₂.lookup vh = some u₂ →
        ∃ u₁, w₁.lookup vh = some u₁ ∧ u₁.sizeof = u₂.sizeof ∧ u₁.canTakeImmBor = u₂.canTakeImmBor ∧
          u₁.outerLoanShr? = u₂.outerLoanShr?) := by
  obtain ⟨v₁, hlook₁, hsz, _, _, _, _, _, _, hls, _⟩ := hrew.lookup_preserve.2 hlook₂
  obtain ⟨w₁, rfl⟩ := hls ℓ_b w₂ rfl
  simp only [Val.sizeof] at hsz
  refine ⟨w₁, hlook₁, hsz, ?_⟩
  intro vh u₂ hlook_u₂
  have hstep₂ : Ω₂.lookup ((h.step .loanShr).append vh) = some u₂ := by
    rw [State.lookup_append (by simp [State.lookup, hlook₂] : Ω₂.lookup (h.step .loanShr) = some w₂) vh]
    exact hlook_u₂
  obtain ⟨u₁, hstep₁, hsz_u, himm_u, hout_u, _⟩ := hrew.lookup_preserve.2 hstep₂
  rw [State.lookup_append (by simp [State.lookup, hlook₁] : Ω₁.lookup (h.step .loanShr) = some w₁) vh] at hstep₁
  exact ⟨u₁, hstep₁, hsz_u, himm_u, hout_u⟩

/-- Forward `.outerLoanShr?` lookup preservation across `RewriteBorrowShr`. -/
theorem RewriteBorrowShr.lookup_outerLoanShr?_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, rfl⟩
  | @step Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩

/-- Forward `.outerLoanShr?` lookup preservation across `RewriteBorrowShrRes`. -/
theorem RewriteBorrowShrRes.lookup_outerLoanShr?_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, rfl⟩
  | @stepShr Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩
  | @stepRes Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowRes ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowRes ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩

/-- Forward `.outerLoanShr?` lookup preservation across `RewriteBorrowShrList`. -/
theorem RewriteBorrowShrList.lookup_outerLoanShr?_forward
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew generalizing v₁ with
  | nil _ => exact ⟨v₁, hlook₁, rfl⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, heq_mid⟩ := hstep.lookup_outerLoanShr?_forward hlook₁
    obtain ⟨v₂, hlook₂, heq₂⟩ := ih hlook_mid
    exact ⟨v₂, hlook₂, heq₂.trans heq_mid⟩

/-! ## Section 6: `reborrowSharedBorrow` and `reborrowSharedLoan` Disjoint Lookup Lemmas -/

/-- Under `reborrowSharedBorrow` (`reborrowSB`), if `(Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)`
    where `h₀_r` is outside `A` (`h₀_r.absId? ≠ some A.absId`) and disjoint from `h_loan`
    (`h_loan.Disjoint h₀_r`), then `Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l)` for some `w_l`
    whose subvalues preserve `sizeof`, `canTakeImmBor`, and `outerLoanShr?`. -/
theorem reborrowSB_lookup_loanShr_disjoint
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v_keep w_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h₀_r.absId? ≠ some A.absId)
    (hdisj : h_loan.Disjoint h₀_r)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)) :
    ∃ w_l, Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) ∧
      w_l.sizeof = w_r.sizeof ∧
      (∀ {vh : ValHole} {u_r : Val}, w_r.lookup vh = some u_r →
        ∃ u_l, w_l.lookup vh = some u_l ∧ u_l.sizeof = u_r.sizeof ∧
          u_l.canTakeImmBor = u_r.canTakeImmBor ∧ u_l.outerLoanShr? = u_r.outerLoanShr?) := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook₀_r
  obtain ⟨w₂, hlook₂, hsz₂, hsub₂⟩ := hrewSplits.lookup_loanShr_back hlook₀_r
  obtain ⟨w₁, hlook₁, hsz₁, hsub₁⟩ := hrew.lookup_loanShr_back hlook₂
  rw [State.lookup_of_update_disjoint hdisj hupd] at hlook₁
  refine ⟨w₁, hlook₁, hsz₁.trans hsz₂, ?_⟩
  intro vh u_r hlook_ur
  obtain ⟨u₂, hlook_u₂, hsz_u₂, himm_u₂, hout_u₂⟩ := hsub₂ hlook_ur
  obtain ⟨u₁, hlook_u₁, hsz_u₁, himm_u₁, hout_u₁⟩ := hsub₁ hlook_u₂
  exact ⟨u₁, hlook_u₁, hsz_u₁.trans hsz_u₂, himm_u₁.trans himm_u₂, hout_u₁.trans hout_u₂⟩

/-- Under `reborrowSharedLoan` (`reborrowSL`), if `(Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)`
    where `h₀_r` is outside `A` (`h₀_r.absId? ≠ some A.absId`) and disjoint from `h_loan`
    (`h_loan.Disjoint h₀_r`), then `Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l)` for some `w_l`
    whose subvalues preserve `sizeof`, `canTakeImmBor`, and `outerLoanShr?`. -/
theorem reborrowSL_lookup_loanShr_disjoint
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v_fresh w_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h₀_r.absId? ≠ some A.absId)
    (hdisj : h_loan.Disjoint h₀_r)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)) :
    ∃ w_l, Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) ∧
      w_l.sizeof = w_r.sizeof ∧
      (∀ {vh : ValHole} {u_r : Val}, w_r.lookup vh = some u_r →
        ∃ u_l, w_l.lookup vh = some u_l ∧ u_l.sizeof = u_r.sizeof ∧
          u_l.canTakeImmBor = u_r.canTakeImmBor ∧ u_l.outerLoanShr? = u_r.outerLoanShr?) := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook₀_r
  obtain ⟨w₂, hlook₂, hsz₂, hsub₂⟩ := hrewSplits.lookup_loanShr_back hlook₀_r
  obtain ⟨w₁, hlook₁, hsz₁, hsub₁⟩ := hrew.lookup_loanShr_back hlook₂
  rw [State.lookup_of_update_disjoint hdisj hupd] at hlook₁
  refine ⟨w₁, hlook₁, hsz₁.trans hsz₂, ?_⟩
  intro vh u_r hlook_ur
  obtain ⟨u₂, hlook_u₂, hsz_u₂, himm_u₂, hout_u₂⟩ := hsub₂ hlook_ur
  obtain ⟨u₁, hlook_u₁, hsz_u₁, himm_u₁, hout_u₁⟩ := hsub₁ hlook_u₂
  exact ⟨u₁, hlook_u₁, hsz_u₁.trans hsz_u₂, himm_u₁.trans himm_u₂, hout_u₁.trans hout_u₂⟩

/-- Exact lookup preservation under `reborrowSharedBorrow` when `h` is outside `A`, disjoint from `h_loan`,
    and `v_r` contains none of the rewritten target borrows (`ℓ₁` or `p.2` for `p ∈ splits`). -/
theorem reborrowSB_lookup_disjoint_eq
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v_keep v_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h.absId? ≠ some A.absId)
    (hdisj : h_loan.Disjoint h)
    (hlook_r : (Ω_r.pushAbs A).lookup h = some v_r)
    (hno₁ : v_r.containsBorrowShrRes ℓ₁ = Bool.false)
    (hnoSplits : ∀ p ∈ splits, v_r.containsBorrowShrRes p.2 = Bool.false) :
    Ω_l.lookup h = some v_r := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook_r
  have hlook₂ := hrewSplits.lookup_eq_of_not_containsBorrowShr hlook_r hnoSplits
  have hlook₁ := hrew.lookup_eq_of_not_containsBorrowShr hlook₂ hno₁
  rwa [State.lookup_of_update_disjoint hdisj hupd] at hlook₁

/-- Exact `.loanShr` lookup preservation under `reborrowSharedBorrow` when `h₀_r` is outside `A`,
    disjoint from `h_loan`, and `w_r` contains none of the rewritten target borrows. -/
theorem reborrowSB_lookup_loanShr_disjoint_eq
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v_keep w_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h₀_r.absId? ≠ some A.absId)
    (hdisj : h_loan.Disjoint h₀_r)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r))
    (hno₁ : w_r.containsBorrowShrRes ℓ₁ = Bool.false)
    (hnoSplits : ∀ p ∈ splits, w_r.containsBorrowShrRes p.2 = Bool.false) :
    Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_r) :=
  reborrowSB_lookup_disjoint_eq hupd hrew hrewSplits hnotNew hdisj hlook₀_r hno₁ hnoSplits

/-- Exact lookup preservation under `reborrowSharedLoan` when `h` is outside `A`, disjoint from `h_loan`,
    and `v_r` contains none of the rewritten target borrows (`ℓ₁` or `p.2` for `p ∈ splits`). -/
theorem reborrowSL_lookup_disjoint_eq
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v_fresh v_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h.absId? ≠ some A.absId)
    (hdisj : h_loan.Disjoint h)
    (hlook_r : (Ω_r.pushAbs A).lookup h = some v_r)
    (hno₁ : v_r.containsBorrowShrRes ℓ₁ = Bool.false)
    (hnoSplits : ∀ p ∈ splits, v_r.containsBorrowShrRes p.2 = Bool.false) :
    Ω_l.lookup h = some v_r := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook_r
  have hlook₂ := hrewSplits.lookup_eq_of_not_containsBorrowShr hlook_r hnoSplits
  have hlook₁ := hrew.lookup_eq_of_not_containsBorrowShrRes hlook₂ hno₁
  rwa [State.lookup_of_update_disjoint hdisj hupd] at hlook₁

/-- Exact `.loanShr` lookup preservation under `reborrowSharedLoan` when `h₀_r` is outside `A`,
    disjoint from `h_loan`, and `w_r` contains none of the rewritten target borrows. -/
theorem reborrowSL_lookup_loanShr_disjoint_eq
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v_fresh w_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h₀_r.absId? ≠ some A.absId)
    (hdisj : h_loan.Disjoint h₀_r)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r))
    (hno₁ : w_r.containsBorrowShrRes ℓ₁ = Bool.false)
    (hnoSplits : ∀ p ∈ splits, w_r.containsBorrowShrRes p.2 = Bool.false) :
    Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_r) :=
  reborrowSL_lookup_disjoint_eq hupd hrew hrewSplits hnotNew hdisj hlook₀_r hno₁ hnoSplits

/-- Under `reborrowSharedBorrow` (`reborrowSB`), if `(Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)`
    where `h₀_r` is outside `A` (`h₀_r.absId? ≠ some A.absId`) and `h_loan` is not a prefix of `h₀_r`
    (`¬ h_loan.IsPrefixOf h₀_r`, covering both `h_loan.Disjoint h₀_r` and `h₀_r` strictly above `h_loan`),
    then `∃ w_l, Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l)`. -/
theorem reborrowSB_lookup_loanShr_not_isPrefixOf
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v v_keep w_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h₀_r.absId? ≠ some A.absId)
    (hnp : ¬ h_loan.IsPrefixOf h₀_r)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)) :
    ∃ w_l, Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook₀_r
  obtain ⟨w₂, hlook₂, _⟩ := hrewSplits.lookup_loanShr_back hlook₀_r
  obtain ⟨w₁, hlook₁, _⟩ := hrew.lookup_loanShr_back hlook₂
  by_cases hp' : h₀_r.IsPrefixOf h_loan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact False.elim (hnp (Hole.isPrefixOf_refl _))
    · obtain ⟨u_l, hlook_ul⟩ : ∃ u_l, Ω_l.lookup h₀_r = some u_l := by
        cases ha : Ω_l.lookup h₀_r with
        | none => rw [State.lookup_append_none ha] at hlook_loan; cases hlook_loan
        | some u_l => exact ⟨u_l, rfl⟩
      obtain ⟨u₁, hu_upd, hΩ_upd⟩ := State.update_append_inv hlook_ul (Hole.ValHole.prepend δ₀ vh') hupd
      rw [State.lookup_of_update hΩ_upd] at hlook₁
      injection hlook₁ with hEq; subst hEq
      have hout := Val.outerLoanShr?_of_update_prepend hu_upd
      cases u_l <;> simp [Val.outerLoanShr?] at hout
      subst hout
      exact ⟨_, hlook_ul⟩
  · rw [State.lookup_of_update_disjoint ⟨hnp, hp'⟩ hupd] at hlook₁
    exact ⟨w₁, hlook₁⟩

/-- Under `reborrowSharedLoan` (`reborrowSL`), if `(Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)`
    where `h₀_r` is outside `A` (`h₀_r.absId? ≠ some A.absId`) and `h_loan` is not a prefix of `h₀_r`
    (`¬ h_loan.IsPrefixOf h₀_r`, covering both `h_loan.Disjoint h₀_r` and `h₀_r` strictly above `h_loan`),
    then `∃ w_l, Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l)`. -/
theorem reborrowSL_lookup_loanShr_not_isPrefixOf
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v v_fresh w_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h₀_r.absId? ≠ some A.absId)
    (hnp : ¬ h_loan.IsPrefixOf h₀_r)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r)) :
    ∃ w_l, Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook₀_r
  obtain ⟨w₂, hlook₂, _⟩ := hrewSplits.lookup_loanShr_back hlook₀_r
  obtain ⟨w₁, hlook₁, _⟩ := hrew.lookup_loanShr_back hlook₂
  by_cases hp' : h₀_r.IsPrefixOf h_loan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact False.elim (hnp (Hole.isPrefixOf_refl _))
    · obtain ⟨u_l, hlook_ul⟩ : ∃ u_l, Ω_l.lookup h₀_r = some u_l := by
        cases ha : Ω_l.lookup h₀_r with
        | none => rw [State.lookup_append_none ha] at hlook_loan; cases hlook_loan
        | some u_l => exact ⟨u_l, rfl⟩
      obtain ⟨u₁, hu_upd, hΩ_upd⟩ := State.update_append_inv hlook_ul (Hole.ValHole.prepend δ₀ vh') hupd
      rw [State.lookup_of_update hΩ_upd] at hlook₁
      injection hlook₁ with hEq; subst hEq
      have hout := Val.outerLoanShr?_of_update_prepend hu_upd
      cases u_l <;> simp [Val.outerLoanShr?] at hout
      subst hout
      exact ⟨_, hlook_ul⟩
  · rw [State.lookup_of_update_disjoint ⟨hnp, hp'⟩ hupd] at hlook₁
    exact ⟨w₁, hlook₁⟩

private theorem Hole.isPrefixOf_step_aux (h : Hole) (δ : ValStep) : h.IsPrefixOf (h.step δ) :=
  Hole.isPrefixOf_iff_append.mpr ⟨.step .here δ, rfl⟩

private theorem Hole.isPrefixOf_trans_aux {h₁ h₂ h₃ : Hole}
    (hp₁₂ : h₁.IsPrefixOf h₂) (hp₂₃ : h₂.IsPrefixOf h₃) : h₁.IsPrefixOf h₃ := by
  obtain ⟨vh₁, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁₂
  obtain ⟨vh₂, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂₃
  rw [Hole.append_assoc]
  exact Hole.isPrefixOf_append h₁ (vh₁.append vh₂)

private theorem Hole.absId?_step_aux (h : Hole) (δ : ValStep) :
    (h.step δ).absId? = h.absId? := rfl

private theorem Hole.absId?_append_aux (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

private theorem SharedReborrowVal.sizeof_and_canTakeImmBor_eq
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    (v_k.sizeof = v.sizeof ∧ v_k.canTakeImmBor = v.canTakeImmBor) ∧
    (v_f.sizeof = v.sizeof ∧ v_f.canTakeImmBor = v.canTakeImmBor) := by
  have hplain_imm : ∀ {w : Val}, w.isPlainVal = Bool.true → w.canTakeImmBor = Bool.true := by
    intro w hw; induction w <;> simp_all [Val.isPlainVal, Val.canTakeImmBor]
  induction h with
  | lit _ | borrowShr _ => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | sym hplain _ hsize _ =>
    exact ⟨⟨rfl, rfl⟩, ⟨hsize.symm, (hplain_imm hplain).symm⟩⟩
  | left _ _ ih | right _ _ ih =>
    rcases ih with ⟨⟨hsk, hik⟩, ⟨hsf, hif⟩⟩
    exact ⟨⟨by simp [Val.sizeof, hsk], by simpa [Val.canTakeImmBor] using hik⟩,
      ⟨by simp [Val.sizeof, hsf], by simpa [Val.canTakeImmBor] using hif⟩⟩
  | pair _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨⟨hsk1, hik1⟩, ⟨hsf1, hif1⟩⟩
    rcases ih2 with ⟨⟨hsk2, hik2⟩, ⟨hsf2, hif2⟩⟩
    exact ⟨⟨by simp [Val.sizeof, hsk1, hsk2], by simp [Val.canTakeImmBor, hik1, hik2]⟩,
      ⟨by simp [Val.sizeof, hsf1, hsf2], by simp [Val.canTakeImmBor, hif1, hif2]⟩⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    rcases ih with ⟨⟨hsk, hik⟩, ⟨hsf, hif⟩⟩
    exact ⟨⟨by simpa [Val.sizeof] using hsk, by simpa [Val.canTakeImmBor] using hik⟩,
      ⟨by simpa [Val.sizeof] using hsf, by simpa [Val.canTakeImmBor] using hif⟩⟩

theorem Hole.not_isPrefixOf_of_pos
    {h_loan h_r h' : Hole}
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hpref : h'.IsPrefixOf h_r) :
    ¬ h_loan.IsPrefixOf h' := by
  intro hp
  have hp_hr : h_loan.IsPrefixOf h_r := Hole.isPrefixOf_trans_aux hp hpref
  rcases hpos with hdisj | ⟨hpref_loan, hne⟩
  · exact hdisj.1 hp_hr
  · exact hne (Hole.isPrefixOf_antisymm hpref_loan hp_hr)

theorem Hole.not_isPrefixOf_root_of_pos
    {h_loan h_r h₀_r : Hole} {vh : ValHole}
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) :
    ¬ h_loan.IsPrefixOf h₀_r := by
  refine Hole.not_isPrefixOf_of_pos hpos ?_
  rw [heq_hr]
  exact Hole.isPrefixOf_trans_aux (Hole.isPrefixOf_step_aux h₀_r .loanShr)
    (Hole.isPrefixOf_append (h₀_r.step .loanShr) vh)

theorem Hole.not_isPrefixOf_prefix_of_pos
    {h_loan h_r h₀_r : Hole} {vh vh' : ValHole}
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hpref : ∃ vh_suf, vh = vh'.append vh_suf) :
    ¬ h_loan.IsPrefixOf ((h₀_r.step .loanShr).append vh') := by
  obtain ⟨vh_suf, rfl⟩ := hpref
  refine Hole.not_isPrefixOf_of_pos hpos ?_
  rw [heq_hr, ← Hole.append_assoc]
  exact Hole.isPrefixOf_append ((h₀_r.step .loanShr).append vh') vh_suf

/-- Structural lookup preservation across `Ω_l.update h_loan (.loanShr ℓ' v') = some Ω₁`
    at any hole `h'` where `¬ h_loan.IsPrefixOf h'`, `v'.sizeof = v.sizeof`, and
    `v'.canTakeImmBor = v.canTakeImmBor`. -/
theorem State.lookup_preserve_of_update_loanShr_not_isPrefixOf
    {Ω_l Ω₁ : State} {h_loan h' : Hole} {ℓ₀ ℓ' : Loan} {v v' u₁ : Val}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_l.update h_loan (.loanShr ℓ' v') = some Ω₁)
    (hsz_v : v'.sizeof = v.sizeof)
    (himm_v : v'.canTakeImmBor = v.canTakeImmBor)
    (hnp : ¬ h_loan.IsPrefixOf h')
    (hlook₁ : Ω₁.lookup h' = some u₁) :
    ∃ u_l, Ω_l.lookup h' = some u_l ∧ u_l.sizeof = u₁.sizeof ∧ u_l.canTakeImmBor = u₁.canTakeImmBor ∧
      u_l.outerLoanShr? = u₁.outerLoanShr? ∧
      (∀ a b, u₁ = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
      (∀ a τ, u₁ = .left a τ → ∃ a', u_l = .left a' τ) ∧
      (∀ b τ, u₁ = .right b τ → ∃ b', u_l = .right b' τ) ∧
      (∀ ℓ a, u₁ = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
      (∀ ℓ a, u₁ = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
  by_cases hp' : h'.IsPrefixOf h_loan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact False.elim (hnp (Hole.isPrefixOf_refl _))
    · obtain ⟨u_l, hlook_ul⟩ : ∃ u_l, Ω_l.lookup h' = some u_l := by
        cases ha : Ω_l.lookup h' with
        | none => rw [State.lookup_append_none ha] at hlook_loan; cases hlook_loan
        | some u_l => exact ⟨u_l, rfl⟩
      obtain ⟨u₁', hu_upd, hΩ_upd⟩ := State.update_append_inv hlook_ul (Hole.ValHole.prepend δ₀ vh') hupd
      rw [State.lookup_of_update hΩ_upd] at hlook₁; injection hlook₁ with hEq; subst hEq
      have hul_sub : u_l.lookup (Hole.ValHole.prepend δ₀ vh') = some (.loanShr ℓ₀ v) := by
        rw [← State.lookup_append hlook_ul, hlook_loan]
      have hsz_loan : (Val.loanShr ℓ' v').sizeof = (Val.loanShr ℓ₀ v).sizeof := by
        simp [Val.sizeof, hsz_v]
      have himm_loan : (Val.loanShr ℓ' v').canTakeImmBor = (Val.loanShr ℓ₀ v).canTakeImmBor := by
        simp [Val.canTakeImmBor, himm_v]
      have hsz_u := Val.update_sizeof_eq hul_sub hu_upd hsz_loan
      have himm_u := Val.canTakeImmBor_of_update hul_sub hu_upd himm_loan
      have hout_u := Val.outerLoanShr?_of_update_prepend hu_upd
      rw [Val.update_prepend] at hu_upd
      rw [Val.lookup_prepend] at hul_sub
      refine ⟨u_l, hlook_ul, hsz_u.symm, himm_u.symm, hout_u.symm, ?_, ?_, ?_, ?_, ?_⟩
      · rintro a b rfl
        cases u_l <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu_upd <;> try contradiction
        all_goals obtain ⟨w', hw'_upd, hEq'⟩ := hu_upd; try cases hEq'
        · simp only [Val.lookup, Option.bind_some] at hul_sub
          exact ⟨_, _, rfl, (Val.update_sizeof_eq hul_sub hw'_upd hsz_loan).symm⟩
        · exact ⟨_, _, rfl, rfl⟩
      · rintro a τ rfl
        cases u_l <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu_upd <;> try contradiction
        all_goals obtain ⟨_, _, hEq'⟩ := hu_upd; cases hEq'
        exact ⟨_, rfl⟩
      · rintro b τ rfl
        cases u_l <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu_upd <;> try contradiction
        all_goals obtain ⟨_, _, hEq'⟩ := hu_upd; cases hEq'
        exact ⟨_, rfl⟩
      · rintro ℓ a rfl
        cases u_l <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu_upd <;> try contradiction
        all_goals obtain ⟨_, _, hEq'⟩ := hu_upd; cases hEq'
        exact ⟨_, rfl⟩
      · rintro ℓ a rfl
        cases u_l <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu_upd <;> try contradiction
        all_goals obtain ⟨_, _, hEq'⟩ := hu_upd; cases hEq'
        exact ⟨_, rfl⟩
  · rw [State.lookup_of_update_disjoint ⟨hnp, hp'⟩ hupd] at hlook₁
    refine ⟨u₁, hlook₁, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro a b rfl; exact ⟨a, b, rfl, rfl⟩
    · rintro a τ rfl; exact ⟨a, rfl⟩
    · rintro b τ rfl; exact ⟨b, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩
    · rintro ℓ a rfl; exact ⟨a, rfl⟩

/-- Full structural lookup preservation under `reborrowSharedBorrow` (`reborrowSB`) at any hole `h'`
    outside `A` (`h'.absId? ≠ some A.absId`) with `¬ h_loan.IsPrefixOf h'`. -/
theorem reborrowSB_lookup_preserve_of_not_isPrefixOf
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h' : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh u_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h'.absId? ≠ some A.absId)
    (hnp : ¬ h_loan.IsPrefixOf h')
    (hlook_r : (Ω_r.pushAbs A).lookup h' = some u_r) :
    ∃ u_l, Ω_l.lookup h' = some u_l ∧ u_l.sizeof = u_r.sizeof ∧ u_l.canTakeImmBor = u_r.canTakeImmBor ∧
      u_l.outerLoanShr? = u_r.outerLoanShr? ∧
      (∀ a b, u_r = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
      (∀ a τ, u_r = .left a τ → ∃ a', u_l = .left a' τ) ∧
      (∀ b τ, u_r = .right b τ → ∃ b', u_l = .right b' τ) ∧
      (∀ ℓ a, u_r = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
      (∀ ℓ a, u_r = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook_r
  obtain ⟨u₂, hlook₂, hsz₂, himm₂, hout₂, hpr₂, hl₂, hr₂, hbm₂, hls₂, _⟩ :=
    hrewSplits.lookup_preserve.2 hlook_r
  obtain ⟨u₁, hlook₁, hsz₁, himm₁, hout₁, hpr₁, hl₁, hr₁, hbm₁, hls₁, _⟩ :=
    hrew.lookup_preserve.2 hlook₂
  have hpart_eq := hpart.sizeof_and_canTakeImmBor_eq.1
  obtain ⟨u_l, hlook_l, hsz_l, himm_l, hout_l, hpr_l, hl_l, hr_l, hbm_l, hls_l⟩ :=
    State.lookup_preserve_of_update_loanShr_not_isPrefixOf hlook_loan hupd hpart_eq.1 hpart_eq.2 hnp hlook₁
  refine ⟨u_l, hlook_l, (hsz_l.trans hsz₁).trans hsz₂, (himm_l.trans himm₁).trans himm₂,
    (hout_l.trans hout₁).trans hout₂, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b rfl
    obtain ⟨a₂, b₂, rfl, hsz_a₂⟩ := hpr₂ a b rfl
    obtain ⟨a₁, b₁, rfl, hsz_a₁⟩ := hpr₁ a₂ b₂ rfl
    obtain ⟨a_l, b_l, rfl, hsz_al⟩ := hpr_l a₁ b₁ rfl
    exact ⟨a_l, b_l, rfl, (hsz_al.trans hsz_a₁).trans hsz_a₂⟩
  · rintro a τ rfl
    obtain ⟨a₂, rfl⟩ := hl₂ a τ rfl
    obtain ⟨a₁, rfl⟩ := hl₁ a₂ τ rfl
    exact hl_l a₁ τ rfl
  · rintro b τ rfl
    obtain ⟨b₂, rfl⟩ := hr₂ b τ rfl
    obtain ⟨b₁, rfl⟩ := hr₁ b₂ τ rfl
    exact hr_l b₁ τ rfl
  · rintro ℓ a rfl
    obtain ⟨a₂, rfl⟩ := hbm₂ ℓ a rfl
    obtain ⟨a₁, rfl⟩ := hbm₁ ℓ a₂ rfl
    exact hbm_l ℓ a₁ rfl
  · rintro ℓ a rfl
    obtain ⟨a₂, rfl⟩ := hls₂ ℓ a rfl
    obtain ⟨a₁, rfl⟩ := hls₁ ℓ a₂ rfl
    exact hls_l ℓ a₁ rfl

/-- Full structural lookup preservation under `reborrowSharedLoan` (`reborrowSL`) at any hole `h'`
    outside `A` (`h'.absId? ≠ some A.absId`) with `¬ h_loan.IsPrefixOf h'`. -/
theorem reborrowSL_lookup_preserve_of_not_isPrefixOf
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h' : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh u_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hnotNew : h'.absId? ≠ some A.absId)
    (hnp : ¬ h_loan.IsPrefixOf h')
    (hlook_r : (Ω_r.pushAbs A).lookup h' = some u_r) :
    ∃ u_l, Ω_l.lookup h' = some u_l ∧ u_l.sizeof = u_r.sizeof ∧ u_l.canTakeImmBor = u_r.canTakeImmBor ∧
      u_l.outerLoanShr? = u_r.outerLoanShr? ∧
      (∀ a b, u_r = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
      (∀ a τ, u_r = .left a τ → ∃ a', u_l = .left a' τ) ∧
      (∀ b τ, u_r = .right b τ → ∃ b', u_l = .right b' τ) ∧
      (∀ ℓ a, u_r = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
      (∀ ℓ a, u_r = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
  rw [State.lookup_pushAbs_of_absId?_ne hnotNew] at hlook_r
  obtain ⟨u₂, hlook₂, hsz₂, himm₂, hout₂, hpr₂, hl₂, hr₂, hbm₂, hls₂, _⟩ :=
    hrewSplits.lookup_preserve.2 hlook_r
  obtain ⟨u₁, hlook₁, hsz₁, himm₁, hout₁, hpr₁, hl₁, hr₁, hbm₁, hls₁, _⟩ :=
    hrew.lookup_preserve.2 hlook₂
  have hpart_eq := hpart.sizeof_and_canTakeImmBor_eq.2
  obtain ⟨u_l, hlook_l, hsz_l, himm_l, hout_l, hpr_l, hl_l, hr_l, hbm_l, hls_l⟩ :=
    State.lookup_preserve_of_update_loanShr_not_isPrefixOf hlook_loan hupd hpart_eq.1 hpart_eq.2 hnp hlook₁
  refine ⟨u_l, hlook_l, (hsz_l.trans hsz₁).trans hsz₂, (himm_l.trans himm₁).trans himm₂,
    (hout_l.trans hout₁).trans hout₂, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b rfl
    obtain ⟨a₂, b₂, rfl, hsz_a₂⟩ := hpr₂ a b rfl
    obtain ⟨a₁, b₁, rfl, hsz_a₁⟩ := hpr₁ a₂ b₂ rfl
    obtain ⟨a_l, b_l, rfl, hsz_al⟩ := hpr_l a₁ b₁ rfl
    exact ⟨a_l, b_l, rfl, (hsz_al.trans hsz_a₁).trans hsz_a₂⟩
  · rintro a τ rfl
    obtain ⟨a₂, rfl⟩ := hl₂ a τ rfl
    obtain ⟨a₁, rfl⟩ := hl₁ a₂ τ rfl
    exact hl_l a₁ τ rfl
  · rintro b τ rfl
    obtain ⟨b₂, rfl⟩ := hr₂ b τ rfl
    obtain ⟨b₁, rfl⟩ := hr₁ b₂ τ rfl
    exact hr_l b₁ τ rfl
  · rintro ℓ a rfl
    obtain ⟨a₂, rfl⟩ := hbm₂ ℓ a rfl
    obtain ⟨a₁, rfl⟩ := hbm₁ ℓ a₂ rfl
    exact hbm_l ℓ a₁ rfl
  · rintro ℓ a rfl
    obtain ⟨a₂, rfl⟩ := hls₂ ℓ a rfl
    obtain ⟨a₁, rfl⟩ := hls₁ ℓ a₂ rfl
    exact hls_l ℓ a₁ rfl

/-- Outside-loan (`hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)`)
    path-lifting helper for `sharedBorrow_reborrowSharedBorrow`:
    recovers `w_l` at `h₀_r`, `v_l` at `h_r = (h₀_r.step .loanShr).append vh`, and structural
    constructor preservation at every prefix `vh'` of `vh` (to build `Val.PathLift w_l w_r vh vh`). -/
theorem reborrowSB_pos_pathLift
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h_r h₀_r : Hole} {vh : ValHole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v v_keep v_fresh w_r v_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hnotNew : h_r.absId? ≠ some A.absId)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r) :
    ∃ w_l v_l,
      Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) ∧
      Ω_l.lookup h_r = some v_l ∧
      w_l.lookup vh = some v_l ∧
      w_l.sizeof = w_r.sizeof ∧
      v_l.sizeof = v_r.sizeof ∧
      v_l.canTakeImmBor = v_r.canTakeImmBor ∧
      v_l.outerLoanShr? = v_r.outerLoanShr? ∧
      (∀ {vh' : ValHole} {u_r : Val}, (∃ vh_suf, vh = vh'.append vh_suf) →
        w_r.lookup vh' = some u_r →
        ∃ u_l, w_l.lookup vh' = some u_l ∧ u_l.sizeof = u_r.sizeof ∧
          u_l.canTakeImmBor = u_r.canTakeImmBor ∧ u_l.outerLoanShr? = u_r.outerLoanShr? ∧
          (∀ a b, u_r = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
          (∀ a τ, u_r = .left a τ → ∃ a', u_l = .left a' τ) ∧
          (∀ b τ, u_r = .right b τ → ∃ b', u_l = .right b' τ) ∧
          (∀ ℓ a, u_r = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
          (∀ ℓ a, u_r = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a')) := by
  have hnotNew₀ : h₀_r.absId? ≠ some A.absId := by
    rwa [heq_hr, Hole.absId?_append_aux, Hole.absId?_step_aux] at hnotNew
  have hnp₀ : ¬ h_loan.IsPrefixOf h₀_r := Hole.not_isPrefixOf_root_of_pos heq_hr hpos
  obtain ⟨u₀_l, hlook₀_l, hsz₀, _, _, _, _, _, _, hls₀⟩ :=
    reborrowSB_lookup_preserve_of_not_isPrefixOf hlook_loan hpart hupd hrew hrewSplits hnotNew₀ hnp₀ hlook₀_r
  obtain ⟨w_l, rfl⟩ := hls₀ ℓ_b w_r rfl
  simp only [Val.sizeof] at hsz₀
  have hstep_l : Ω_l.lookup (h₀_r.step .loanShr) = some w_l := by
    simp [State.lookup, hlook₀_l]
  have hstep_r : (Ω_r.pushAbs A).lookup (h₀_r.step .loanShr) = some w_r := by
    simp [State.lookup, hlook₀_r]
  have hsub : ∀ {vh' : ValHole} {u_r : Val}, (∃ vh_suf, vh = vh'.append vh_suf) →
      w_r.lookup vh' = some u_r →
      ∃ u_l, w_l.lookup vh' = some u_l ∧ u_l.sizeof = u_r.sizeof ∧
        u_l.canTakeImmBor = u_r.canTakeImmBor ∧ u_l.outerLoanShr? = u_r.outerLoanShr? ∧
        (∀ a b, u_r = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, u_r = .left a τ → ∃ a', u_l = .left a' τ) ∧
        (∀ b τ, u_r = .right b τ → ∃ b', u_l = .right b' τ) ∧
        (∀ ℓ a, u_r = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
        (∀ ℓ a, u_r = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
    intro vh' u_r hpref hlook_ur
    have hnotNew' : ((h₀_r.step .loanShr).append vh').absId? ≠ some A.absId := by
      rwa [Hole.absId?_append_aux, Hole.absId?_step_aux]
    have hnp' : ¬ h_loan.IsPrefixOf ((h₀_r.step .loanShr).append vh') :=
      Hole.not_isPrefixOf_prefix_of_pos heq_hr hpos hpref
    have hlook_r' : (Ω_r.pushAbs A).lookup ((h₀_r.step .loanShr).append vh') = some u_r := by
      rw [State.lookup_append hstep_r vh', hlook_ur]
    obtain ⟨u_l, hlook_l', hrest⟩ :=
      reborrowSB_lookup_preserve_of_not_isPrefixOf hlook_loan hpart hupd hrew hrewSplits hnotNew' hnp' hlook_r'
    rw [State.lookup_append hstep_l vh'] at hlook_l'
    exact ⟨u_l, hlook_l', hrest⟩
  obtain ⟨v_l, hlook_vl, hsz_v, himm_v, hout_v, _⟩ := hsub ⟨.here, rfl⟩ hlook_vh
  have hlook_hr_l : Ω_l.lookup h_r = some v_l := by
    rw [heq_hr, State.lookup_append hstep_l vh, hlook_vl]
  exact ⟨w_l, v_l, hlook₀_l, hlook_hr_l, hlook_vl, hsz₀, hsz_v, himm_v, hout_v, hsub⟩

/-- Outside-loan (`hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)`)
    path-lifting helper for `sharedBorrow_reborrowSharedLoan`:
    recovers `w_l` at `h₀_r`, `v_l` at `h_r = (h₀_r.step .loanShr).append vh`, and structural
    constructor preservation at every prefix `vh'` of `vh` (to build `Val.PathLift w_l w_r vh vh`). -/
theorem reborrowSL_pos_pathLift
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan h_r h₀_r : Hole} {vh : ValHole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {v v_keep v_fresh w_r v_r : Val} {splits : List (Loan × Loan)} {A : RegionAbs}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hnotNew : h_r.absId? ≠ some A.absId)
    (hlook₀_r : (Ω_r.pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r) :
    ∃ w_l v_l,
      Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) ∧
      Ω_l.lookup h_r = some v_l ∧
      w_l.lookup vh = some v_l ∧
      w_l.sizeof = w_r.sizeof ∧
      v_l.sizeof = v_r.sizeof ∧
      v_l.canTakeImmBor = v_r.canTakeImmBor ∧
      v_l.outerLoanShr? = v_r.outerLoanShr? ∧
      (∀ {vh' : ValHole} {u_r : Val}, (∃ vh_suf, vh = vh'.append vh_suf) →
        w_r.lookup vh' = some u_r →
        ∃ u_l, w_l.lookup vh' = some u_l ∧ u_l.sizeof = u_r.sizeof ∧
          u_l.canTakeImmBor = u_r.canTakeImmBor ∧ u_l.outerLoanShr? = u_r.outerLoanShr? ∧
          (∀ a b, u_r = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
          (∀ a τ, u_r = .left a τ → ∃ a', u_l = .left a' τ) ∧
          (∀ b τ, u_r = .right b τ → ∃ b', u_l = .right b' τ) ∧
          (∀ ℓ a, u_r = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
          (∀ ℓ a, u_r = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a')) := by
  have hnotNew₀ : h₀_r.absId? ≠ some A.absId := by
    rwa [heq_hr, Hole.absId?_append_aux, Hole.absId?_step_aux] at hnotNew
  have hnp₀ : ¬ h_loan.IsPrefixOf h₀_r := Hole.not_isPrefixOf_root_of_pos heq_hr hpos
  obtain ⟨u₀_l, hlook₀_l, hsz₀, _, _, _, _, _, _, hls₀⟩ :=
    reborrowSL_lookup_preserve_of_not_isPrefixOf hlook_loan hpart hupd hrew hrewSplits hnotNew₀ hnp₀ hlook₀_r
  obtain ⟨w_l, rfl⟩ := hls₀ ℓ_b w_r rfl
  simp only [Val.sizeof] at hsz₀
  have hstep_l : Ω_l.lookup (h₀_r.step .loanShr) = some w_l := by
    simp [State.lookup, hlook₀_l]
  have hstep_r : (Ω_r.pushAbs A).lookup (h₀_r.step .loanShr) = some w_r := by
    simp [State.lookup, hlook₀_r]
  have hsub : ∀ {vh' : ValHole} {u_r : Val}, (∃ vh_suf, vh = vh'.append vh_suf) →
      w_r.lookup vh' = some u_r →
      ∃ u_l, w_l.lookup vh' = some u_l ∧ u_l.sizeof = u_r.sizeof ∧
        u_l.canTakeImmBor = u_r.canTakeImmBor ∧ u_l.outerLoanShr? = u_r.outerLoanShr? ∧
        (∀ a b, u_r = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, u_r = .left a τ → ∃ a', u_l = .left a' τ) ∧
        (∀ b τ, u_r = .right b τ → ∃ b', u_l = .right b' τ) ∧
        (∀ ℓ a, u_r = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
        (∀ ℓ a, u_r = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
    intro vh' u_r hpref hlook_ur
    have hnotNew' : ((h₀_r.step .loanShr).append vh').absId? ≠ some A.absId := by
      rwa [Hole.absId?_append_aux, Hole.absId?_step_aux]
    have hnp' : ¬ h_loan.IsPrefixOf ((h₀_r.step .loanShr).append vh') :=
      Hole.not_isPrefixOf_prefix_of_pos heq_hr hpos hpref
    have hlook_r' : (Ω_r.pushAbs A).lookup ((h₀_r.step .loanShr).append vh') = some u_r := by
      rw [State.lookup_append hstep_r vh', hlook_ur]
    obtain ⟨u_l, hlook_l', hrest⟩ :=
      reborrowSL_lookup_preserve_of_not_isPrefixOf hlook_loan hpart hupd hrew hrewSplits hnotNew' hnp' hlook_r'
    rw [State.lookup_append hstep_l vh'] at hlook_l'
    exact ⟨u_l, hlook_l', hrest⟩
  obtain ⟨v_l, hlook_vl, hsz_v, himm_v, hout_v, _⟩ := hsub ⟨.here, rfl⟩ hlook_vh
  have hlook_hr_l : Ω_l.lookup h_r = some v_l := by
    rw [heq_hr, State.lookup_append hstep_l vh, hlook_vl]
  exact ⟨w_l, v_l, hlook₀_l, hlook_hr_l, hlook_vl, hsz₀, hsz_v, himm_v, hout_v, hsub⟩

end LeanDev.LLBCSharp
