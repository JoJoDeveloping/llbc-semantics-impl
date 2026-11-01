/-
  General Utility Lemmas and Toolkits for LLBC# and LLBC+ States and Values:
  - List manipulation helpers
  - Value / State / RegionAbs helper lemmas
  - Generic `Val.treeSum` and `State.AnyValTree` toolkit
  - Generic additive counting `ValStepAdditive` and `AtMostOneOf` / `IsZeroOf` toolkit
-/
import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## 1. List Manipulation Helpers -/

theorem list_map_eq_self {α : Type _} {xs : List α} {f : α → α}
    (hf : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]

theorem list_sum_eq_zero_iff {xs : List Nat} :
    xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hx : x = 0 := by omega
      have hxs : xs.sum = 0 := by omega
      exact ⟨hx, ih.mp hxs⟩
    · rintro ⟨rfl, hxs⟩
      have := ih.mpr hxs
      omega

theorem list_perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## 2. General Value, Loan, and RegionAbs Helpers -/

theorem Val.containsLoan_false_of_hasNoLoansOrBorrows {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

theorem Val.containsLoan_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

theorem Val.containsBorrowShrRes_imp_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at h
  | borrowShr ℓ' | borrowRes ℓ' =>
    simpa [Val.containsBorrowShrRes, Val.containsLoan] using h
  | left v _ ih | right v _ ih =>
    exact ih (by simpa [Val.containsBorrowShrRes] using h)
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    have hv := ih (by simpa [Val.containsBorrowShrRes] using h)
    simp [Val.containsLoan, hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · simp [Val.containsLoan, ih₀ h₀]
    · simp [Val.containsLoan, ih₁ h₁]

theorem MergeAbs.vals_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
    w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · left; rw [hvals₀]
      rcases List.mem_append.mp h₀ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
  | @sharedCancel A₀ A₁ A ℓ v pre₁ suf₁ _ hvals₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · exact Or.inl h₀
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf

theorem State.abs_map_absId_updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsVals]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

theorem State.abs_map_absId_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd
    subst hupd
    exact State.abs_map_absId_updateAbsVals Ω absId _
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem RewriteBorrowShr.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | step _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

theorem RewriteBorrowShrRes.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih
  | stepRes _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

theorem RewriteBorrowShrList.abs_map_absId_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | nil _ => rfl
  | cons hstep _ ih => exact ih.trans (RewriteBorrowShr.abs_map_absId_eq hstep)

theorem State.findAbs?_removeAbs_ne (Ω : State) {absId₁ absId₂ : AbsId}
    (hne : absId₁ ≠ absId₂) :
    (Ω.removeAbs absId₂).findAbs? absId₁ = Ω.findAbs? absId₁ := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases h₁ : B.absId == absId₁
      · have hEq : B.absId = absId₁ := eq_of_beq h₁
        have h₂ : (B.absId != absId₂) = Bool.true := by
          simp [bne_iff_ne, hEq, hne]
        simp [h₁, h₂]
      · by_cases h₂ : B.absId != absId₂ <;> simp [h₁, h₂, ih]

theorem State.findAbs?_removeAbs_self (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).findAbs? absId = none := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons]
      by_cases h : B.absId != absId
      · have hfalse : (B.absId == absId) = Bool.false := by
          simpa [bne] using h
        simp [h, hfalse, ih]
      · simp [h, ih]

theorem State.FreshAbsId.of_abs_map_eq {Ω₁ Ω₂ : State} {a : AbsId}
    (heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId)
    (hf : Ω₁.FreshAbsId a) : Ω₂.FreshAbsId a := by
  rintro ⟨B, hB, rfl⟩
  have hmem : B.absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, rfl⟩
  rw [heq] at hmem
  obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
  exact hf ⟨C, hC, hEq⟩

theorem Val.containsLoan_eq_four_or (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ =
      (v.containsLoanShr ℓ || v.containsBorrowShrRes ℓ || v.containsLoanMut ℓ || v.containsBorrowMut ℓ) := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut] using ih
  | borrowMut ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih]
    cases (ℓ == ℓ') <;> cases v.containsLoanShr ℓ <;> cases v.containsBorrowShrRes ℓ <;>
      cases v.containsLoanMut ℓ <;> cases v.containsBorrowMut ℓ <;> rfl
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih]
    cases (ℓ == ℓ') <;> cases v.containsLoanShr ℓ <;> cases v.containsBorrowShrRes ℓ <;>
      cases v.containsLoanMut ℓ <;> cases v.containsBorrowMut ℓ <;> rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih₀, ih₁]
    cases v₀.containsLoanShr ℓ <;> cases v₀.containsBorrowShrRes ℓ <;>
      cases v₀.containsLoanMut ℓ <;> cases v₀.containsBorrowMut ℓ <;>
      cases v₁.containsLoanShr ℓ <;> cases v₁.containsBorrowShrRes ℓ <;>
      cases v₁.containsLoanMut ℓ <;> cases v₁.containsBorrowMut ℓ <;> rfl

theorem Val.containsLoan_iff_four {v : Val} {ℓ : Loan} :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨
      v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨
      v.containsBorrowMut ℓ = Bool.true := by
  rw [Val.containsLoan_eq_four_or]
  simp only [Bool.or_eq_true, or_assoc]

theorem State.containsLoan_iff_four (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔
      Ω.containsLoanShr ℓ ∨ Ω.containsBorrowShrRes ℓ ∨ Ω.containsLoanMut ℓ ∨ Ω.containsBorrowMut ℓ := by
  constructor
  · rintro (⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩)
    · rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨id, u, hid, h1⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨id, u, hid, h2⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨id, u, hid, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨id, u, hid, h4⟩)))
    · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      obtain ⟨u, hu, hc⟩ := hc
      rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h1⟩⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h3⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h4⟩⟩)))
  · rintro (h1 | h2 | h3 | h4)
    · exact State.containsLoan_of_containsLoanShr h1
    · rcases h2 with ⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩
      · exact Or.inl ⟨id, u, hid, Val.containsBorrowShrRes_imp_containsLoan hc⟩
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
        obtain ⟨u, hu, hc⟩ := hc
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, Val.containsBorrowShrRes_imp_containsLoan hc⟩⟩
    · exact State.containsLoan_of_containsLoanMut h3
    · exact State.containsLoan_of_containsBorrowMut h4

theorem Val.canEndMutBor_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.canEndMutBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canEndMutBor = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.canEndMutBor] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.canEndMutBor] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₁ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbm; cases hlook
      have hp := ih hbm; simp [Val.canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hs; cases hlook
      have hp := ih hs; simp [Val.canEndMutBor] at hp

theorem Val.containsLoan_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hs; cases hlook
      exact ih hs (by simp [Val.containsLoan, hcon])

theorem State.containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsLoan_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, State.lookup] at hlook₀
      cases hf : Ω.findAbs? absId with
      | none => simp [hf] at hlook₀
      | some A =>
        simp only [hf] at hlook₀
        have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hf
        have hu : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v₀, hu, hcon₀⟩⟩

theorem State.FreshLoan.containsLoan_false_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some u) :
    u.containsLoan ℓ = Bool.false := by
  cases hcon : u.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hfresh (State.containsLoan_of_lookup hlook hcon)

theorem Val.substLoan_containsLoanShr_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsLoanShr ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsLoanShr ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanShr] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanShr] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩
  | loanShr ℓ' v ih =>
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hhead | htail
    · by_cases heq : ℓ' = ℓ_old
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        exact Or.inl ⟨hhead, by simp [Val.containsLoanShr]⟩
      · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        subst hhead
        exact Or.inr ⟨heq, by simp [Val.containsLoanShr]⟩
    · rcases ih htail with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩

theorem Val.substLoan_containsLoanMut_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsLoanMut ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsLoanMut ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanMut] at hc
  | loanMut ℓ' _ =>
    simp only [Val.substLoan, Val.containsLoanMut] at hc
    by_cases heq : ℓ' = ℓ_old
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc
      exact Or.inl ⟨hc, by simp [Val.containsLoanMut]⟩
    · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      subst hc; exact Or.inr ⟨heq, by simp [Val.containsLoanMut]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanMut, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanMut, h]⟩

theorem Val.substLoan_containsBorrowMut_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsBorrowMut ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsBorrowMut ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsBorrowMut] at hc
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsBorrowMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsBorrowMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩
  | borrowMut ℓ' v ih =>
    simp only [Val.substLoan, Val.containsBorrowMut, Bool.or_eq_true] at hc
    rcases hc with hhead | htail
    · by_cases heq : ℓ' = ℓ_old
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        exact Or.inl ⟨hhead, by simp [Val.containsBorrowMut]⟩
      · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        subst hhead; exact Or.inr ⟨heq, by simp [Val.containsBorrowMut]⟩
    · rcases ih htail with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩

theorem State.substLoan_containsLoanShr_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoanShr ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsLoanShr ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsLoanShr ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsLoanShr_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanShr, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsLoanShr_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

theorem State.substLoan_containsLoanMut_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoanMut ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsLoanMut ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsLoanMut ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsLoanMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanMut, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsLoanMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

theorem State.substLoan_containsBorrowMut_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsBorrowMut ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsBorrowMut ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsBorrowMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsBorrowMut, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsBorrowMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

/-! ## 3. Generic `Val.treeSum` and `State.AnyValTree` Toolkit -/

def Val.treeSum (f : Val → Nat) : Val → Nat
  | .lit l => f (.lit l)
  | .bot τ => f (.bot τ)
  | .loanMut ℓ τ => f (.loanMut ℓ τ)
  | .borrowShr ℓ => f (.borrowShr ℓ)
  | .borrowRes ℓ => f (.borrowRes ℓ)
  | .sym σ τ => f (.sym σ τ)
  | .ignored τ => f (.ignored τ)
  | .left u _ | .right u _ => u.treeSum f
  | .borrowMut ℓ u => f (.borrowMut ℓ .unit) + u.treeSum f
  | .loanShr ℓ u => f (.loanShr ℓ .unit) + u.treeSum f
  | .pair u₀ u₁ => u₀.treeSum f + u₁.treeSum f

theorem Val.treeSum_update_add (f : Val → Nat) {v v' v_p v_x : Val} {vh : ValHole}
    (hlook : v.lookup vh = some v_p)
    (hupd : v.update vh v_x = some v') :
    v'.treeSum f + v_p.treeSum f = v.treeSum f + v_x.treeSum f := by
  induction vh generalizing v_p v_x v' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    omega
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      simpa [Val.treeSum] using ih hmatch hupd
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      simpa [Val.treeSum] using ih hmatch hupd
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch
      injection hlook with hEq; subst hEq
      rw [hmatch] at hupd
      have h := ih hmatch hupd
      simp only [Val.treeSum] at h ⊢
      omega

def fLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fBorMut (ℓ : Loan) : Val → Nat
  | .borrowMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fBorShrRes (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0
  | _ => 0

def fLoanAny (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' _ | .loanMut ℓ' _ | .borrowShr ℓ' | .borrowRes ℓ' | .borrowMut ℓ' _ =>
    if ℓ == ℓ' then 1 else 0
  | _ => 0

def fSym (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | _ => 0

theorem Val.treeSum_borMut_eq (ℓ : Loan) (u : Val) :
    u.treeSum (fBorMut ℓ) = u.countBorrowMut ℓ := by
  induction u <;> simp_all [Val.treeSum, fBorMut, Val.countBorrowMut]

theorem Val.containsLoanMut_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsLoanMut ℓ = Bool.true ↔
      1 ≤ u.treeSum (fLoanMut ℓ) := by
  induction u with
  | loanMut ℓ' _ =>
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all [Val.containsLoanMut, Val.treeSum, fLoanMut]
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.treeSum, fLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.treeSum, fLoanMut] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem Val.containsLoanShr_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsLoanShr ℓ = Bool.true ↔
      1 ≤ u.treeSum (fLoanShr ℓ) := by
  induction u with
  | loanShr ℓ' _ ih =>
    simp only [Val.containsLoanShr, Val.treeSum, Bool.or_eq_true, ih, fLoanShr]
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all <;> omega
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr, Val.treeSum, fLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsLoanShr, Val.treeSum, fLoanShr] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem Val.containsBorrowShrRes_iff_treeSum_pos (ℓ : Loan) (u : Val) :
    u.containsBorrowShrRes ℓ = Bool.true ↔
      1 ≤ u.treeSum (fBorShrRes ℓ) := by
  induction u with
  | borrowShr ℓ' | borrowRes ℓ' =>
    by_cases h : (ℓ == ℓ') = Bool.true <;> simp_all [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes]
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Val.treeSum, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem Val.containsLoan_iff_treeSum_fLoanAny (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.true ↔ 1 ≤ v.treeSum (fLoanAny ℓ) := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, ih₀, ih₁]
    omega
  | left v₀ _ ih =>
    simpa [Val.containsLoan, Val.treeSum, fLoanAny] using ih
  | right v₀ _ ih =>
    simpa [Val.containsLoan, Val.treeSum, fLoanAny] using ih
  | borrowMut ℓ' v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, fLoanAny, ih]
    cases h : (ℓ == ℓ')
    · simp
    · simp only [↓reduceIte, true_or, true_iff]; omega
  | loanShr ℓ' v₀ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, Val.treeSum, fLoanAny, ih]
    cases h : (ℓ == ℓ')
    · simp
    · simp only [↓reduceIte, true_or, true_iff]; omega
  | borrowShr ℓ' =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | borrowRes ℓ' =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | loanMut ℓ' _ =>
    simp only [Val.containsLoan, Val.treeSum, fLoanAny]
    cases (ℓ == ℓ') <;> simp
  | lit _ | bot | sym _ _ | ignored _ =>
    simp [Val.containsLoan, Val.treeSum, fLoanAny]

theorem Val.containsSym_iff_treeSum_fSym (v : Val) (σ : SymId) :
    v.containsSym σ = Bool.true ↔ 1 ≤ v.treeSum (fSym σ) := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true, Val.treeSum, ih₀, ih₁]
    omega
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    simpa [Val.containsSym, Val.treeSum, fSym] using ih
  | sym σ' _ =>
    simp only [Val.containsSym, Val.treeSum, fSym]
    cases (σ == σ') <;> simp
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym, Val.treeSum, fSym]

def State.AnyValTree (f : Val → Nat) (Ω : State) : Prop :=
  (∃ id u, Ω id = some u ∧ 1 ≤ u.treeSum f) ∨
  (∃ A ∈ Ω.abs, ∃ u ∈ A.vals, 1 ≤ u.treeSum f)

theorem State.containsBorrowShrRes_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowShrRes ℓ ↔ Ω.AnyValTree (fBorShrRes ℓ) := by
  simp only [State.containsBorrowShrRes, State.AnyValTree, RegionAbs.containsBorrowShrRes, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsBorrowShrRes_iff_treeSum_pos ℓ u).mpr hc⟩

theorem State.containsLoan_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔ Ω.AnyValTree (fLoanAny ℓ) := by
  simp only [State.containsLoan, State.AnyValTree, RegionAbs.containsLoan, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoan_iff_treeSum_fLoanAny u ℓ).mpr hc⟩

theorem State.containsSym_iff_anyValTree (Ω : State) (σ : SymId) :
    Ω.containsSym σ ↔ Ω.AnyValTree (fSym σ) := by
  simp only [State.containsSym, State.AnyValTree, RegionAbs.containsSym, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsSym_iff_treeSum_fSym u σ).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsSym_iff_treeSum_fSym u σ).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsSym_iff_treeSum_fSym u σ).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsSym_iff_treeSum_fSym u σ).mpr hc⟩

theorem State.containsLoanShr_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoanShr ℓ ↔ Ω.AnyValTree (fLoanShr ℓ) := by
  simp only [State.containsLoanShr, State.AnyValTree, RegionAbs.containsLoanShr, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanShr_iff_treeSum_pos ℓ u).mpr hc⟩

theorem State.containsLoanMut_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsLoanMut ℓ ↔ Ω.AnyValTree (fLoanMut ℓ) := by
  simp only [State.containsLoanMut, State.AnyValTree, RegionAbs.containsLoanMut, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mp hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mp hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · exact Or.inl ⟨id, u, hid, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mpr hu⟩
    · exact Or.inr ⟨A, hA, u, hu, (Val.containsLoanMut_iff_treeSum_pos ℓ u).mpr hc⟩

theorem State.containsBorrowMut_iff_anyValTree (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowMut ℓ ↔ Ω.AnyValTree (fBorMut ℓ) := by
  simp only [State.containsBorrowMut, State.AnyValTree, RegionAbs.containsBorrowMut, List.any_eq_true]
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq] at hu
      exact Or.inl ⟨id, u, hid, hu⟩
    · rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq] at hc
      exact Or.inr ⟨A, hA, u, hu, hc⟩
  · rintro (⟨id, u, hid, hu⟩ | ⟨A, hA, u, hu, hc⟩)
    · refine Or.inl ⟨id, u, hid, ?_⟩
      rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq]; exact hu
    · refine Or.inr ⟨A, hA, u, hu, ?_⟩
      rw [Val.containsBorrowMut_iff_countBorrowMut_pos, ← Val.treeSum_borMut_eq]; exact hc

theorem State.AnyValTree.of_lookup {f : Val → Nat} {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (hpos : 1 ≤ u.treeSum f) :
    Ω.AnyValTree f := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hpos⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hpos⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook
      exact ih hm (by simp only [Val.treeSum]; omega)

theorem State.AnyValTree.of_update {f : Val → Nat} {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω')
    (hany : Ω'.AnyValTree f) :
    Ω.AnyValTree f ∨ 1 ≤ w.treeSum f := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hany with ⟨id', u, hid', hpos⟩ | hA
    · by_cases heq : id' = i
      · subst heq; rw [State.set_self] at hid'; cases hid'; exact Or.inr hpos
      · rw [State.set_ne _ _ heq] at hid'; exact Or.inl (Or.inl ⟨id', u, hid', hpos⟩)
    · exact Or.inl (Or.inr hA)
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A₀ =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
      · exact Or.inl (Or.inl hE)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == absId
        · simp only [hEq, ↓reduceIte] at hu
          rcases List.mem_or_eq_of_mem_set hu with hmem₀ | rfl
          · exact Or.inl (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfind, u, hmem₀, hpos⟩)
          · exact Or.inr hpos
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
          exact Or.inl (Or.inr ⟨B, hB, u, hu, hpos⟩)
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hpair
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ w.treeSum f ∨ 1 ≤ v₁.treeSum f by omega) with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (State.AnyValTree.of_lookup hpair (by simp only [Val.treeSum]; omega))
    · rename_i v₀ v₁ hpair
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ v₀.treeSum f ∨ 1 ≤ w.treeSum f by omega) with hv₀ | hw
        · exact Or.inl (State.AnyValTree.of_lookup hpair (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw
    · rename_i v₀ τ₁ hleft
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · rename_i v₀ τ₀ hright
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · rename_i ℓ' v₀ hbor
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.borrowMut ℓ' .unit) ∨ 1 ≤ w.treeSum f by omega) with hb | hw
        · exact Or.inl (State.AnyValTree.of_lookup hbor (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw
    · rename_i ℓ' v₀ hloan
      rcases ih hupd hany with hΩ | hpos
      · exact Or.inl hΩ
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ w.treeSum f by omega) with hl | hw
        · exact Or.inl (State.AnyValTree.of_lookup hloan (by simp only [Val.treeSum]; omega))
        · exact Or.inr hw

theorem RewriteBorrowShr.anyValTree_imp {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | step _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf] at hpos

theorem RewriteBorrowShrRes.anyValTree_imp {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf_s : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hf_r : ∀ ℓ, f (.borrowRes ℓ) = 0)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | stepShr _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf_s] at hpos
  | stepRes _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, hf_r] at hpos

theorem RewriteBorrowShrList.anyValTree_imp {f : Val → Nat} {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree f) : Ω₁.AnyValTree f := by
  induction hrew with
  | nil _ => exact hany
  | cons hstep _ ih => exact hstep.anyValTree_imp hf (ih hany)

theorem ToAbs.treeSum_pos_imp {f : Val → Nat} {v : Val} {As : List RegionAbs}
    (hign : ∀ τ, f (.ignored τ) = 0)
    (hto : ToAbs v As) {A : RegionAbs} {u : Val}
    (hA : A ∈ As) (hu : u ∈ A.vals) (hpos : 1 ≤ u.treeSum f) :
    1 ≤ v.treeSum f := by
  induction hto generalizing A u with
  | empty _ => nomatch hA
  | plain _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu; exact hpos
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.treeSum] using ih hA hu hpos
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · have := ihl hl hu hpos; simp only [Val.treeSum]; omega
    · have := ihr hr hu hpos; simp only [Val.treeSum]; omega
  | sharedBorrow _ _ _ | sharedLoan _ _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu; exact hpos
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨A_in, hA_in, hu_in⟩
    · simp only [Val.treeSum, hign] at hpos ⊢; omega
    · have := ih hA_in hu_in hpos; simp only [Val.treeSum]; omega

theorem SharedReborrowVal.treeSum_pos_imp {f : Val → Nat} {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hsym : ∀ σ τ, f (.sym σ τ) = 0)
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hpos : 1 ≤ v_k.treeSum f ∨ 1 ≤ v_f.treeSum f)
    (hsplit : (∀ p ∈ splits, f (.loanShr p.2 .unit) = 0) := by intro _ _; rfl) :
    1 ≤ v.treeSum f := by
  induction hpart with
  | lit _ | borrowShr _ => rcases hpos with h | h <;> exact h
  | sym _ _ _ _ =>
    rcases hpos with hk | hf
    · exact hk
    · simp [Val.treeSum, hsym] at hf
  | left _ _ ih =>
    simp only [Val.treeSum] at hpos ⊢; exact ih hpos hsplit
  | right _ _ ih =>
    simp only [Val.treeSum] at hpos ⊢; exact ih hpos hsplit
  | @pair a a_k a_f b b_k b_f splits_a splits_b _ _ _ ih₁ ih₂ =>
    simp only [Val.treeSum] at hpos ⊢
    have hsplit_a : ∀ p ∈ splits_a, f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_append_left _ hp)
    have hsplit_b : ∀ p ∈ splits_b, f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_append_right _ hp)
    rcases (show (1 ≤ a_k.treeSum f ∨ 1 ≤ a_f.treeSum f) ∨ (1 ≤ b_k.treeSum f ∨ 1 ≤ b_f.treeSum f) by omega) with h₁ | h₂
    · have := ih₁ h₁ hsplit_a; omega
    · have := ih₂ h₂ hsplit_b; omega
  | @loanShr_keep ℓ' w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inl h₁) hsplit; omega
    · have := ih (Or.inr hf) hsplit; omega
  | @loanShr_fresh ℓ' w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    rcases hpos with hk | hf
    · have := ih (Or.inl hk) hsplit; omega
    · rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inr h₁) hsplit; omega
  | @loanShr_split_keep ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    have hsplit' : ∀ p ∈ splits', f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_cons_of_mem _ hp)
    have hsplit_r : f (.loanShr ℓ_r .unit) = 0 := hsplit (ℓ_a, ℓ_r) (List.mem_cons.mpr (Or.inl rfl))
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ_a .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inl h₁) hsplit'; omega
    · rcases (show 1 ≤ f (.loanShr ℓ_r .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · rw [hsplit_r] at h₀; contradiction
      · have := ih (Or.inr h₁) hsplit'; omega
  | @loanShr_split_fresh ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.treeSum] at hpos ⊢
    have hsplit' : ∀ p ∈ splits', f (.loanShr p.2 .unit) = 0 := fun p hp => hsplit p (List.mem_cons_of_mem _ hp)
    have hsplit_r : f (.loanShr ℓ_r .unit) = 0 := hsplit (ℓ_a, ℓ_r) (List.mem_cons.mpr (Or.inl rfl))
    rcases hpos with hk | hf
    · rcases (show 1 ≤ f (.loanShr ℓ_r .unit) ∨ 1 ≤ wk.treeSum f by omega) with h₀ | h₁
      · rw [hsplit_r] at h₀; contradiction
      · have := ih (Or.inl h₁) hsplit'; omega
    · rcases (show 1 ≤ f (.loanShr ℓ_a .unit) ∨ 1 ≤ wf.treeSum f by omega) with h₀ | h₁
      · omega
      · have := ih (Or.inr h₁) hsplit'; omega

theorem SharedReborrowVal.split_has_loanShr {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) {p : Loan × Loan} (hp : p ∈ splits) :
    1 ≤ v_k.treeSum (fLoanShr p.2) ∨ 1 ≤ v_f.treeSum (fLoanShr p.2) := by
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
      right
      change 1 ≤ fLoanShr ℓ_r (.loanShr ℓ_r .unit) + wf.treeSum (fLoanShr ℓ_r)
      simp [fLoanShr]
    | tail _ hp' =>
      rcases ih hp' with h | h
      · left; simp only [Val.treeSum]; omega
      · right; simp only [Val.treeSum]; omega
  | @loanShr_split_fresh ℓ_a ℓ_r w wk wf splits' _ ih =>
    cases hp with
    | head =>
      left
      change 1 ≤ fLoanShr ℓ_r (.loanShr ℓ_r .unit) + wk.treeSum (fLoanShr ℓ_r)
      simp [fLoanShr]
    | tail _ hp' =>
      rcases ih hp' with h | h
      · left; simp only [Val.treeSum]; omega
      · right; simp only [Val.treeSum]; omega

theorem Val.treeSum_zero_of_hasNoLoansOrBorrows {f : Val → Nat}
    (h0 : (∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
      (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0))
    {v : Val} (hv : v.hasNoLoansOrBorrows = Bool.true) :
    v.treeSum f = 0 := by
  induction v with
  | lit l => exact h0.1 l
  | bot τ => exact h0.2.1 τ
  | sym σ τ => exact h0.2.2.1 σ τ
  | ignored τ => exact h0.2.2.2 τ
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv; simpa [Val.treeSum] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv; simp [Val.treeSum, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

theorem State.AnyValTree.of_updateAbsVals {f : Val → Nat} {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hsub : ∀ u ∈ vals', 1 ≤ u.treeSum f → ∃ w ∈ A.vals, 1 ≤ w.treeSum f)
    (hany : (Ω.updateAbsVals A.absId vals').AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · simp only [hEq, ↓reduceIte] at hu
      obtain ⟨w, hw, hw_pos⟩ := hsub u hu hpos
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, w, hw, hw_pos⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hu
      exact Or.inr ⟨B, hB, u, hu, hpos⟩

theorem State.anyValTree_subset_of_step {f : Val → Nat} {Ω_l Ω_r : State}
    (h0 : (∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
      (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0) ∧
      (∀ ℓ, f (.borrowShr ℓ) = 0) ∧ (∀ ℓ, f (.borrowRes ℓ) = 0))
    (hsub : Ω_r.AnyValTree f)
    (hcase :
      (∃ h w, Ω_l.update h w = some Ω_r ∧ w.treeSum f = 0) ∨
      (∃ h v u τ Ω₁, Ω_l.lookup h = some v ∧ Ω_l.update h (.bot τ) = some Ω₁ ∧ Ω_r = Ω₁.set (.unnamed u) v) ∨
      (∃ u v As, Ω_l (.unnamed u) = some v ∧ ToAbs v As ∧ Ω_r = (Ω_l.erase (.unnamed u)).pushAbsList As) ∨
      (∃ A₀ A₁ A, Ω_l.findAbs? A₀.absId = some A₀ ∧ Ω_l.findAbs? A₁.absId = some A₁ ∧
        MergeAbs A₀ A₁ A ∧ Ω_r = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ∨
      (∃ A : RegionAbs, Ω_r = Ω_l.removeAbs A.absId)) :
    Ω_l.AnyValTree f := by
  rcases hcase with ⟨h, w, hupd, hw0⟩ | ⟨h, v, u, τ, Ω₁, hlook, hupd, rfl⟩ |
    ⟨u, v, As, hlook, hto, rfl⟩ | ⟨A₀, A₁, A, hA₀, hA₁, hmerge, rfl⟩ | ⟨A, rfl⟩
  · rcases State.AnyValTree.of_update hupd hsub with hΩ | hpos
    · exact hΩ
    · omega
  · rcases hsub with ⟨id', w, hid', hpos⟩ | hA
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [State.set_self] at hid'; cases hid'
        exact State.AnyValTree.of_lookup hlook hpos
      · rw [State.set_ne _ _ heq] at hid'
        rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hbot
        · exact hΩ
        · simp [Val.treeSum, h0.2.1] at hbot
    · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hbot
      · exact hΩ
      · simp [Val.treeSum, h0.2.1] at hbot
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · simp only [State.pushAbsList_apply, State.erase_apply] at hid'
      cases heq : id' == .unnamed u <;> simp [heq] at hid'
      exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.pushAbsList, List.mem_append] at hB
      rcases hB with hB_old | hB_new
      · exact Or.inr ⟨B, hB_old, w, hw, hpos⟩
      · have hpos_v := ToAbs.treeSum_pos_imp h0.2.2.2.1 hto hB_new hw hpos
        exact Or.inl ⟨.unnamed u, v, hlook, hpos_v⟩
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_rem | rfl
      · simp only [State.removeAbs, List.mem_filter] at hB_rem
        exact Or.inr ⟨B, hB_rem.1.1, w, hw, hpos⟩
      · rcases MergeAbs.vals_subset hmerge hw with hw₀ | hw₁
        · exact Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, w, hw₀, hpos⟩
        · exact Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, w, hw₁, hpos⟩
  · rcases hsub with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
    · exact Or.inl ⟨id', w, hid', hpos⟩
    · simp only [State.removeAbs, List.mem_filter] at hB
      exact Or.inr ⟨B, hB.1, w, hw, hpos⟩

/-! ## 4. Generic Additive Counting and `AtMostOneOf` / `IsZeroOf` Toolkit -/

structure ValStepAdditive (cnt : Val → Nat) : Prop where
  lit_zero : ∀ l, cnt (.lit l) = 0
  bot_zero : ∀ τ, cnt (.bot τ) = 0
  ignored_zero : ∀ τ, cnt (.ignored τ) = 0
  borrowShr_zero : ∀ ℓ, cnt (.borrowShr ℓ) = 0
  borrowRes_zero : ∀ ℓ, cnt (.borrowRes ℓ) = 0
  pair_add : ∀ v₀ v₁, cnt (.pair v₀ v₁) = cnt v₀ + cnt v₁
  left_eq : ∀ v τ, cnt (.left v τ) = cnt v
  right_eq : ∀ v τ, cnt (.right v τ) = cnt v
  loanShr_eq : ∀ ℓ v, cnt (.loanShr ℓ v) = cnt v
  borrowMut_ge : ∀ ℓ v, cnt v ≤ cnt (.borrowMut ℓ v)
  borrowMut_diff : ∀ ℓ v w, cnt (.borrowMut ℓ w) + cnt v = cnt (.borrowMut ℓ v) + cnt w

def listSumCnt (cnt : Val → Nat) (vs : List Val) : Nat :=
  (vs.map cnt).sum

def absSumCnt (cnt : Val → Nat) (As : List RegionAbs) : Nat :=
  (As.map (fun A => listSumCnt cnt A.vals)).sum

theorem listSumCnt_append (cnt : Val → Nat) (vs₁ vs₂ : List Val) :
    listSumCnt cnt (vs₁ ++ vs₂) = listSumCnt cnt vs₁ + listSumCnt cnt vs₂ := by
  simp [listSumCnt, List.map_append, List.sum_append]

theorem absSumCnt_append (cnt : Val → Nat) (As₁ As₂ : List RegionAbs) :
    absSumCnt cnt (As₁ ++ As₂) = absSumCnt cnt As₁ + absSumCnt cnt As₂ := by
  simp [absSumCnt, List.map_append, List.sum_append]

theorem listSumCnt_set_eq (cnt : Val → Nat) {vs : List Val} {idx : Nat} {u : Val} (w : Val)
    (hget : vs[idx]? = some u) :
    cnt u ≤ listSumCnt cnt vs ∧
    listSumCnt cnt (vs.set idx w) + cnt u = listSumCnt cnt vs + cnt w := by
  induction vs generalizing idx with
  | nil => simp at hget
  | cons v vs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [listSumCnt, List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨hle, heq⟩ := ih hget
      simp only [listSumCnt, List.set_cons_succ, List.map_cons, List.sum_cons] at hle heq ⊢
      omega

theorem absSumCnt_cons (cnt : Val → Nat) (B : RegionAbs) (Bs : List RegionAbs) :
    absSumCnt cnt (B :: Bs) = listSumCnt cnt B.vals + absSumCnt cnt Bs := rfl

theorem listSumCnt_cons (cnt : Val → Nat) (v : Val) (vs : List Val) :
    listSumCnt cnt (v :: vs) = cnt v + listSumCnt cnt vs := rfl

theorem absSumCnt_updateAbsVals_eq (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs} (vals' : List Val)
    (hfind : As.find? (fun B => B.absId == absId) = some A)
    (huniq : As.countP (fun B => B.absId == absId) ≤ 1) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As ∧
    absSumCnt cnt (As.map (fun B => if B.absId == absId then { B with vals := vals' } else B)) +
      listSumCnt cnt A.vals = absSumCnt cnt As + listSumCnt cnt vals' := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    by_cases hEq : (B.absId == absId) = Bool.true
    · simp only [List.find?_cons, hEq] at hfind
      injection hfind with hAB; subst hAB
      simp only [List.countP_cons, hEq, ite_true] at huniq
      have hzero : Bs.countP (fun C => C.absId == absId) = 0 := by omega
      have hmap_id : Bs.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = Bs := by
        apply list_map_eq_self
        intro C hC
        have hfalse : (C.absId == absId) = Bool.false :=
          Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hzero C hC)
        simp [hfalse]
      simp only [List.map_cons, hEq, ite_true, hmap_id, absSumCnt_cons]
      omega
    · have hfalse : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      simp only [List.find?_cons, hfalse] at hfind
      simp only [List.countP_cons, hfalse, Bool.false_eq_true, ite_false] at huniq
      obtain ⟨hle, heq⟩ := ih hfind (by omega)
      simp only [List.map_cons, hfalse, Bool.false_eq_true, ite_false, absSumCnt_cons]
      omega

theorem state_update_cnt_balance {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        cnt u ≤ cnt v₀ ∧ cnt v₀' + cnt u = cnt v₀ + cnt w) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧ cnt u ≤ absSumCnt cnt Ω.abs ∧
        absSumCnt cnt Ω'.abs + cnt u = absSumCnt cnt Ω.abs + cnt w) := by
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    refine ⟨fun _ => ⟨id, u, w, hlook, rfl, Nat.le_refl _, by omega⟩,
      fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd
      subst hupd
      have huniqA : Ω.abs.countP (fun B => B.absId == absId) ≤ 1 := huniq
      obtain ⟨hle_set, heq_set⟩ := listSumCnt_set_eq cnt w hlook
      obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt (A.vals.set idx w) hA huniqA
      refine ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, Nat.le_trans hle_set hle_abs, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · -- `.fst`
      split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hu; subst hu
      rw [hpair] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁
      have hp' := hadd.pair_add w v₁
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.snd`
      split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hu; subst hu
      rw [hpair] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁
      have hp' := hadd.pair_add v₀ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.left`
      split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      injection hlook with hu; subst hu
      rw [hleft] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hleft hupd huniq_h
      have hl := hadd.left_eq v₀ τ₁
      have hl' := hadd.left_eq w τ₁
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.right`
      split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      injection hlook with hu; subst hu
      rw [hright] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hright hupd huniq_h
      have hr := hadd.right_eq v₀ τ₀
      have hr' := hadd.right_eq w τ₀
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.borrowMut`
      split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      injection hlook with hu; subst hu
      rw [hbor] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hbor hupd huniq_h
      have hbge := hadd.borrowMut_ge ℓ v₀
      have hbd := hadd.borrowMut_diff ℓ v₀ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.loanShr`
      split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      injection hlook with hu; subst hu
      rw [hloan] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hloan hupd huniq_h
      have hls := hadd.loanShr_eq ℓ v₀
      have hls' := hadd.loanShr_eq ℓ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩

def IsZeroOf (cnt : Val → Nat) (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → cnt v = 0) ∧ absSumCnt cnt Ω.abs = 0

def AtMostOneOf (cnt : Val → Nat) (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → cnt v ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    1 ≤ cnt v₁ → cnt v₂ = 0) ∧
  absSumCnt cnt Ω.abs ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ 1 ≤ cnt v) ∧ 1 ≤ absSumCnt cnt Ω.abs)

theorem AtMostOneOf.of_zero {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω) :
    AtMostOneOf cnt Ω := by
  have hz2 := hz.2
  refine ⟨fun id v h => by have := hz.1 id v h; omega,
    fun _ id₂ _ v₂ _ _ h₂ _ => hz.1 id₂ v₂ h₂,
    by omega,
    fun ⟨_, ha⟩ => by omega⟩

theorem AtMostOneOf.of_zero_set {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (id : Ident) {w : Val} (hw : cnt w ≤ 1) :
    AtMostOneOf cnt (Ω.set id w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id' v hget
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hget; injection hget with hv; subst hv; exact hw
    · rw [State.set_ne Ω w heq] at hget; have := hz.1 id' v hget; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hpos₁
    by_cases heq₁ : id₁ = id
    · subst heq₁
      rw [State.set_ne Ω w hne.symm] at h₂
      exact hz.1 id₂ v₂ h₂
    · rw [State.set_ne Ω w heq₁] at h₁
      have := hz.1 id₁ v₁ h₁; omega
  · simp [hz.2]
  · rintro ⟨_, ha⟩; simp [hz.2] at ha

theorem AtMostOneOf.of_zero_pushAbs {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A : RegionAbs} (hA : listSumCnt cnt A.vals ≤ 1) :
    AtMostOneOf cnt (Ω.pushAbs A) := by
  have habs : absSumCnt cnt (Ω.pushAbs A).abs ≤ 1 := by
    simp only [State.pushAbs, absSumCnt_append, hz.2]
    simpa [absSumCnt] using hA
  refine ⟨fun id v h => by have := hz.1 id v h; omega,
    fun _ id₂ _ v₂ _ _ h₂ _ => hz.1 id₂ v₂ h₂,
    habs,
    fun ⟨⟨id, v, hget, hp⟩, _⟩ => by have := hz.1 id v hget; omega⟩

theorem AtMostOneOf.of_zero_update {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : cnt w ≤ 1) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hfalse hin
    have hv₀_z : cnt v₀ = 0 := hz.1 id v₀ hv₀
    exact AtMostOneOf.of_zero_set hz id (by omega)
  | true =>
    obtain ⟨henv, hle, heq⟩ := htrue hin
    have habs_z : absSumCnt cnt Ω.abs = 0 := hz.2
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨fun id v hg => by rw [hget_eq] at hg; have := hz.1 id v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => by rw [hget_eq] at h₂; exact hz.1 id₂ v₂ h₂,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, _⟩ => by rw [hget_eq] at hg; have := hz.1 id v hg; omega⟩

theorem AtMostOneOf.of_erase {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (id : Ident) :
    AtMostOneOf cnt (Ω.erase id) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    rw [State.erase_apply] at hg
    split at hg <;> try contradiction
    exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rw [State.erase_apply] at h₁ h₂
    split at h₁ <;> try contradiction
    split at h₂ <;> try contradiction
    exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    rw [State.erase_apply] at hg
    split at hg <;> try contradiction
    exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

theorem AtMostOneOf.of_set_zero_general {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (id : Ident) {w : Val} (hw : cnt w = 0) :
    AtMostOneOf cnt (Ω.set id w) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg; exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    by_cases heq₁ : id₁ = id
    · subst heq₁; rw [State.set_self] at h₁; injection h₁ with hv; subst hv; omega
    · rw [State.set_ne Ω w heq₁] at h₁
      by_cases heq₂ : id₂ = id
      · subst heq₂; rw [State.set_self] at h₂; injection h₂ with hv; subst hv; exact hw
      · rw [State.set_ne Ω w heq₂] at h₂
        exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg
      exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

theorem AtMostOneOf.of_set_zero {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {id : Ident} (hnone : Ω id = none) {w : Val} (hw : cnt w = 0) :
    AtMostOneOf cnt (Ω.set id w) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg; exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    by_cases heq₁ : id₁ = id
    · subst heq₁; rw [State.set_self] at h₁; injection h₁ with hv; subst hv; omega
    · rw [State.set_ne Ω w heq₁] at h₁
      by_cases heq₂ : id₂ = id
      · subst heq₂; rw [State.set_self] at h₂; injection h₂ with hv; subst hv; exact hw
      · rw [State.set_ne Ω w heq₂] at h₂
        exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg
      exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

theorem AtMostOneOf.of_pushAbs_zero {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {A : RegionAbs} (hA : listSumCnt cnt A.vals = 0) :
    AtMostOneOf cnt (Ω.pushAbs A) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_eq : absSumCnt cnt (Ω.pushAbs A).abs = absSumCnt cnt Ω.abs := by
    simp [State.pushAbs, absSumCnt, hA]
  exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

theorem AtMostOneOf.of_update_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hle_w : cnt w ≤ cnt u) :
    AtMostOneOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id₀ v₀ hv₀
    have hv₀'_le : cnt v₀' ≤ cnt v₀ := by omega
    refine ⟨?_, ?_, habs, ?_⟩
    · intro id' v hg
      by_cases heq_id : id' = id₀
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
      · rw [State.set_ne Ω v₀' heq_id] at hg; exact hcnt id' v hg
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      by_cases heq₁ : id₁ = id₀
      · subst heq₁
        rw [State.set_self] at h₁; injection h₁ with hv₁; subst hv₁
        rw [State.set_ne Ω v₀' hne.symm] at h₂
        exact hpair id₁ id₂ v₀ v₂ hne hv₀ h₂ (by omega)
      · rw [State.set_ne Ω v₀' heq₁] at h₁
        by_cases heq₂ : id₂ = id₀
        · subst heq₂
          rw [State.set_self] at h₂; injection h₂ with hv₂; subst hv₂
          have hz₀ := hpair id₁ id₂ v₁ v₀ hne h₁ hv₀ hp₁
          omega
        · rw [State.set_ne Ω v₀' heq₂] at h₂
          exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      by_cases heq_id : id' = id₀
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv
        exact hcross ⟨⟨id', v₀, hv₀, by omega⟩, ha⟩
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    have habs'_le : absSumCnt cnt Ω'.abs ≤ absSumCnt cnt Ω.abs := by omega
    refine ⟨fun id v hg => hcnt id v (by rwa [← hget_eq]),
      fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ =>
        hpair id₁ id₂ v₁ v₂ hne (by rwa [← hget_eq]) (by rwa [← hget_eq]) hp₁,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hcross ⟨⟨id, v, by rwa [← hget_eq], hp⟩, by omega⟩⟩

theorem AtMostOneOf.zero_of_update_pos {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hpos : 1 ≤ cnt u)
    (hw : cnt w = 0) :
    cnt u = 1 ∧ IsZeroOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id v₀ hv₀
    have hu1 : cnt u = 1 := by omega
    have hv₀'_z : cnt v₀' = 0 := by omega
    refine ⟨hu1, ?_, ?_⟩
    · intro id' v hg
      by_cases heq_id : id' = id
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv; exact hv₀'_z
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hpair id id' v₀ v (Ne.symm heq_id) hv₀ hg (by omega)
    · simp only [State.set_abs]
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ n => exfalso; exact hcross ⟨⟨id, v₀, hv₀, by omega⟩, by omega⟩
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hu1 : cnt u = 1 := by omega
    have habs'_z : absSumCnt cnt Ω'.abs = 0 := by omega
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨hu1, ?_, habs'_z⟩
    intro id v hg
    rw [hget_eq] at hg
    cases hc : cnt v with
    | zero => rfl
    | succ n => exfalso; exact hcross ⟨⟨id, v, hg, by omega⟩, by omega⟩

theorem AtMostOneOf.of_move_to_set {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h w_id : Val} {id : Ident}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_h : cnt w_h = 0)
    (hnone : Ω₁ id = none)
    (hw_id : cnt w_id ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.set id w_id) := by
  cases hcu : cnt u with
  | zero =>
    have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
    exact h₁.of_set_zero hnone (by omega)
  | succ n =>
    obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_set hz₁ id (by omega)

theorem AtMostOneOf.of_move_to_pushAbs {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h : Val} {A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_h : cnt w_h = 0)
    (hA : listSumCnt cnt A.vals ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.pushAbs A) := by
  cases hcu : cnt u with
  | zero =>
    have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
    exact h₁.of_pushAbs_zero (by omega)
  | succ n =>
    obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_pushAbs hz₁ (by omega)

theorem AtMostOneOf.of_erase_pushAbsList {cnt : Val → Nat}
    {Ω : State} {id : Ident} {u : Val} {As : List RegionAbs}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω id = some u)
    (hAs : absSumCnt cnt As ≤ cnt u) :
    AtMostOneOf cnt ((Ω.erase id).pushAbsList As) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hu_le : cnt u ≤ 1 := hcnt id u hlook
  cases hcu : cnt u with
  | zero =>
    have hAs_z : absSumCnt cnt As = 0 := by omega
    have habs_eq : absSumCnt cnt ((Ω.erase id).pushAbsList As).abs = absSumCnt cnt Ω.abs := by
      simp [State.pushAbsList, State.erase, absSumCnt_append, hAs_z]
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro id' v hg
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        exact hcnt id' v hg
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      simp only [State.pushAbsList_apply, State.erase_apply] at h₁ h₂
      by_cases heq₁ : id₁ == id
      · simp [heq₁] at h₁
      · by_cases heq₂ : id₂ == id
        · simp [heq₂] at h₂
        · simp only [heq₁, heq₂, Bool.false_eq_true, ite_false] at h₁ h₂
          exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        exact hcross ⟨⟨id', v, hg, hp⟩, by omega⟩
  | succ n =>
    have habs_z : absSumCnt cnt Ω.abs = 0 := by
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ m => exfalso; exact hcross ⟨⟨id, u, hlook, by omega⟩, by omega⟩
    have henv_z : ∀ id' v, ((Ω.erase id).pushAbsList As) id' = some v → cnt v = 0 := by
      intro id' v hg
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        have hne_id : id ≠ id' := fun e => by subst e; simp at heq
        exact hpair id id' u v hne_id hlook hg (by omega)
    have habs_le : absSumCnt cnt ((Ω.erase id).pushAbsList As).abs ≤ 1 := by
      simp only [State.pushAbsList, State.erase, absSumCnt_append, habs_z]
      omega
    refine ⟨fun id' v hg => by have := henv_z id' v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => henv_z id₂ v₂ h₂,
      habs_le,
      fun ⟨⟨id', v, hg, hp⟩, _⟩ => by have := henv_z id' v hg; omega⟩

theorem absSumCnt_removeAbs_le (cnt : Val → Nat) (As : List RegionAbs) (absId : AbsId) :
    absSumCnt cnt (As.filter (fun B => B.absId != absId)) ≤ absSumCnt cnt As := by
  induction As with
  | nil => simp [absSumCnt]
  | cons B Bs ih =>
    by_cases hB : (B.absId != absId) = Bool.true
    · simp only [List.filter_cons, hB, ite_true, absSumCnt_cons]; omega
    · have hf : (B.absId != absId) = Bool.false := Bool.eq_false_iff.mpr hB
      simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, absSumCnt_cons]; omega

theorem absSumCnt_removeAbs_add_of_find (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : As.find? (fun B => B.absId == absId) = some A) :
    absSumCnt cnt (As.filter (fun B => B.absId != absId)) + listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    by_cases hEq : (B.absId == absId) = Bool.true
    · simp only [List.find?_cons, hEq] at hfind
      injection hfind with hAB; subst hAB
      have hbne : (B.absId != absId) = Bool.false := by simp [bne, hEq]
      have hsub := absSumCnt_removeAbs_le cnt Bs absId
      simp only [List.filter_cons, hbne, Bool.false_eq_true, ite_false, absSumCnt_cons] at hsub ⊢
      omega
    · have hfalse : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      have hbne : (B.absId != absId) = Bool.true := by simp [bne, hfalse]
      simp only [List.find?_cons, hfalse] at hfind
      have hih := ih hfind
      simp only [List.filter_cons, hbne, ite_true, absSumCnt_cons] at hih ⊢
      omega

theorem toAbs_absSumCnt_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    (hplain_empty : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → cnt w ≤ cnt w)
    {v : Val} {As : List RegionAbs} (htoAbs : ToAbs v As)
    (hemp : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → 0 ≤ cnt w) :
    absSumCnt cnt As ≤ cnt v := by
  let _ := hplain_empty; let _ := hemp
  have hflat : ∀ Xs : List RegionAbs, listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
    intro Xs
    induction Xs with
    | nil => simp [listSumCnt, absSumCnt]
    | cons B Bs ihB =>
      simp only [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
  induction htoAbs with
  | empty _ => simp [absSumCnt]
  | plain absId regions _ => simp [absSumCnt, listSumCnt]
  | sumLeft _ ih => rw [hadd.left_eq]; exact ih
  | sumRight _ ih => rw [hadd.right_eq]; exact ih
  | pair _ _ _ ih_l ih_r =>
    rw [absSumCnt_append, hadd.pair_add]; omega
  | sharedBorrow _ _ ℓ => simp [absSumCnt, listSumCnt, hadd.borrowShr_zero]
  | sharedLoan _ _ ℓ w _ => simp [absSumCnt, listSumCnt, hadd.loanShr_eq]
  | mutLoan _ _ ℓ τ => simp [absSumCnt, listSumCnt]
  | @mutBorrow ℓ w As_in absId regions τ _ _ _ _ _ ih =>
    have hfl := hflat As_in
    have hign : cnt (.borrowMut ℓ (.ignored τ)) ≤ cnt (.borrowMut ℓ w) - cnt w := by
      have hd := hadd.borrowMut_diff ℓ w (.ignored τ)
      have hge := hadd.borrowMut_ge ℓ w
      rw [hadd.ignored_zero] at hd
      omega
    have hge := hadd.borrowMut_ge ℓ w
    have hcons : absSumCnt cnt [{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap RegionAbs.vals }] =
        cnt (.borrowMut ℓ (.ignored τ)) + listSumCnt cnt (As_in.flatMap RegionAbs.vals) := by
      simp [absSumCnt, listSumCnt]
    rw [hcons, hfl]
    omega

theorem mergeAbs_listSumCnt_le (cnt : Val → Nat) {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) :
    listSumCnt cnt A.vals ≤ listSumCnt cnt A₀.vals + listSumCnt cnt A₁.vals := by
  induction hmerge with
  | union B₀ B₁ _ => simp [listSumCnt_append]
  | @mutCancel B₀ B₁ B ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h₀ : listSumCnt cnt B₀.vals = listSumCnt cnt pre₀ + cnt (.loanMut ℓ τ) + listSumCnt cnt suf₀ := by
      simp [hvals₀, listSumCnt, Nat.add_assoc]
    have h₁ : listSumCnt cnt B₁.vals = listSumCnt cnt pre₁ + cnt (.borrowMut ℓ (.ignored τ)) + listSumCnt cnt suf₁ := by
      simp [hvals₁, listSumCnt, Nat.add_assoc]
    have h₀' : listSumCnt cnt { B₀ with vals := pre₀ ++ suf₀ }.vals = listSumCnt cnt pre₀ + listSumCnt cnt suf₀ :=
      listSumCnt_append cnt pre₀ suf₀
    have h₁' : listSumCnt cnt { B₁ with vals := pre₁ ++ suf₁ }.vals = listSumCnt cnt pre₁ + listSumCnt cnt suf₁ :=
      listSumCnt_append cnt pre₁ suf₁
    omega
  | @sharedCancel B₀ B₁ B ℓ v pre₁ suf₁ _ hvals₁ _ ih =>
    have h₁ : listSumCnt cnt B₁.vals = listSumCnt cnt pre₁ + cnt (.borrowShr ℓ) + listSumCnt cnt suf₁ := by
      simp [hvals₁, listSumCnt, Nat.add_assoc]
    have h₁' : listSumCnt cnt { B₁ with vals := pre₁ ++ suf₁ }.vals = listSumCnt cnt pre₁ + listSumCnt cnt suf₁ :=
      listSumCnt_append cnt pre₁ suf₁
    omega

theorem IsZeroOf.of_update_zero {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : cnt w = 0) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hfalse hin
    have hv₀_z := hz.1 id v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle, heq⟩ := htrue hin
    have habs_z := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem rewriteBorrowShr_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hz
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowShr_zero ℓ₁)

theorem rewriteBorrowShrRes_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hz
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowShr_zero ℓ₁)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowRes_zero ℓ₁)

theorem rewriteBorrowShr_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowShr_zero, hadd.borrowShr_zero]; exact Nat.le_refl 0)

theorem rewriteBorrowShrRes_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowShr_zero, hadd.borrowShr_zero]; exact Nat.le_refl 0)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowRes_zero, hadd.borrowRes_zero]; exact Nat.le_refl 0)

theorem rewriteBorrowShrList_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | nil _ => exact hz
  | cons hstep _ ih => exact ih (rewriteBorrowShr_preserves_isZeroOf hadd hstep hz)

theorem rewriteBorrowShrList_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | nil _ => exact hamo
  | cons hstep _ ih => exact ih (rewriteBorrowShr_preserves_atMostOneOf hadd hstep hamo)

theorem atMostOneOf_mergeAbs {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A) :
    AtMostOneOf cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hA₁_rem : (Ω_l.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
    rw [State.findAbs?_removeAbs_ne Ω_l hne.symm, hA₁]
  have hb₀ := absSumCnt_removeAbs_add_of_find cnt hA₀
  have hb₁ := absSumCnt_removeAbs_add_of_find cnt (As := (Ω_l.removeAbs A₀.absId).abs) hA₁_rem
  have hm := mergeAbs_listSumCnt_le cnt hmerge
  have hsingle : absSumCnt cnt [A] = listSumCnt cnt A.vals := by simp [absSumCnt]
  have habs_le : absSumCnt cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).abs ≤
      absSumCnt cnt Ω_l.abs := by
    simp only [State.pushAbs, absSumCnt_append, hsingle]
    simp only [State.removeAbs] at hb₀ hb₁ ⊢
    omega
  refine ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

theorem List.getElem?_append_ne_mid {α : Type} (pre suf : List α) (w v : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    (pre ++ [w] ++ suf)[idx]? = (pre ++ [v] ++ suf)[idx]? := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlen₁ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlen₂ : idx < (pre ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    have hlen : idx < pre.length := hlt
    rw [List.getElem?_append_left hlen, List.getElem?_append_left hlen]
  · have hlen₁ : (pre ++ [w]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlen₂ : (pre ++ [v]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_append_right hlen₁, List.getElem?_append_right hlen₂]
    simp only [List.length_append, List.length_singleton]

theorem List.set_append_ne_mid {α : Type} (pre suf : List α) (w v u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v] ++ suf).set idx u = pre' ++ [v] ++ suf' := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [v]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]

theorem List.getElem?_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    (pre ++ [v₀, v₁] ++ suf)[idx]? = (pre ++ [w] ++ suf)[if idx < pre.length then idx else idx - 1]? := by
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    have hlen₁ : idx < (pre ++ [v₀, v₁]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [if_neg hlt]
    have hle₁ : (pre ++ [v₀, v₁]).length ≤ idx := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [w]).length ≤ idx - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hsub : idx - (pre.length + 2) = idx - 1 - (pre.length + 1) := by omega
    rw [hsub]

theorem List.set_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ u : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    let idx_l := if idx < pre.length then idx else idx - 1
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx_l u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v₀, v₁] ++ suf).set idx u = pre' ++ [v₀, v₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v₀, v₁] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [if_neg hlt]
    refine ⟨pre, suf.set (idx - pre.length - 2) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx - 1) u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - 1 - (pre.length + 1) = idx - pre.length - 2 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [v₀, v₁]).length ≤ idx := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v₀, v₁]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - (pre.length + 2) = idx - pre.length - 2 := by omega
      rw [hrew, hsub]

theorem List.getElem?_append_mid {α : Type} (pre suf : List α) (x : α) :
    (pre ++ [x] ++ suf)[pre.length]? = some x := by
  have hlen : pre.length < (pre ++ [x]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [List.getElem?_append_left hlen, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem List.set_append_mid {α : Type} (pre suf : List α) (x y : α) :
    (pre ++ [x] ++ suf).set pre.length y = pre ++ [y] ++ suf := by
  have hlt : pre.length < (pre ++ [x]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [List.set_append_left pre.length y hlt, List.set_append_right pre.length y (Nat.le_refl _)]
  simp

theorem List.getElem?_append_pair_fst {α : Type} (pre suf : List α) (x₀ x₁ : α) :
    (pre ++ [x₀, x₁] ++ suf)[pre.length]? = some x₀ := by
  have hlen : pre.length < (pre ++ [x₀, x₁]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [List.getElem?_append_left hlen, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem List.set_append_pair_fst {α : Type} (pre suf : List α) (x x' y : α) :
    (pre ++ [x, y] ++ suf).set pre.length x' = pre ++ [x', y] ++ suf := by
  have hlen : pre.length < (pre ++ [x, y]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h1 := List.set_append_left pre.length x' (s := pre ++ [x, y]) (t := suf) hlen
  rw [h1]
  have hle : pre.length ≤ pre.length := by omega
  have h2 := List.set_append_right pre.length x' (s := pre) (t := [x, y]) hle
  rw [h2]
  simp only [Nat.sub_self, List.set_cons_zero]

theorem List.getElem?_append_pair_snd {α : Type} (pre suf : List α) (x₀ x₁ : α) :
    (pre ++ [x₀, x₁] ++ suf)[pre.length + 1]? = some x₁ := by
  have hlen : pre.length + 1 < (pre ++ [x₀, x₁]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hle : pre.length ≤ pre.length + 1 := by omega
  rw [List.getElem?_append_left hlen, List.getElem?_append_right hle]
  have hsub : pre.length + 1 - pre.length = 1 := by omega
  simp [hsub]

theorem List.set_append_pair_snd {α : Type} (pre suf : List α) (x y y' : α) :
    (pre ++ [x, y] ++ suf).set (pre.length + 1) y' = pre ++ [x, y'] ++ suf := by
  have hlen : pre.length + 1 < (pre ++ [x, y]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h1 := List.set_append_left (pre.length + 1) y' (s := pre ++ [x, y]) (t := suf) hlen
  rw [h1]
  have hle : pre.length ≤ pre.length + 1 := by omega
  have h2 := List.set_append_right (pre.length + 1) y' (s := pre) (t := [x, y]) hle
  rw [h2]
  have hsub : pre.length + 1 - pre.length = 1 := by omega
  rw [hsub]
  simp only [List.set_cons_succ, List.set_cons_zero]

theorem List.getElem?_append_singleton_ne {α : Type} (pre suf : List α) (b : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    (pre ++ [b, b] ++ suf)[idx_l]? = (pre ++ [b] ++ suf)[idx]? := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    have hlen₁ : idx < (pre ++ [b, b]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [if_neg hlt]
    have hgt : pre.length < idx := by omega
    have hle₁ : (pre ++ [b, b]).length ≤ idx + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [b]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    have hlen_eq : idx + 1 - (pre ++ [b, b]).length = idx - (pre ++ [b]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]; omega
    rw [hlen_eq]

theorem List.set_append_singleton_ne {α : Type} (pre suf : List α) (b u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    ∃ pre' suf',
      (pre ++ [b, b] ++ suf).set idx_l u = pre' ++ [b, b] ++ suf' ∧
      (pre ++ [b] ++ suf).set idx u = pre' ++ [b] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [b, b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [if_neg hlt]
    have hgt : pre.length < idx := by omega
    have hsub₁ : idx + 1 - (pre.length + 2) = idx - pre.length - 1 := by omega
    have hsub₂ : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
    refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [b, b]).length ≤ idx + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx + 1) u (s := pre ++ [b, b]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      rw [hrew, hsub₁]
    · have hle : (pre ++ [b]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [b]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub₂]

@[inherit_doc List.set_append_singleton_ne]
alias List.set_append_dup_ne := List.set_append_singleton_ne

theorem List.any_set_eq_of_eq {α : Type} {vs : List α} {idx : Nat} {u u' : α}
    (hget : vs[idx]? = some u) (p : α → Bool) (heq : p u' = p u) :
    (vs.set idx u').any p = vs.any p := by
  induction vs generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [heq]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih hget]

theorem list_any_set_eq_of_eq {α : Type} {f : α → Bool} {L : List α} {idx : Nat} {u u' : α}
    (hget : L[idx]? = some u) (hfu : f u' = f u) :
    (L.set idx u').any f = L.any f :=
  List.any_set_eq_of_eq hget f hfu

theorem not_lookup_sym_of_borrowShr {ℓ : Loan} {σ : SymId} {τ : Ty} {vh : ValHole}
    (hl : (Val.borrowShr ℓ).lookup vh = some (.sym σ τ)) : False := by
  obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl
  cases heq

theorem Val.update_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) (w : Val) :
    v.update (Hole.ValHole.prepend δ₀ vh) w =
      match δ₀, v with
      | .fst, .pair v₀ v₁ => (v₀.update vh w).map (fun v₀' => .pair v₀' v₁)
      | .snd, .pair v₀ v₁ => (v₁.update vh w).map (fun v₁' => .pair v₀ v₁')
      | .left, .left v₀ τ₁ => (v₀.update vh w).map (fun v₀' => .left v₀' τ₁)
      | .right, .right v₀ τ₀ => (v₀.update vh w).map (fun v₀' => .right v₀' τ₀)
      | .borrowMut, .borrowMut ℓ v₀ => (v₀.update vh w).map (fun v₀' => .borrowMut ℓ v₀')
      | .loanShr, .loanShr ℓ v₀ => (v₀.update vh w).map (fun v₀' => .loanShr ℓ v₀')
      | _, _ => none := by
  induction vh generalizing w with
  | here =>
    cases δ₀ <;> cases v <;> rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, update, lookup_prepend] <;>
      cases δ₀ <;> cases v <;> simp only [lookup, Option.bind] <;>
      (try rfl) <;>
      (split <;> simp [ih])

@[inherit_doc Val.update_prepend]
alias update_prepend := Val.update_prepend

theorem Val.borrowMut_of_update_ne_borrowMut {w_l u w v_r : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w_l.lookup vh = some u)
    (hupd : w_l.update vh w = some (.borrowMut ℓ v_r))
    (hne : w ≠ .borrowMut ℓ v_r) :
    ∃ v_l vh', w_l = .borrowMut ℓ v_l ∧ vh = Hole.ValHole.prepend .borrowMut vh' ∧
      v_l.lookup vh' = some u ∧ v_l.update vh' w = some v_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp only [Val.update, Option.some.injEq] at hupd
    exact False.elim (hne hupd)
  · cases w_l <;> rw [Val.update_prepend] at hupd <;> cases δ <;> simp at hupd
    rename_i ℓ' v_l
    rcases hupd with ⟨hv_upd, rfl⟩
    rw [Val.lookup_prepend] at hlook
    exact ⟨v_l, vh', rfl, rfl, by simpa [Val.lookup] using hlook, hv_upd⟩

theorem borrowMut_eq_of_lookup_update_freshLoan
    {Ω_l Ω₁ : State} {h_m h_b : Hole} {ℓ₀ ℓ₁ : Loan} {v_m v_r : Val}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hlook_b : Ω₁.lookup h_b = some (.borrowMut ℓ₁ v_r))
    (hnotInBor : h_b.insideBorrowedValue = Bool.false) :
    h_b = h_m ∧ v_r = v_m := by
  have hlook₁_m : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  have hunary : ∀ δ, δ ≠ ValStep.borrowMut → (Val.borrowMut ℓ₁ v_m : Val).lookup (ValHole.step .here δ) = none := by
    rintro (_ | _ | _ | _ | _ | _) h <;> first | contradiction | rfl
  rcases Hole.trichotomy_of_lookup_unary hlook₁_m hunary hlook_b with ⟨vh, heq_m⟩ | ⟨vh, heq_b⟩ | hdisj
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append_here] at heq_m
      subst heq_m
      have heq_val : some (Val.borrowMut ℓ₁ v_r) = some (Val.borrowMut ℓ₁ v_m) := hlook_b.symm.trans hlook₁_m
      injection heq_val with heq_val'
      injection heq_val' with _ heq_v
      exact ⟨rfl, heq_v⟩
    · cases hlook_bl_opt : Ω_l.lookup h_b with
      | none =>
        rw [heq_m, State.lookup_append_none hlook_bl_opt] at hlook_m
        cases hlook_m
      | some w_l =>
        have hupd_app : Ω_l.update (h_b.append (Hole.ValHole.prepend δ vh')) (.borrowMut ℓ₁ v_m) = some Ω₁ := by
          rwa [← heq_m]
        obtain ⟨w_1, hw_upd, hupd_b_1⟩ := State.update_append_inv hlook_bl_opt (Hole.ValHole.prepend δ vh') hupd_app
        have hw_1_eq : w_1 = .borrowMut ℓ₁ v_r :=
          Option.some.inj ((State.lookup_of_update hupd_b_1).symm.trans hlook_b)
        subst hw_1_eq
        rw [Val.update_prepend] at hw_upd
        cases δ <;> cases w_l <;> simp at hw_upd
        rename_i ℓ' v_l
        obtain ⟨_, rfl⟩ := hw_upd
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook_bl_opt
        simp [Val.containsLoan] at hc
  · have hins := Hole.insideBorrowedValue_step_borrowMut_append h_m vh
    rw [← heq_b, hnotInBor] at hins
    cases hins
  · have hlook_bl : Ω_l.lookup h_b = some (.borrowMut ℓ₁ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj hupd_m, hlook_b]
    have hc := hfreshLoan.containsLoan_false_of_lookup hlook_bl
    simp [Val.containsLoan] at hc

theorem Val.containsLoanMut_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

theorem SharedReborrowVal.containsLoanMut_fresh {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_f.containsLoanMut ℓ = Bool.false := by
  induction hp with
  | lit => rfl
  | borrowShr => rfl
  | sym hplain => simp [Val.containsLoanMut]
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsLoanMut, iha, ihb]
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_split_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_split_fresh _ ih => simp [Val.containsLoanMut, ih]

theorem SharedReborrowVal.containsLoanMut_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_k.containsLoanMut ℓ = Bool.false := by
  induction hp with
  | lit => rfl
  | borrowShr => rfl
  | sym hplain => exact Val.containsLoanMut_of_isPlainVal hplain ℓ
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsLoanMut, iha, ihb]
  | loanShr_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_fresh _ ih => exact ih
  | loanShr_split_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_split_fresh _ ih => simp [Val.containsLoanMut, ih]

theorem Val.containsLoanShr_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanShr ℓ = Bool.false) :
    u.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [Val.containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [Val.containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [Val.containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2

theorem Val.not_containsLoanShr_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanShr ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanShr ℓ = Bool.false) :
    v'.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanShr, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanMut ℓ = Bool.false) :
    u.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp

theorem Val.not_containsLoanMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanMut ℓ = Bool.false) :
    v'.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])

theorem Val.containsBorrowMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsBorrowMut ℓ = Bool.false) :
    u.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [Val.containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [Val.containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [Val.containsBorrowMut] at hp
      cases hlook; exact hp

theorem Val.not_containsBorrowMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsBorrowMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    v'.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := Val.containsBorrowMut_false_of_lookup hbor hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsBorrowMut, hw])

theorem Val.containsLoanShr_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanShr]

theorem Val.containsLoanMut_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanMut]

theorem Val.hasNoBorrows_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.hasNoBorrows = Bool.true) (hlook : v.lookup vh = some u) :
    u.hasNoBorrows = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrows] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrows] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.hasNoBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.hasNoBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simp [Val.hasNoBorrows] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hp := ih hloan; simp [Val.hasNoBorrows] at hp; exact hp

theorem Val.hasNoBorrows_of_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasNoBorrows = Bool.true) (hw : w.hasNoBorrows = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.hasNoBorrows = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrows_of_lookup hv hpair
      simp only [Val.hasNoBorrows, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrows, Bool.and_eq_true, hw, hp.2, and_true]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrows_of_lookup hv hpair
      simp only [Val.hasNoBorrows, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrows, Bool.and_eq_true, hp.1, hw, true_and]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := Val.hasNoBorrows_of_lookup hv hbor
      cases hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      exact ih (by simp only [Val.hasNoBorrows, hw]) hupd

@[inherit_doc Val.hasNoBorrows_of_update]
alias Val.hasNoBorrows_update := Val.hasNoBorrows_of_update

theorem Val.hasNoBorrowsOrBot_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.hasNoBorrowsOrBot = Bool.true) (hlook : v.lookup vh = some u) :
    u.hasNoBorrowsOrBot = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrowsOrBot] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrowsOrBot] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.hasNoBorrowsOrBot] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.hasNoBorrowsOrBot] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simp [Val.hasNoBorrowsOrBot] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hp := ih hloan; simp [Val.hasNoBorrowsOrBot] at hp; exact hp

theorem Val.hasNoBorrowsOrBot_of_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasNoBorrowsOrBot = Bool.true) (hw : w.hasNoBorrowsOrBot = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.hasNoBorrowsOrBot = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrowsOrBot_of_lookup hv hpair
      simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true, hw, hp.2, and_true]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrowsOrBot_of_lookup hv hpair
      simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true, hp.1, hw, true_and]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrowsOrBot, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrowsOrBot, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := Val.hasNoBorrowsOrBot_of_lookup hv hbor
      cases hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      exact ih (by simp only [Val.hasNoBorrowsOrBot, hw]) hupd

@[inherit_doc Val.hasNoBorrowsOrBot_of_update]
alias Val.hasNoBorrowsOrBot_update := Val.hasNoBorrowsOrBot_of_update

theorem Val.containsBorrowMut_of_lookup_any {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsBorrowMut ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  exact Val.containsLoan_of_lookup hlook (Val.containsLoan_of_containsBorrowMut hcon)

theorem Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows {v w : Val} {vh : ValHole} {ℓ : Loan}
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hlook : v.lookup vh = some (.borrowMut ℓ w)) : False := by
  have hcon : v.containsLoan ℓ = Bool.true :=
    Val.containsLoan_of_lookup hlook (by simp [Val.containsLoan])
  rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hcon
  cases hcon

theorem Val.exists_lookup_of_containsLoanShr {v : Val} {ℓ : Loan}
    (hc : v.containsLoanShr ℓ = Bool.true) :
    ∃ vh u, v.lookup vh = some (.loanShr ℓ u) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr] at hc
  | left v τ ih =>
    obtain ⟨vh, u, hl⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .left vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | right v τ ih =>
    obtain ⟨vh, u, hl⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .right vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | borrowMut ℓ₀ v ih =>
    obtain ⟨vh, u, hl⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .borrowMut vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | loanShr ℓ₀ v ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc'
    · exact ⟨.here, v, rfl⟩
    · obtain ⟨vh, u, hl⟩ := ih hc'
      exact ⟨Hole.ValHole.prepend .loanShr vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨vh, u, hl⟩ := ih₀ hc₀
      exact ⟨Hole.ValHole.prepend .fst vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
    · obtain ⟨vh, u, hl⟩ := ih₁ hc₁
      exact ⟨Hole.ValHole.prepend .snd vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩

@[inherit_doc Val.exists_lookup_of_containsLoanShr]
alias Val.exists_lookup_loanShr_of_containsLoanShr := Val.exists_lookup_of_containsLoanShr

theorem Hole.insideSharedValue_of_append {h : Hole} {vh : ValHole} (h_in : h.insideSharedValue = Bool.true) :
    (h.append vh).insideSharedValue = Bool.true := by
  induction vh with
  | here => exact h_in
  | step vh' δ ih =>
    cases δ <;> simp [Hole.append, Hole.insideSharedValue, ih]

theorem Hole.Disjoint.step_right {h₁ h₂ : Hole} (δ : ValStep) (hd : h₁.Disjoint h₂) :
    h₁.Disjoint (Hole.step h₂ δ) := by
  refine ⟨?_, not_step_isPrefixOf_of_disjoint δ hd.symm⟩
  intro hp
  rcases hp with rfl | hp'
  · exact hd.2 (Or.inr (Hole.isPrefixOf_refl h₂))
  · exact hd.1 hp'

theorem Hole.Disjoint.step_left {h₁ h₂ : Hole} (δ : ValStep) (hd : h₁.Disjoint h₂) :
    (Hole.step h₁ δ).Disjoint h₂ :=
  (Hole.Disjoint.step_right δ hd.symm).symm

/-- Extract the region abstraction ID of a `HoleRoot` (`none` for environment identifiers). -/
def HoleRoot.absId? : HoleRoot → Option AbsId
  | .id _ => none
  | .abs absId _ => some absId

theorem Hole.absId?_eq_root_absId? (h : Hole) :
    h.absId? = h.root.absId? := by
  induction h with
  | id _ | abs _ _ => rfl
  | step _ _ ih => exact ih

theorem Hole.root_absId?_ne_of_lookup_removeAbs {Ω : State} {h : Hole} {w : Val} {absId : AbsId}
    (hl : (Ω.removeAbs absId).lookup h = some w) :
    h.root.absId? ≠ some absId := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs a idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rw [h_eq, Hole.ofRoot] at hl
    cases hlook₀ : (Ω.removeAbs a).lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hl; cases hl
    | some w₀ =>
      simp only [State.lookup, State.findAbs?_removeAbs_self] at hlook₀
      cases hlook₀

theorem State.set_comm_of_ne (Ω : State) {id₁ id₂ : Ident} (hne : id₁ ≠ id₂) (v₁ v₂ : Val) :
    (Ω.set id₁ v₁).set id₂ v₂ = (Ω.set id₂ v₂).set id₁ v₁ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    by_cases h₁ : id' = id₁
    · subst h₁
      have h₂ : id' ≠ id₂ := hne
      simp [h₂]
    · by_cases h₂ : id' = id₂
      · subst h₂; simp [h₁]
      · simp [h₁, h₂]
  · rfl

theorem State.FreshSym.set_eq_of_containsSym_eq {Ω : State} {id : Ident} {w₁ w₂ : Val} {σ : SymId}
    (hsym : ∀ σ', w₂.containsSym σ' = w₁.containsSym σ')
    (hf : (Ω.set id w₁).FreshSym σ) :
    (Ω.set id w₂).FreshSym σ := by
  rintro (⟨id', z, hget, hcon⟩ | hA)
  · by_cases heq : id' = id
    · subst heq
      rw [State.set_self] at hget
      injection hget with hz; subst hz
      rw [hsym] at hcon
      exact hf (Or.inl ⟨id', w₁, State.set_self _ _ _, hcon⟩)
    · rw [State.set_ne _ _ heq] at hget
      exact hf (Or.inl ⟨id', z, by rw [State.set_ne _ _ heq, hget], hcon⟩)
  · exact hf (Or.inr hA)

theorem State.FreshLoan.containsLoan_false_of_mem_abs {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hf : Ω.FreshLoan ℓ) (hA : A ∈ Ω.abs) {w : Val} (hw : w ∈ A.vals) :
    w.containsLoan ℓ = Bool.false := by
  cases hc : w.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hf (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)

@[inherit_doc State.FreshLoan.containsLoan_false_of_mem_abs]
alias State.FreshLoan.containsLoan_false_of_mem_abs' := State.FreshLoan.containsLoan_false_of_mem_abs

theorem State.containsLoanShr_set {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hls : Ω.containsLoanShr ℓ) (hnone : Ω id = none) :
    (Ω.set id v).containsLoanShr ℓ := by
  rcases hls with ⟨id', w, hlook, hc⟩ | ⟨A, hA, hc⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hlook], hc⟩
  · exact Or.inr ⟨A, hA, hc⟩

theorem State.containsLoanShr_set_of_none {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = Option.none) (hc : Ω.containsLoanShr ℓ) :
    (Ω.set id w).containsLoanShr ℓ := State.containsLoanShr_set hc hnone

theorem Val.containsLoanShr_false_of_lookup_not_containsLoanShr {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanShr ℓ) :
    v.containsLoanShr ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanShr, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanShr]

theorem State.not_containsLoanShr_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanShr ℓ)
    (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanShr, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup_not_containsLoanMut {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanMut ℓ) :
    v.containsLoanMut ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanMut, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanMut]

theorem State.not_containsLoanMut_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanMut ℓ)
    (hw : w.containsLoanMut ℓ = Bool.false) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanMut, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hborrow hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hloan hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw

theorem Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowMut ℓ) :
    v.containsBorrowMut ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowMut]

theorem State.not_containsBorrowMut_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsBorrowMut ℓ)
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hborrow hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hloan hno
      simp only [Val.containsBorrowMut] at hp
      exact ih hupd hw

theorem not_contains_of_update_bot {Ω Ω' : State} {h : Hole} {ℓ : Loan}
    (hupd : Ω.update h .bot = some Ω')
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_any hupd hno.1 rfl,
          State.not_containsLoanMut_of_update_any hupd hno.2.1 rfl,
          State.not_containsBorrowMut_of_update_any hupd hno.2.2 rfl⟩

theorem not_contains_of_update_canEndMutBor {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hvalid : w.canEndMutBor = Bool.true)
    (hno_bm : w.containsBorrowMut ℓ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_any hupd hno.1 (Val.containsLoanShr_of_canEndMutBor hvalid ℓ),
          State.not_containsLoanMut_of_update_any hupd hno.2.1 (Val.containsLoanMut_of_canEndMutBor hvalid ℓ),
          State.not_containsBorrowMut_of_update_any hupd hno.2.2 hno_bm⟩

theorem RewriteBorrowShr.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ _ hupd _ ih =>
    exact State.not_containsLoanMut_of_update_any hupd ih rfl

theorem RewriteBorrowShrRes.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact State.not_containsLoanMut_of_update_any hupd ih rfl

theorem ne_of_lookup_loanMut_of_not_containsLoanMut {ℓ ℓ' : Loan} {Ω : State} {h : Hole} {τ : Ty}
    (hlook : Ω.lookup h = some (.loanMut ℓ τ)) (_huniq : h.UniqueAbsIn Ω)
    (hno : ¬ Ω.containsLoanMut ℓ') : ℓ ≠ ℓ' := by
  rintro rfl
  have hf := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hlook hno
  simp [Val.containsLoanMut] at hf

theorem State.freshAbsId_of_update {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id _ => simp [State.update] at hupd; subst hupd; exact hfresh
  | abs a idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    rintro ⟨B', hB', hId⟩
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    have hId' : B.absId = absId := by split at hId <;> exact hId
    exact hfresh ⟨B, hB, hId'⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd

theorem RewriteBorrowShr.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShr.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

theorem RewriteBorrowShrRes.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShrRes.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

theorem State.updateAbsVals_pushAbs_ne (Ω : State) (A : RegionAbs) (a : AbsId) (vals' : List Val)
    (hne : a ≠ A.absId) :
    (Ω.pushAbs A).updateAbsVals a vals' = (Ω.updateAbsVals a vals').pushAbs A := by
  simp only [State.updateAbsVals, State.pushAbs]
  congr 1
  simp only [List.map_append, List.map_singleton]
  have : (A.absId == a) = Bool.false := beq_false_of_ne hne.symm
  simp [this]

theorem State.updateAbsVals_pushAbs_self {Ω : State} (A : RegionAbs) (vals' : List Val)
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).updateAbsVals A.absId vals' = Ω.pushAbs { A with vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.updateAbsVals, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, State.mk.injEq, true_and, List.append_cancel_right_eq]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, List.mem_cons_self, hEq⟩)
      have hfresh' : (State.mk env Bs).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, List.mem_cons_of_mem B hC, hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

@[inherit_doc State.updateAbsVals_pushAbs_self]
alias State.updateAbsVals_pushAbs_self_local := State.updateAbsVals_pushAbs_self

theorem State.mem_abs_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) : A ∈ Ω.abs ∧ A.absId = absId := by
  simp only [State.findAbs?] at hA
  exact ⟨List.mem_of_find?_eq_some hA,
    eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hA)⟩

theorem State.findAbs?_pushAbs_ne (Ω : State) {A : RegionAbs} {absId : AbsId}
    (hne : absId ≠ A.absId) :
    (Ω.pushAbs A).findAbs? absId = Ω.findAbs? absId := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.findAbs?]
    induction abs with
    | nil =>
      have hfalse : (A.absId == absId) = Bool.false := beq_false_of_ne hne.symm
      simp [hfalse]
    | cons B Bs ih =>
      simp only [List.cons_append, List.find?_cons]
      split <;> simp [ih]

theorem State.lookup_pushAbs_of_absId?_ne {Ω : State} {A : RegionAbs} {h : Hole}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs a idx =>
    have hne_a : a ≠ A.absId := fun e => hne (congrArg some e)
    simp only [State.lookup, State.findAbs?_pushAbs_ne Ω hne_a]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, ih hne]

theorem State.update_pushAbs_of_absId?_ne (Ω : State) (A : RegionAbs) {h : Hole} (w : Val)
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs a idx =>
    have hne_a : a ≠ A.absId := fun e => hne (congrArg some e)
    simp only [State.update]
    rw [State.findAbs?_pushAbs_ne Ω hne_a]
    cases Ω.findAbs? a with
    | none => rfl
    | some B =>
      dsimp only [Option.map]
      split
      · rw [State.updateAbsVals_pushAbs_ne Ω A a _ hne_a]
      · rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_absId?_ne (Ω := Ω) (A := A) (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

theorem State.uniqueAbsAt_of_pushAbs {Ω : State} {A : RegionAbs} {a : AbsId}
    (h : (Ω.pushAbs A).UniqueAbsAt a) : Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbs] at h ⊢
  rw [List.countP_append] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem Hole.uniqueAbsIn_of_pushAbs {Ω : State} {A : RegionAbs} {h : Hole}
    (huniq : h.UniqueAbsIn (Ω.pushAbs A)) : h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases heq : h.absId? with
  | none => trivial
  | some a =>
    rw [heq] at huniq
    exact State.uniqueAbsAt_of_pushAbs huniq

theorem State.findAbs?_pushAbsList_mem_or_old {Ω : State} {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbsList As).findAbs? absId = some A) :
    A ∈ As ∨ Ω.findAbs? absId = some A := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append] at hfind
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some A' =>
    rw [h] at hfind
    injection hfind with hEq
    subst hEq
    exact Or.inr h
  | none =>
    rw [h] at hfind
    exact Or.inl (List.mem_of_find?_eq_some hfind)

theorem State.findAbs?_pushAbs_eq_or_old {Ω : State} {A₀ : RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbs A₀).findAbs? absId = some A) :
    A = A₀ ∨ Ω.findAbs? absId = some A := by
  rcases State.findAbs?_pushAbsList_mem_or_old (As := [A₀]) hfind with hmem | hold
  · exact Or.inl (List.mem_singleton.mp hmem)
  · exact Or.inr hold

theorem State.decompose_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) :
    (∃ id v₀ vh, h = (Hole.id id).append vh ∧ Ω id = some v₀ ∧ v₀.lookup vh = some u) ∨
    (∃ absId idx A v₀ vh, h = (Hole.abs absId idx).append vh ∧
      Ω.findAbs? absId = some A ∧ A.vals[idx]? = some v₀ ∧ v₀.lookup vh = some u) := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
  have hsub : v₀.lookup vh = some u := by
    rw [← State.lookup_append hv₀ vh, ← h_eq, hlook]
  cases hr : h.root with
  | id id =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    exact Or.inl ⟨id, v₀, vh, h_eq, hv₀, hsub⟩
  | abs absId idx =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    simp only [State.lookup] at hv₀
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hv₀
    | some A =>
      simp only [hA] at hv₀
      exact Or.inr ⟨absId, idx, A, v₀, vh, h_eq, hA, hv₀, hsub⟩

theorem lookup_loanMut_pushAbs_ne {Ω : State} {A : RegionAbs} {h : Hole} {ℓ : Loan} {τ : Ty}
    (hlook : (Ω.pushAbs A).lookup h = some (.loanMut ℓ τ))
    (hfreshA : Ω.FreshAbsId A.absId)
    (hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false) :
    h.absId? ≠ some A.absId := by
  intro heq
  rcases State.decompose_lookup hlook with
    ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId', idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq
    cases heq
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hold
    · have hno := hnoA idx v₀ hget
      have hcon := Val.containsLoanMut_false_of_lookup hsub hno
      simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
      cases hcon
    · have ⟨hmem, hid⟩ := State.mem_abs_of_findAbs? hold
      exact hfreshA ⟨A', hmem, hid⟩

theorem State.findAbs?_pushAbsList_of_ne {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hne : ∀ B ∈ As, absId ≠ B.absId) :
    (Ω.pushAbsList As).findAbs? absId = Ω.findAbs? absId := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append]
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some A => rfl
  | none =>
    simp only [Option.none_or]
    rw [List.find?_eq_none]
    intro B hB hEq
    exact hne B hB (eq_of_beq hEq).symm

theorem State.updateAbsVals_pushAbsList_of_ne {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hne : ∀ B ∈ As, absId ≠ B.absId) (vals' : List Val) :
    (Ω.pushAbsList As).updateAbsVals absId vals' = (Ω.updateAbsVals absId vals').pushAbsList As := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals, State.pushAbsList, List.map_append]
    congr 1
    have hmap : As.map (fun A => if A.absId == absId then { A with vals := vals' } else A) = As := by
      induction As with
      | nil => rfl
      | cons B Bs ih =>
        have hne_B : (B.absId == absId) = false := beq_false_of_ne (fun h => hne B (List.mem_cons.mpr (Or.inl rfl)) h.symm)
        simp only [List.map_cons, hne_B, List.cons.injEq]
        exact ⟨rfl, ih (fun C hC => hne C (List.mem_cons_of_mem _ hC))⟩
    rw [hmap]

theorem State.lookup_pushAbsList_of_ne_absId {Ω : State} {As : List RegionAbs} {h : Hole}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs absId idx =>
    have hne_id : ∀ B ∈ As, absId ≠ B.absId := fun B hB e => hne B hB (congrArg some e)
    simp only [State.lookup, State.findAbs?_pushAbsList_of_ne hne_id]
  | step h' δ ih =>
    have hne' : ∀ B ∈ As, h'.absId? ≠ some B.absId := fun B hB => hne B hB
    cases δ <;> simp only [State.lookup, ih hne']

theorem State.update_pushAbsList_of_ne_absId {Ω : State} {As : List RegionAbs} {h : Hole} {w : Val}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing w with
  | id _ => rfl
  | abs absId idx =>
    have hne_id : ∀ B ∈ As, absId ≠ B.absId := fun B hB e => hne B hB (congrArg some e)
    simp only [State.update, State.findAbs?_pushAbsList_of_ne hne_id]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      by_cases hidx : idx < A.vals.length
      · simp only [if_pos hidx, Option.map_some, State.updateAbsVals_pushAbsList_of_ne hne_id]
      · simp only [if_neg hidx, Option.map_none]
  | step h' δ ih =>
    have hne' : ∀ B ∈ As, h'.absId? ≠ some B.absId := fun B hB => hne B hB
    have hlook := State.lookup_pushAbsList_of_ne_absId (Ω := Ω) (As := As) (h := h') hne'
    cases δ <;> simp only [State.update, hlook]
    all_goals split <;> simp [ih hne']

theorem State.uniqueAbsAt_pushAbsList_of_ne {Ω : State} {As : List RegionAbs}
    {a : AbsId} (hne : ∀ B ∈ As, a ≠ B.absId) :
    (Ω.pushAbsList As).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbsList, List.countP_append]
  have hzero : As.countP (fun B => B.absId == a) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [Bool.not_eq_true]
    exact beq_false_of_ne (fun h => hne B hB h.symm)
  rw [hzero, Nat.add_zero]

theorem State.UniqueAbsAt.eq_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
  simp only [State.UniqueAbsAt, State.findAbs?] at huniq hf
  generalize Ω.abs = As at huniq hf
  induction As with
  | nil => simp at hf
  | cons C As ih =>
    simp only [List.find?] at hf
    cases hc : C.absId == absId
    · rw [hc] at hf
      have huniq' : As.countP (fun B => B.absId == absId) ≤ 1 := by
        simpa [List.countP_cons, hc] using huniq
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rw [hc] at hBeq; cases hBeq
      · exact ih huniq' hf B hB_tl hBeq
    · rw [hc] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hzero : As.countP (fun B => B.absId == absId) = 0 := by
        simp only [List.countP_cons, hc, ↓reduceIte] at huniq; omega
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · exfalso
        have hnone := List.countP_eq_zero.mp hzero B hB_tl
        exact hnone hBeq

theorem eq_of_findAbs?_local {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, B.absId = absId → B = A :=
  fun B hB hEq => State.UniqueAbsAt.eq_of_findAbs? huniq hf B hB (beq_iff_eq.mpr hEq)

alias uniqueAbsAt_eq_of_findAbs := eq_of_findAbs?_local

theorem eq_of_findAbs?_of_uniqueAbsAt {Ω : State} {a : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? a = some A) (huniq : Ω.UniqueAbsAt a)
    (hB : B ∈ Ω.abs) (hEq : B.absId = a) : B = A :=
  eq_of_findAbs?_local huniq hfind B hB hEq

theorem State.updateAbsVals_self_of_findAbs? {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.updateAbsVals A.absId A.vals = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals]
    have hBeq := State.UniqueAbsAt.eq_of_findAbs? huniq hA
    generalize Ω.abs = As at hBeq
    induction As with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.cons.injEq]
      have hB_mem : B ∈ B :: Bs := by simp
      have ih' := ih (fun C hC => hBeq C (List.mem_cons_of_mem _ hC))
      refine ⟨?_, ih'⟩
      cases hc : B.absId == A.absId
      · rfl
      · have hB_eq : B = A := hBeq B hB_mem hc
        rw [hB_eq]
        simp

theorem State.lookup_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val}
    (hlook : (Ω.updateAbsVals A.absId L).lookup h = some w) :
    (Ω.updateAbsVals A.absId (L ++ [v])).lookup h = some w := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup, State.updateAbsVals] at hlook ⊢
    exact hlook
  | abs absId' idx =>
    simp only [State.lookup] at hlook ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hlook
      rw [hfind_Lv]
      dsimp only at hlook ⊢
      have hlen : idx < L.length := (List.getElem?_eq_some_iff.mp hlook).1
      have hget : (L ++ [v])[idx]? = L[idx]? := List.getElem?_append_left hlen
      rw [hget, hlook]
    · rw [State.findAbs?_updateAbsVals_ne _ heq] at hlook ⊢
      exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      have ih' := ih hleft
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      have ih' := ih hright
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      have ih' := ih hbor
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      have ih' := ih hloan
      rw [ih']

theorem State.update_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val} {Ω'_r : State}
    (hupd : (Ω.updateAbsVals A.absId L).update h w = some Ω'_r) :
    ∃ A' : RegionAbs, Ω'_r.findAbs? A.absId = some A' ∧
      (Ω.updateAbsVals A.absId (L ++ [v])).update h w =
        some (Ω'_r.updateAbsVals A.absId (A'.vals ++ [v])) := by
  induction h generalizing w Ω'_r with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    have hfind := State.findAbs?_updateAbsVals_self hA L
    refine ⟨{ A with vals := L }, hfind, ?_⟩
    simp only [State.update, State.set_updateAbsVals, Option.some.injEq]
    rw [State.updateAbsVals_updateAbsVals]
  | abs absId' idx =>
    simp only [State.update] at hupd ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hupd
      rw [hfind_Lv]
      dsimp only at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlen
      injection hupd with heq_r
      subst heq_r
      have hlen_v : idx < (L ++ [v]).length := Nat.lt_trans hlen (by simp)
      simp only [hlen_v, ↓reduceIte, Option.some.injEq]
      have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals A.absId (L.set idx w)).findAbs? A.absId = some { A with vals := L.set idx w } := by
        rw [State.updateAbsVals_updateAbsVals]
        exact State.findAbs?_updateAbsVals_self hA (L.set idx w)
      refine ⟨{ A with vals := L.set idx w }, hfind_upd, ?_⟩
      dsimp only
      rw [List.set_append_left idx w hlen, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
    · have hfind_ne := State.findAbs?_updateAbsVals_ne Ω heq L
      have hfind_ne_v := State.findAbs?_updateAbsVals_ne Ω heq (L ++ [v])
      rw [hfind_ne] at hupd
      rw [hfind_ne_v]
      cases hfind : Ω.findAbs? absId' with
      | none => rw [hfind] at hupd; contradiction
      | some B =>
        rw [hfind] at hupd
        dsimp only at hupd ⊢
        split at hupd <;> try contradiction
        rename_i hlen
        injection hupd with heq_r
        subst heq_r
        simp only [hlen, ↓reduceIte, Option.some.injEq]
        have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals absId' (B.vals.set idx w)).findAbs? A.absId = some { A with vals := L } := by
          rw [State.findAbs?_updateAbsVals_ne (Ω.updateAbsVals A.absId L) (Ne.symm heq) (B.vals.set idx w), State.findAbs?_updateAbsVals_self hA L]
        refine ⟨{ A with vals := L }, hfind_upd, ?_⟩
        have hcomm := State.updateAbsVals_comm Ω (Ne.symm heq) (L ++ [v]) (B.vals.set idx w)
        rw [hcomm]
        have hcomm_r := State.updateAbsVals_comm Ω (Ne.symm heq) L (B.vals.set idx w)
        dsimp only
        rw [hcomm_r, State.updateAbsVals_updateAbsVals]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    all_goals
      cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        first | rename_i v₁ v₂ | rename_i v₁ τ | rename_i ℓ v₁
        exact ih hupd

theorem State.lookup_updateAbsVals_ne_absId {Ω : State} {absId : AbsId} {vals' : List Val}
    {h : Hole} (hne : h.absId? ≠ some absId) :
    (Ω.updateAbsVals absId vals').lookup h = Ω.lookup h := by
  induction h with
  | id i => rfl
  | abs absId' idx =>
    simp only [State.lookup, Hole.absId?] at hne ⊢
    have hne' : absId' ≠ absId := fun heq => hne (congrArg some heq)
    rw [State.findAbs?_updateAbsVals_ne Ω hne']
  | step h₀ δ ih =>
    have hne₀ : h₀.absId? ≠ some absId := hne
    cases δ <;> simp only [State.lookup, ih hne₀]

theorem State.update_updateAbsVals_ne_absId {Ω Ω' : State} {absId : AbsId} {vals' : List Val}
    {h : Hole} {w : Val} (hne : h.absId? ≠ some absId) (hupd : Ω.update h w = some Ω') :
    (Ω.updateAbsVals absId vals').update h w = some (Ω'.updateAbsVals absId vals') := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId' idx =>
    simp only [Hole.absId?] at hne
    have hne' : absId' ≠ absId := fun heq => hne (congrArg some heq)
    simp only [State.update] at hupd ⊢
    rw [State.findAbs?_updateAbsVals_ne Ω hne']
    split at hupd <;> try contradiction
    rename_i A hfind
    split at hupd <;> try contradiction
    rename_i hlen
    injection hupd with heq; subst heq
    simp only [hlen, ↓reduceIte, Option.some.injEq]
    exact State.updateAbsVals_comm Ω (Ne.symm hne') vals' (A.vals.set idx w)
  | step h₀ δ ih =>
    have hne₀ : h₀.absId? ≠ some absId := hne
    have hlook_eq := State.lookup_updateAbsVals_ne_absId (Ω := Ω) (absId := absId) (vals' := vals') hne₀
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    all_goals split at hupd <;> try contradiction
    all_goals rename_i heq_look; exact ih hne₀ hupd

theorem RegionAbs.map_set_vals_eq_self {As : List RegionAbs} {absId : AbsId} {vals' : List Val}
    (hnotMem : absId ∉ As.map RegionAbs.absId) :
    As.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem ⊢
    have hne : (A.absId == absId) = Bool.false := beq_false_of_ne (Ne.symm hnotMem.1)
    rw [hne, ih hnotMem.2]
    rfl

theorem map_updateAbs_eq_self {As : List RegionAbs} {a : AbsId} (vals' : List Val)
    (hne : ∀ C ∈ As, C.absId ≠ a) :
    As.map (fun C => if C.absId == a then { C with vals := vals' } else C) = As :=
  RegionAbs.map_set_vals_eq_self (fun hm => let ⟨C, hC, hEq⟩ := List.mem_map.mp hm; hne C hC hEq)

theorem RegionAbs.map_absId_set_vals (As : List RegionAbs) (absId : AbsId) (vals' : List Val) :
    (As.map (fun C => if C.absId == absId then { C with vals := vals' } else C)).map RegionAbs.absId =
      As.map RegionAbs.absId := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, ih]
    split <;> rfl

alias map_updateAbs_absId := RegionAbs.map_absId_set_vals

theorem RegionAbs.flatMap_vals_getElem?_set {As : List RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup)
    {idx : Nat} {u : Val} (hget : (As.flatMap RegionAbs.vals)[idx]? = some u) (u' : Val) :
    ∃ B ∈ As, ∃ j, B.vals[j]? = some u ∧
      (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set j u' } else C)).flatMap RegionAbs.vals =
        (As.flatMap RegionAbs.vals).set idx u' := by
  induction As generalizing idx with
  | nil => simp at hget
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.flatMap_cons] at hget ⊢
    by_cases hlt : idx < A.vals.length
    · refine ⟨A, List.mem_cons_self .., idx, ?_, ?_⟩
      · rwa [List.getElem?_append_left hlt] at hget
      · simp only [List.map_cons, beq_self_eq_true, ↓reduceIte,
          RegionAbs.map_set_vals_eq_self hnodup.1, List.flatMap_cons]
        exact (List.set_append_left idx u' (s := A.vals) (t := As.flatMap RegionAbs.vals) hlt).symm
    · have hle : A.vals.length ≤ idx := by omega
      rw [List.getElem?_append_right hle] at hget
      obtain ⟨B, hB_mem, j, hBj, hset_tl⟩ := ih hnodup.2 hget
      have hne_AB : (A.absId == B.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup.1 (hEq ▸ List.mem_map_of_mem hB_mem))
      refine ⟨B, List.mem_cons_of_mem _ hB_mem, j, hBj, ?_⟩
      simp only [List.map_cons, hne_AB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, hset_tl]
      exact (List.set_append_right idx u' (s := A.vals) (t := As.flatMap RegionAbs.vals) hle).symm

theorem flatMap_vals_getElem?_set_of_nodup {As : List RegionAbs} {idx : Nat} {w : Val}
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hget : (As.flatMap RegionAbs.vals)[idx]? = some w) (w' : Val) :
    ∃ B ∈ As, ∃ idx_B, B.vals[idx_B]? = some w ∧
      (As.flatMap RegionAbs.vals).set idx w' =
        (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx_B w' } else C)).flatMap
          RegionAbs.vals := by
  obtain ⟨B, hB, idx_B, hgetB, hset⟩ := RegionAbs.flatMap_vals_getElem?_set hnodup hget w'
  exact ⟨B, hB, idx_B, hgetB, hset.symm⟩

theorem State.findAbs?_pushAbsList_of_mem {Ω : State} {As : List RegionAbs} {B : RegionAbs}
    (hfresh : Ω.FreshAbsId B.absId) (hnodup : (As.map RegionAbs.absId).Nodup) (hB : B ∈ As) :
    (Ω.pushAbsList As).findAbs? B.absId = some B := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append]
  have hnone : Ω.abs.find? (fun C => C.absId == B.absId) = none :=
    List.find?_eq_none.mpr fun C hC hEq => hfresh ⟨C, hC, eq_of_beq hEq⟩
  rw [hnone, Option.none_or]
  induction As with
  | nil => nomatch hB
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hB with rfl | hB_tl
    · simp [List.find?]
    · have hne : (A.absId == B.absId) = Bool.false :=
        beq_false_of_ne fun e => hnodup.1 (e ▸ List.mem_map_of_mem hB_tl)
      simp [List.find?, hne, ih hnodup.2 hB_tl]

theorem findAbs?_pushAbsList_of_mem {Ω : State} {As : List RegionAbs} {B : RegionAbs}
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hB : B ∈ As) :
    (Ω.pushAbsList As).findAbs? B.absId = some B :=
  State.findAbs?_pushAbsList_of_mem (hfresh B hB) hnodup hB

theorem State.updateAbsVals_pushAbsList_of_fresh {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) (vals' : List Val) :
    (Ω.pushAbsList As).updateAbsVals absId vals' =
      Ω.pushAbsList (As.map (fun C => if C.absId == absId then { C with vals := vals' } else C)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals, State.pushAbsList, List.map_append]
    congr 1
    exact RegionAbs.map_set_vals_eq_self fun hm =>
      let ⟨C, hC, hid⟩ := List.mem_map.mp hm
      hfresh ⟨C, hC, hid⟩

theorem updateAbsVals_pushAbsList_of_fresh {Ω : State} (As : List RegionAbs) {a : AbsId}
    (vals' : List Val) (hfresh : Ω.FreshAbsId a) :
    (Ω.pushAbsList As).updateAbsVals a vals' =
      Ω.pushAbsList (As.map (fun C => if C.absId == a then { C with vals := vals' } else C)) :=
  State.updateAbsVals_pushAbsList_of_fresh hfresh vals'

alias root_absId?_ne_of_lookup_removeAbs := Hole.root_absId?_ne_of_lookup_removeAbs

alias RewriteBorrowShr.freshAbsId := RewriteBorrowShr.preserves_freshAbsId

alias RewriteBorrowShrRes.freshAbsId := RewriteBorrowShrRes.preserves_freshAbsId

theorem ReleaseAbsVals.snoc_sharedBorrow {Ω Ω' : State} {vs : List Val} {ℓ : Loan} {u : Unnamed}
    (hrel : ReleaseAbsVals Ω vs Ω') (hfresh : Ω' (.unnamed u) = Option.none) :
    ReleaseAbsVals Ω (vs ++ [.borrowShr ℓ]) (Ω'.set (.unnamed u) (.borrowShr ℓ)) := by
  induction hrel with
  | nil _ => exact .sharedBorrow hfresh (.nil _)
  | plain hp _ ih => exact .plain hp (ih hfresh)
  | sharedBorrow hf _ ih => exact .sharedBorrow hf (ih hfresh)
  | mutBorrow hfa hfs _ hsize hty hv' ih => exact .mutBorrow hfa hfs (ih hfresh) hsize hty hv'

alias ReleaseAbsVals.snoc_sharedBorrow_local := ReleaseAbsVals.snoc_sharedBorrow

theorem Val.containsLoanMut_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanMut]

theorem ReleaseAbsVals.containsLoanMut_false {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) (ℓ : Loan) :
    w.containsLoanMut ℓ = Bool.false := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Val.containsLoanMut_false_of_hasNoLoansOrBorrows hp ℓ
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rfl
    · exact ih hw'
  | mutBorrow _ _ _ _ _ hv' ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Val.containsLoanMut_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    · exact ih hw'

alias ReleaseAbsVals.containsLoanMut_false_of_mem := ReleaseAbsVals.containsLoanMut_false

theorem ReleaseAbsVals.not_lookup_loanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) {vh : ValHole} {ℓ : Loan} {v : Val}
    (hlook : w.lookup vh = some (.loanShr ℓ v)) : False := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
    · exact ih hw'
  | mutBorrow _ _ _ _ _ hp ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp [Val.lookup] at hlook
        have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
        rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
          (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon
    · exact ih hw'

theorem Hole.root_absId?_ne_some_of_lookup_loanShr
    {Ω : State} {a : AbsId} {A : RegionAbs} {h : Hole} {ℓ : Loan} {v : Val} {Ω' : State}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hA : Ω.findAbs? a = some A)
    (hrel : ReleaseAbsVals (Ω.removeAbs a) A.vals Ω') :
    h.root.absId? ≠ some a := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact hrel.not_lookup_loanShr (List.mem_of_getElem? hlook₀) hlook

alias Hole.root_absId?_ne_some_of_lookup_loanShr' := Hole.root_absId?_ne_some_of_lookup_loanShr

theorem disjoint_loan_bor_of_endMutBorrow
    {Ω : State} {h_l h_b : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω.lookup h_l = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_b = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_l.Disjoint h_b := by
  have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom hbor with ⟨vh, rfl⟩ | hdisj
  · exfalso
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
    · have hln := hloan
      rw [State.lookup_append hbor, Val.lookup_prepend] at hln
      cases δ <;> try (simp [Val.lookup] at hln)
      have hv_look : v.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
      have hc := Val.canEndMutBor_of_lookup hvalid hv_look
      simp [Val.canEndMutBor] at hc
  · exact hdisj

end LeanDev.LLBCSharp
