import LeanDev.LLBCSharp.Reborrow.PathLift

namespace LeanDev.LLBCSharp

/-!
# Borrow-Rewrite Relation & Shared Resolution-Lifting Helpers

Deduplicates `Val.BorrowRewrite`, `RewriteBorrowShr*.lookup_borrowRewrite*`,
and the shared loan-origin uniqueness / place-resolution lifting lemmas across
`ReborrowLoanInsideHelpers`, `ReborrowSBInsideHelpers`, and `ReborrowInsideStepHelpers`.
-/

inductive Val.BorrowRewrite : Val → Val → Prop where
  | lit (l : Lit) : Val.BorrowRewrite (.lit l) (.lit l)
  | borrowShr (ℓ₁ ℓ₂ : Loan) (τ : Ty) : Val.BorrowRewrite (.borrowShr ℓ₁ τ) (.borrowShr ℓ₂ τ)
  | borrowRes (ℓ₁ ℓ₂ : Loan) (τ : Ty) : Val.BorrowRewrite (.borrowRes ℓ₁ τ) (.borrowRes ℓ₂ τ)
  | sym (σ : SymId) (τ : Ty) : Val.BorrowRewrite (.sym σ τ) (.sym σ τ)
  | bot (τ : Ty) : Val.BorrowRewrite (.bot τ) (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) : Val.BorrowRewrite (.loanMut ℓ τ) (.loanMut ℓ τ)
  | ignored (τ : Ty) : Val.BorrowRewrite (.ignored τ) (.ignored τ)
  | left (τ : Ty) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.left v₁ τ) (.left v₂ τ)
  | right (τ : Ty) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.right v₁ τ) (.right v₂ τ)
  | pair {a₁ b₁ a₂ b₂ : Val} :
      Val.BorrowRewrite a₁ a₂ → Val.BorrowRewrite b₁ b₂ →
      Val.BorrowRewrite (.pair a₁ b₁) (.pair a₂ b₂)
  | borrowMut (ℓ : Loan) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr (ℓ : Loan) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.loanShr ℓ v₁) (.loanShr ℓ v₂)

theorem Val.BorrowRewrite.refl (v : Val) : Val.BorrowRewrite v v := by
  induction v with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr ℓ ℓ τ
  | borrowRes ℓ τ => exact .borrowRes ℓ ℓ τ
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | left _ τ ih => exact .left τ ih
  | right _ τ ih => exact .right τ ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

theorem Val.BorrowRewrite.symm {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    Val.BorrowRewrite v₂ v₁ := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ₁ ℓ₂ τ => exact .borrowShr ℓ₂ ℓ₁ τ
  | borrowRes ℓ₁ ℓ₂ τ => exact .borrowRes ℓ₂ ℓ₁ τ
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

theorem Val.BorrowRewrite.trans {v₁ v₂ v₃ : Val}
    (h₁ : Val.BorrowRewrite v₁ v₂) (h₂ : Val.BorrowRewrite v₂ v₃) :
    Val.BorrowRewrite v₁ v₃ := by
  induction h₁ generalizing v₃ with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => exact h₂
  | borrowShr ℓ₁ _ τ =>
    cases h₂ with
    | borrowShr _ ℓ₃ _ => exact .borrowShr ℓ₁ ℓ₃ τ
  | borrowRes ℓ₁ _ τ =>
    cases h₂ with
    | borrowRes _ ℓ₃ _ => exact .borrowRes ℓ₁ ℓ₃ τ
  | left τ _ ih =>
    cases h₂ with
    | left _ h₂' => exact .left τ (ih h₂')
  | right τ _ ih =>
    cases h₂ with
    | right _ h₂' => exact .right τ (ih h₂')
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair h₂a h₂b => exact .pair (ih₁ h₂a) (ih₂ h₂b)
  | borrowMut ℓ _ ih =>
    cases h₂ with
    | borrowMut _ h₂' => exact .borrowMut ℓ (ih h₂')
  | loanShr ℓ _ ih =>
    cases h₂ with
    | loanShr _ h₂' => exact .loanShr ℓ (ih h₂')

theorem Val.BorrowRewrite.sizeof_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.sizeof = v₂.sizeof := by
  induction h with
  | lit _ | borrowShr _ _ _ | borrowRes _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.sizeof, ih]
  | pair _ _ ih₁ ih₂ =>
    simp [Val.sizeof, ih₁, ih₂]

theorem Val.BorrowRewrite.ty_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.ty = v₂.ty := by
  induction h with
  | lit _ | borrowShr _ _ _ | borrowRes _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.ty, ih]
  | pair _ _ ih₁ ih₂ =>
    simp [Val.ty, ih₁, ih₂]

theorem Val.BorrowRewrite.canTakeImmBor_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.canTakeImmBor = v₂.canTakeImmBor := by
  induction h with
  | lit _ | borrowShr _ _ _ | borrowRes _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ ih₁ ih₂ =>
    simp [Val.canTakeImmBor, ih₁, ih₂]

theorem Val.BorrowRewrite.loanShr_inv_right {v₁ w₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite v₁ (.loanShr ℓ w₂)) :
    ∃ w₁, v₁ = .loanShr ℓ w₁ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

theorem Val.BorrowRewrite.loanShr_inv_left {w₁ v₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite (.loanShr ℓ w₁) v₂) :
    ∃ w₂, v₂ = .loanShr ℓ w₂ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

theorem Val.BorrowRewrite.lookup_right {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂)
    {vh : ValHole} {u₂ : Val} (hlook₂ : v₂.lookup vh = some u₂) :
    ∃ u₁, v₁.lookup vh = some u₁ ∧ Val.BorrowRewrite u₁ u₂ := by
  induction h generalizing vh u₂ with
  | lit l =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook₂
    exact ⟨.lit l, rfl, .lit l⟩
  | borrowShr ℓ₁ ℓ₂ τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₂) hlook₂
    exact ⟨.borrowShr ℓ₁ τ, rfl, .borrowShr ℓ₁ ℓ₂ τ⟩
  | borrowRes ℓ₁ ℓ₂ τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₂) hlook₂
    exact ⟨.borrowRes ℓ₁ τ, rfl, .borrowRes ℓ₁ ℓ₂ τ⟩
  | sym σ τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook₂
    exact ⟨.sym σ τ, rfl, .sym σ τ⟩
  | bot τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook₂
    exact ⟨.bot τ, rfl, .bot τ⟩
  | loanMut ℓ τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook₂
    exact ⟨.loanMut ℓ τ, rfl, .loanMut ℓ τ⟩
  | ignored τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook₂
    exact ⟨.ignored τ, rfl, .ignored τ⟩
  | left τ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .left τ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂
  | right τ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .right τ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂
  | pair h₁ h₂ ih₁ ih₂ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .pair h₁ h₂⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      · exact ih₁ hlook₂
      · exact ih₂ hlook₂
  | borrowMut ℓ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .borrowMut ℓ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂
  | loanShr ℓ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .loanShr ℓ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂

theorem Val.BorrowRewrite.pathLift_right {v v₁ v₂ : Val} {vh vh_l : ValHole}
    (hrew : Val.BorrowRewrite v₁ v₂) (hpl : Val.RPathLift v v₁ vh vh_l) :
    Val.RPathLift v v₂ vh vh_l := by
  induction hpl generalizing v₂ with
  | here => exact .here
  | dropLoanShr hne _ ih => exact .dropLoanShr hne (ih hrew)
  | fst _ ih =>
    cases hrew with
    | pair h₁ _ => exact .fst (ih h₁)
  | snd hsz _ ih =>
    cases hrew with
    | pair h₁ h₂ => exact .snd (hsz.trans h₁.sizeof_eq) (ih h₂)
  | left _ ih =>
    cases hrew with
    | left _ h₁ => exact .left (ih h₁)
  | right _ ih =>
    cases hrew with
    | right _ h₁ => exact .right (ih h₁)
  | borrowMut _ ih =>
    cases hrew with
    | borrowMut _ h₁ => exact .borrowMut (ih h₁)
  | loanShr _ ih =>
    cases hrew with
    | loanShr _ h₁ => exact .loanShr (ih h₁)

theorem Val.BorrowRewrite.of_update_right {v₁ u₁ u₂ v₂ : Val} {vh : ValHole}
    (hlook : v₁.lookup vh = some u₁) (hupd : v₁.update vh u₂ = some v₂)
    (hu : Val.BorrowRewrite u₁ u₂) :
    Val.BorrowRewrite v₁ v₂ := by
  induction vh generalizing u₁ u₂ v₂ with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hu (.refl b))
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl a) hu)
    · split at hlook <;> try contradiction
      rename_i a τ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left τ hu)
    · split at hlook <;> try contradiction
      rename_i a τ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right τ hu)
    · split at hlook <;> try contradiction
      rename_i ℓ a hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut ℓ hu)
    · split at hlook <;> try contradiction
      rename_i ℓ a hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr ℓ hu)

theorem RewriteBorrowShr.lookup_borrowRewrite_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, .refl v₁⟩
  | @step Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowShr ℓ₀ ℓ₁ τ_b))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩

theorem RewriteBorrowShr.lookup_borrowRewrite_back
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, .refl v₂⟩
  | @step Ω_a Ω_b h_b τ_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowShr ℓ₀ τ_b) = some Ω_a :=
      (State.update_idem hupd_b (.borrowShr ℓ₀ τ_b)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowShr ℓ₁ τ_b) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowShr ℓ₁ ℓ₀ τ_b)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩
theorem RewriteBorrowShrRes.lookup_borrowRewrite_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, .refl v₁⟩
  | @stepShr Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowShr ℓ₀ ℓ₁ τ_b))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩
  | @stepRes Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowRes ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowRes ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowRes ℓ₀ ℓ₁ τ_b))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩

theorem RewriteBorrowShrRes.lookup_borrowRewrite_back
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, .refl v₂⟩
  | @stepShr Ω_a Ω_b h_b τ_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowShr ℓ₀ τ_b) = some Ω_a :=
      (State.update_idem hupd_b (.borrowShr ℓ₀ τ_b)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowShr ℓ₁ τ_b) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowShr ℓ₁ ℓ₀ τ_b)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩
  | @stepRes Ω_a Ω_b h_b τ_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowRes ℓ₀ τ_b) = some Ω_a :=
      (State.update_idem hupd_b (.borrowRes ℓ₀ τ_b)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowRes ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowRes ℓ₁ τ_b) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowRes ℓ₁ ℓ₀ τ_b)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩

theorem RewriteBorrowShrList.lookup_borrowRewrite_forward
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₁ with
  | nil _ => exact ⟨v₁, hlook₁, .refl v₁⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, hrew_mid⟩ := hstep.lookup_borrowRewrite_forward hlook₁
    obtain ⟨v₂, hlook₂, hrew₂⟩ := ih hlook_mid
    exact ⟨v₂, hlook₂, hrew_mid.trans hrew₂⟩

theorem RewriteBorrowShrList.lookup_borrowRewrite_back
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | nil _ => exact ⟨v₂, hlook₂, .refl v₂⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, hrew_mid⟩ := ih hlook₂
    obtain ⟨v₁, hlook₁, hrew₁⟩ := hstep.lookup_borrowRewrite_back hlook_mid
    exact ⟨v₁, hlook₁, hrew₁.trans hrew_mid⟩

theorem Hole.step_append_eq_step_append_iff {h₁ h₂ : Hole} {δ₁ δ₂ : ValStep} {vh₁ vh₂ : ValHole}
    (heq : (h₁.step δ₁).append vh₁ = (h₂.step δ₂).append vh₂) :
    (h₁ = h₂ ∧ δ₁ = δ₂ ∧ vh₁ = vh₂) ∨
    (∃ vh₀, h₂ = (h₁.step δ₁).append vh₀ ∧ vh₁ = (vh₀.step δ₂).append vh₂) ∨
    (∃ vh₀, h₁ = (h₂.step δ₂).append vh₀ ∧ vh₂ = (vh₀.step δ₁).append vh₁) := by
  induction vh₁ generalizing vh₂ with
  | here =>
    cases vh₂ with
    | here =>
      simp only [Hole.append_here, Hole.step.injEq] at heq
      exact Or.inl ⟨heq.1, heq.2, rfl⟩
    | step vh₂' δ =>
      simp only [Hole.append_here, Hole.append_step, Hole.step.injEq] at heq
      rcases heq with ⟨rfl, hδ⟩
      subst hδ
      exact Or.inr (Or.inr ⟨vh₂', rfl, rfl⟩)
  | step vh₁' δ ih =>
    cases vh₂ with
    | here =>
      simp only [Hole.append_here, Hole.append_step, Hole.step.injEq] at heq
      rcases heq with ⟨h₂_eq, rfl⟩
      exact Or.inr (Or.inl ⟨vh₁', h₂_eq.symm, rfl⟩)
    | step vh₂' δ' =>
      simp only [Hole.append_step, Hole.step.injEq] at heq
      rcases heq with ⟨heq', rfl⟩
      rcases ih heq' with ⟨rfl, rfl, rfl⟩ | ⟨vh₀, h₂_eq, rfl⟩ | ⟨vh₀, h₁_eq, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨vh₀, h₂_eq, rfl⟩)
      · exact Or.inr (Or.inr ⟨vh₀, h₁_eq, rfl⟩)

theorem Val.RPathLift.of_update_loanShr_inside
    {w_l w₁ v v_upd : Val} {vh_loan vh_in vh_in_l : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (hpl_in : Val.RPathLift v v_upd vh_in vh_in_l) :
    Val.RPathLift w_l w₁ ((vh_loan.step .loanShr).append vh_in)
      ((vh_loan.step .loanShr).append vh_in_l) := by
  induction w_l generalizing vh_loan w₁ with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_loan
    cases hEq
  | borrowShr ℓ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_loan
    cases hEq
  | borrowRes ℓ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_loan
    cases hEq
  | sym σ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_loan
    cases hEq
  | bot τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook_loan
    cases hEq
  | loanMut ℓ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_loan
    cases hEq
  | ignored τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook_loan
    cases hEq
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      · obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
        exact .fst (iha hlook_loan ha_upd)
      · obtain ⟨b', hb_upd, rfl⟩ := hupd_loan
        rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
        exact .snd rfl (ihb hlook_loan hb_upd)
  | left a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .left (ih hlook_loan ha_upd)
  | right a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .right (ih hlook_loan ha_upd)
  | borrowMut ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .borrowMut (ih hlook_loan ha_upd)
  | loanShr ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_loan
      rcases hlook_loan with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_loan
      subst hupd_loan
      simp only [ValHole.step_here_append]
      exact .loanShr hpl_in
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .loanShr (ih hlook_loan ha_upd)

theorem Val.RPathLift.of_update_loanShr_not_inside
    {w_l w₁ v v_upd u₁ : Val} {vh_loan vh : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (hsz : v_upd.sizeof = v.sizeof)
    (hlook_vh : w₁.lookup vh = some u₁)
    (hnot_in : ∀ vh_rest, vh ≠ (vh_loan.step .loanShr).append vh_rest) :
    Val.RPathLift w_l w₁ vh vh := by
  induction w_l generalizing vh_loan w₁ vh u₁ with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_loan
    cases hEq
  | borrowShr ℓ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_loan
    cases hEq
  | borrowRes ℓ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_loan
    cases hEq
  | sym σ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_loan
    cases hEq
  | bot τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook_loan
    cases hEq
  | loanMut ℓ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_loan
    cases hEq
  | ignored τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook_loan
    cases hEq
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        · obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh
          · refine .fst (iha hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
            rw [heq, ValHole.prepend_step_append]
          · have hsz_a : a.sizeof = a'.sizeof :=
              (Val.update_sizeof_eq hlook_loan ha_upd (by simpa [Val.sizeof] using hsz)).symm
            exact .snd hsz_a (Val.RPathLift.refl hlook_vh)
        · obtain ⟨b', hb_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh
          · exact .fst (Val.RPathLift.refl hlook_vh)
          · refine .snd rfl (ihb hlook_loan hb_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
            rw [heq, ValHole.prepend_step_append]
  | left a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .left (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]
  | right a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .right (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]
  | borrowMut ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .borrowMut (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]
  | loanShr ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd_loan
      subst hupd_loan
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_vh
        cases δ <;> simp [Val.lookup] at hlook_vh
        exfalso
        exact hnot_in vh' (ValHole.step_here_append .loanShr vh').symm
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .loanShr (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]

@[simp]
theorem Hole.absId?_step_priv (h : Hole) (δ : ValStep) :
    (h.step δ).absId? = h.absId? := rfl

@[simp]
theorem Hole.absId?_append_priv (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

theorem State.findAbs?_pushAbs_of_ne {Ω : State} {A : RegionAbs} {id₀ : AbsId}
    (hne : id₀ ≠ A.absId) :
    (Ω.pushAbs A).findAbs? id₀ = Ω.findAbs? id₀ := by
  simp only [State.findAbs?, State.pushAbs, List.find?_append]
  cases Ω.abs.find? (fun B => B.absId == id₀) with
  | some B => rfl
  | none =>
    have hfalse : (A.absId == id₀) = Bool.false := beq_false_of_ne hne.symm
    simp [hfalse]

theorem State.findAbs?_pushAbs_of_freshAbsId {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).findAbs? A.absId = some A := by
  simp only [State.findAbs?, State.pushAbs, List.find?_append]
  have hnone : Ω.abs.find? (fun B => B.absId == A.absId) = none := by
    rw [List.find?_eq_none]
    intro B hB hEq
    exact hfresh ⟨B, hB, eq_of_beq hEq⟩
  simp [hnone]

theorem State.ne_of_lookup_loanShr_of_freshLoan {Ω : State} {h : Hole} {ℓ_a ℓ : Loan} {w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ_a w)) (hfresh : Ω.FreshLoan ℓ) :
    ℓ ≠ ℓ_a := by
  rintro rfl
  have hfalse := Val.containsLoan_false_of_lookup_freshLoan hlook hfresh
  simp [Val.containsLoan] at hfalse

theorem State.updateAbsVals_pushAbs_of_ne_priv {Ω : State} {A : RegionAbs} {id₀ : AbsId} {vals' : List Val}
    (hne : id₀ ≠ A.absId) :
    (Ω.pushAbs A).updateAbsVals id₀ vals' = (Ω.updateAbsVals id₀ vals').pushAbs A :=
  State.updateAbsVals_pushAbs_ne Ω A id₀ vals' hne

theorem State.lookup_pushAbs_of_absId?_ne_priv {Ω : State} {A : RegionAbs} {h : Hole}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs id₀ idx =>
    have hne_id : id₀ ≠ A.absId := fun e => hne (by simp [Hole.absId?, e])
    simp [State.lookup, State.findAbs?_pushAbs_of_ne hne_id]
  | step h₀ δ ih =>
    have ih₀ := ih hne
    cases δ <;> simp [State.lookup, ih₀]

theorem State.update_pushAbs_of_absId?_ne_priv {Ω : State} {A : RegionAbs} {h : Hole} {w : Val}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id i => rfl
  | abs id₀ idx =>
    have hne_id : id₀ ≠ A.absId := fun e => hne (by simp [Hole.absId?, e])
    simp only [State.update, State.findAbs?_pushAbs_of_ne hne_id]
    cases Ω.findAbs? id₀ with
    | none => rfl
    | some B =>
      split
      · simp [State.updateAbsVals_pushAbs_of_ne_priv hne_id]
      · rfl
  | step h₀ δ ih =>
    have hlook₀ : (Ω.pushAbs A).lookup h₀ = Ω.lookup h₀ := State.lookup_pushAbs_of_absId?_ne_priv hne
    cases δ <;> simp only [State.update, hlook₀] <;>
      (split <;> try rfl) <;>
      exact ih hne

theorem SharedReborrowVal.canTakeImmBor_left_priv {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) :
    v.canTakeImmBor = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ _ => rfl
  | sym hplain _ _ _ => exact Val.canTakeImmBor_of_isPlainVal_priv hplain
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ iha ihb =>
    simp [Val.canTakeImmBor, iha, ihb]

theorem SharedReborrowVal.sizeof_keep_eq_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.sizeof = v.sizeof := by
  induction h with
  | lit _ | borrowShr _ _ | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.sizeof, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.sizeof] using ih

theorem SharedReborrowVal.sizeof_fresh_eq_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_f.sizeof = v.sizeof := by
  induction h with
  | lit _ | borrowShr _ _ => rfl
  | sym _ _ hsize _ => exact hsize.symm
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.sizeof, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.sizeof] using ih

theorem Val.lookup_append_priv {v w : Val} {vh₀ : ValHole}
    (h₀ : v.lookup vh₀ = some w) (vh₁ : ValHole) :
    v.lookup (vh₀.append vh₁) = w.lookup vh₁ := by
  induction vh₁ with
  | here => exact h₀
  | step vh₁' δ ih =>
    cases δ <;> simp only [ValHole.append, Val.lookup, ih] <;>
      rcases w.lookup vh₁' with _ | ⟨⟩ <;> rfl

theorem Hole.append_append_priv (h : Hole) (vh₁ vh₂ : ValHole) :
    (h.append vh₁).append vh₂ = h.append (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [Hole.append, ValHole.append, ih]

theorem Hole.append_step_append_priv (h : Hole) (vh₁ : ValHole) (δ : ValStep) (vh₂ : ValHole) :
    ((h.append vh₁).step δ).append vh₂ = h.append ((vh₁.step δ).append vh₂) := by
  rw [← Hole.append_step, Hole.append_append_priv]

theorem Val.canTakeImmBor_of_lookup_priv {v u : Val} {vh : ValHole}
    (hv : v.canTakeImmBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canTakeImmBor = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook
      have hp := ih hmatch; simp [Val.canTakeImmBor] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook
      have hp := ih hmatch; simp [Val.canTakeImmBor] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i a _ hmatch; cases hlook
      have hp := ih hmatch; simpa [Val.canTakeImmBor] using hp
    · split at hlook <;> try contradiction
      rename_i a _ hmatch; cases hlook
      have hp := ih hmatch; simpa [Val.canTakeImmBor] using hp
    · split at hlook <;> try contradiction
      rename_i _ a hmatch; cases hlook
      have hp := ih hmatch; simpa [Val.canTakeImmBor] using hp
    · split at hlook <;> try contradiction
      rename_i _ a hmatch; cases hlook
      have hp := ih hmatch; simpa [Val.canTakeImmBor] using hp

theorem State.FreshLoan.set_of_false_priv {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.containsLoan ℓ = Bool.false) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.set_of_false_priv {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.containsSym σ = Bool.false) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val} (hv : v.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanMut_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val} (hv : v.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val} (hv : v.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem SharedReborrowVal.set_borrowShr_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (id : Ident) (ℓ : Loan) (τ : Ty) :
    SharedReborrowVal (Ω.set id (.borrowShr ℓ τ)) v v_k v_f splits :=
  h.mono_freshSym (fun _ hf => hf.set_of_false_priv id rfl)

theorem EvalHoleOrVal.of_evalVal_some_val (Ω : State) (ρ : HLLCEnv) (h : Hole) {v : Val} {hv : HLLC.Val}
    (hev : EvalVal Ω ρ v (some hv)) : EvalHoleOrVal Ω ρ h v (some hv) := by
  cases hs : holeToExprStateHLLC Ω h with
  | some _ => exact .someHole hs (EvalValWithPrev.of_evalVal_some hev _)
  | none => exact .noneHole hs (EvalValDefault.of_evalVal_some hev)

theorem EvalHoleOrVal.set_fresh_borrowShr {S_l : EnvState} {h_loan : Hole} {ℓ₀ ℓ_a : Loan}
    {v : Val} {hv? hv₀? : Option HLLC.Val} {x : Var} (τ : Ty)
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hx_l : S_l.Ω (.var x) = none) :
    EvalHoleOrVal (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)) (S_l.ρ.setOpt (progVar x) hv₀?) h_loan v hv? := by
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hloan huniq
  obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  have hf_eq : ∀ ℓ', (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)).findSharedLoanVal? ℓ' = S_l.Ω.findSharedLoanVal? ℓ' :=
    fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_l.uniqueLoanShr ℓ')
      (fun _ hw => by rw [hx_l] at hw; cases hw) rfl
  have hev_set : EvalVal (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)) (S_l.ρ.setOpt (progVar x) hv₀?) v (some hv_v) :=
    (hev_v.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_symVar x σ).symm hv₀?)
  exact EvalHoleOrVal.of_evalVal_some_val _ _ h_loan hev_set

theorem lookup?_bindValSymsEnv_congr (v : Val) (hv : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv} {y : Var}
    (heq : ρ₁.lookup? y = ρ₂.lookup? y) :
    (bindValSymsEnv v hv ρ₁).lookup? y = (bindValSymsEnv v hv ρ₂).lookup? y := by
  induction v generalizing hv ρ₁ ρ₂ with
  | sym σ _ => simp [bindValSymsEnv, HLLCEnv.lookup?_set, heq]
  | pair _ _ ih₀ ih₁ => cases hv <;> exact ih₁ _ (ih₀ _ heq)
  | left _ _ ih | right _ _ ih => cases hv <;> exact ih _ heq
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hv heq
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact heq

theorem lookup?_bindValSymsEnv_of_ne_symVar (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv) {y : Var}
    (hne : ∀ σ, y ≠ symVar σ) :
    (bindValSymsEnv v hv ρ).lookup? y = ρ.lookup? y := by
  induction v generalizing hv ρ with
  | sym σ _ => simp [bindValSymsEnv, HLLCEnv.lookup?_set, hne σ]
  | pair _ _ ih₀ ih₁ => cases hv <;> exact (ih₁ _ _).trans (ih₀ _ _)
  | left _ _ ih | right _ _ ih => cases hv <;> exact ih _ _
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hv ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem findSharedLoan?_contains_and_ty {r₁ w₀ : Val} {ℓ : Loan}
    (hfr : r₁.findSharedLoan? ℓ = some w₀) :
    r₁.containsLoanShr ℓ = Bool.true ∧
      ∀ τ_ref, r₁.badLoanShrTy ℓ τ_ref = 0 → EqUpToRegions w₀.ty τ_ref := by
  induction r₁ with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hfr
    by_cases h : ℓ' == ℓ
    · simp only [h, ↓reduceIte, Option.some.injEq] at hfr; subst hfr
      have heq := eq_of_beq h; subst heq
      refine ⟨by simp [Val.containsLoanShr], fun τ_ref hz => ?_⟩
      simp only [Val.badLoanShrTy, beq_self_eq_true, Bool.true_and] at hz
      exact Classical.byContradiction fun hnot => by simp [hnot] at hz
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfr
      obtain ⟨hc, hty⟩ := ih hfr
      exact ⟨by simp [Val.containsLoanShr, hc], fun τ_ref hz =>
        hty τ_ref (by simp only [Val.badLoanShrTy] at hz; omega)⟩
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfr
    cases ha : a.findSharedLoan? ℓ with
    | some z =>
      rw [ha] at hfr; injection hfr with hw; subst hw
      obtain ⟨hc, hty⟩ := iha ha
      exact ⟨by simp [Val.containsLoanShr, hc], fun τ_ref hz =>
        hty τ_ref (by simp only [Val.badLoanShrTy] at hz; omega)⟩
    | none =>
      rw [ha] at hfr
      obtain ⟨hc, hty⟩ := ihb hfr
      exact ⟨by simp [Val.containsLoanShr, hc], fun τ_ref hz =>
        hty τ_ref (by simp only [Val.badLoanShrTy] at hz; omega)⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    obtain ⟨hc, hty⟩ := ih (by simpa [Val.findSharedLoan?] using hfr)
    exact ⟨by simpa [Val.containsLoanShr] using hc,
      fun τ_ref hz => hty τ_ref (by simpa [Val.badLoanShrTy] using hz)⟩
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfr

theorem HLLCEnv.lookup?_set_self (ρ : HLLCEnv) (x : Var) (v : HLLC.Val) :
    (ρ.set x v).lookup? x = some v := by
  simp [HLLCEnv.lookup?_set]

theorem HLLCEnv.lookup?_set_ne (ρ : HLLCEnv) {x y : Var} (hne : y ≠ x) (v : HLLC.Val) :
    (ρ.set x v).lookup? y = ρ.lookup? y := by
  simp [HLLCEnv.lookup?_set, hne]

theorem EnvState.WF.set_fresh_borrowShr {S : EnvState} {x : Var} {ℓ : Loan} {w₀ : Val} {hv₀ : HLLC.Val}
    (hS : S.WF) (hx : S.Ω (.var x) = none)
    (hfind : S.Ω.findSharedLoanVal? ℓ = some w₀)
    (hw₀ : EvalVal S.Ω S.ρ w₀ (some hv₀)) :
    (S.stepTo (S.Ω.set (.var x) (.borrowShr ℓ w₀.ty)) (S.ρ.set (progVar x) hv₀)).WF := by
  have hf_eq : ∀ ℓ', (S.Ω.set (.var x) (.borrowShr ℓ w₀.ty)).findSharedLoanVal? ℓ' = S.Ω.findSharedLoanVal? ℓ' :=
    fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS.uniqueLoanShr ℓ')
      (fun _ hw => by rw [hx] at hw; cases hw) rfl
  have hcon_ty : S.Ω.containsLoanShr ℓ ∧
      ∀ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) S.Ω → EqUpToRegions w₀.ty τ_ref := by
    rcases (State.findSharedLoanVal?_eq_some_iff (hS.uniqueLoanShr ℓ)).mp hfind with
      ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
    · obtain ⟨hc, hty⟩ := findSharedLoan?_contains_and_ty hfr
      exact ⟨.inl ⟨id', r₁, hid', hc⟩, fun τ_ref hz => hty τ_ref (hz.1 id' r₁ hid')⟩
    · obtain ⟨hc, hty⟩ := findSharedLoan?_contains_and_ty hfr
      exact ⟨.inr ⟨B, hB, List.any_eq_true.mpr ⟨r₁, hr₁, hc⟩⟩, fun τ_ref hz => by
        have hBz := list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hB)
        exact hty τ_ref (list_sum_eq_zero_iff.mp hBz _ (List.mem_map_of_mem hr₁))⟩
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hS.toRhoWF.no_tmp (progVar_ne_tmpVar x) hv₀ },
    hS.wf_Ω.set_of_zero_counts (.var x) (fun _ hw => by rw [hx] at hw; cases hw)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun ℓ' hp => by
        simp only [Val.treeSum, fBorShrRes] at hp
        by_cases he : ℓ' == ℓ
        · exact eq_of_beq he ▸ hcon_ty.1
        · simp [he] at hp)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
      (fun ℓ' τ_ref hz_l _ => by
        simp only [Val.badBorrowShrResTy]
        by_cases he : ℓ' == ℓ
        · have heq := eq_of_beq he; subst heq
          simp [hcon_ty.2 τ_ref hz_l]
        · simp [he]),
    fun ℓ' => (hS.uniqueLoanShr ℓ').of_set_zero_general (.var x) rfl,
    hS.loanShrClean.of_set_zero_general (.var x) rfl,
    EnvState.ValCoherent.set_ident (hv₀? := some hv₀) hS.val_coherent (fun ℓ' _ => hf_eq ℓ') fun _ =>
      ⟨hv₀, rfl, .borrowShr w₀.ty (some hv₀) ((hf_eq ℓ).trans hfind) (hw₀.congr_findSharedLoanVal?_eq hf_eq)⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    rw [HLLCEnv.lookup?_set_ne _ (progVar_ne_symVar x σ).symm]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hc | hΩ
    · cases hc
    · exact hS.toRhoWF.sym_bound σ (fun hf => hf hΩ)
  · dsimp only [EnvState.stepTo] at hA ⊢
    rw [HLLCEnv.lookup?_set_ne _ (progVar_ne_backVar x A.absId).symm]
    exact hS.toRhoWF.abs_bound A hA

theorem lookup?_reborrow_setOpt_progVar (v_f : Val) (hv? : Option HLLC.Val) (ρ : HLLCEnv)
    (absId : AbsId) (cl : HLLC.Val) (x : Var) (hv₀? : Option HLLC.Val) (y : Var) :
    ((bindValSymsOptEnv v_f hv? (ρ.setOpt (progVar x) hv₀?)).set (backVar absId) cl).lookup? y =
      (((bindValSymsOptEnv v_f hv? ρ).set (backVar absId) cl).setOpt (progVar x) hv₀?).lookup? y := by
  by_cases hy : y = progVar x
  · subst hy
    cases hv₀? with
    | none => rfl
    | some hv₀ =>
      simp only [HLLCEnv.setOpt, HLLCEnv.lookup?_set_self,
        HLLCEnv.lookup?_set_ne _ (progVar_ne_backVar x absId) cl, bindValSymsOptEnv,
        lookup?_bindValSymsEnv_of_ne_symVar _ _ _ (progVar_ne_symVar x)]
  · rw [HLLCEnv.lookup?_setOpt_of_ne _ hy hv₀?]
    by_cases hb : y = backVar absId
    · subst hb; simp
    · simp only [HLLCEnv.lookup?_set_ne _ hb cl, bindValSymsOptEnv]
      exact lookup?_bindValSymsEnv_congr _ _ (HLLCEnv.lookup?_setOpt_of_ne ρ hy hv₀?)

theorem valStateRelEnv_borrowShr_of_step
    {S_l S_r : EnvState} {ℓ_l ℓ_r : Loan} (τ_bor : Ty)
    (hS_l : S_l.WF)
    (hrel_base : StateRelEnv S_l S_r)
    (hstep : ∀ (x : Var) (τ : Ty) (hv₀? : Option HLLC.Val),
      S_l (.var x) = none →
      ∃ ρ_mid,
        StateRelEnv
          (S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ_l τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
          (S_r.stepTo (S_r.Ω.set (.var x) (.borrowShr ℓ_r τ)) ρ_mid) ∧
        ∀ y, ρ_mid.lookup? y = (S_r.ρ.setOpt (progVar x) hv₀?).lookup? y) :
    ValStateRelEnv (.borrowShr ℓ_l τ_bor) S_l (.borrowShr ℓ_r τ_bor) S_r := by
  have hS_r : S_r.WF := hrel_base.preserves_wf hS_l
  intro x hv₀? hv₁? hx_l hx_r hev₀ hev₁
  cases hev₀ with
  | @borrowShr _ _ w₀ _ hfind₀ hw₀ =>
    obtain ⟨hv₀, hw₀'⟩ := hS_l.evalVal_of_findSharedLoanVal? hfind₀
    cases hw₀.det hw₀'
    have hS_lx : (S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ_l w₀.ty)) (S_l.ρ.set (progVar x) hv₀)).WF :=
      hS_l.set_fresh_borrowShr hx_l hfind₀ hw₀'
    obtain ⟨ρ_mid_w, hrel_w, hlook_w⟩ := hstep x w₀.ty (some hv₀) hx_l
    have hS_rw : (S_r.stepTo (S_r.Ω.set (.var x) (.borrowShr ℓ_r w₀.ty)) ρ_mid_w).WF :=
      hrel_w.preserves_wf hS_lx
    obtain ⟨hv_x, hlook_x, hev_x⟩ :=
      hS_rw.val_coherent (.var x) (.borrowShr ℓ_r w₀.ty) (State.set_self ..) rfl
    have hhv_x : hv_x = hv₀ := by
      have h1 := (hlook_w (progVar x)).symm.trans hlook_x
      simp only [HLLCEnv.setOpt, HLLCEnv.lookup?_set_self, Option.some.injEq] at h1
      exact h1.symm
    subst hhv_x
    cases hev_x with
    | @borrowShr _ _ _ w₁ _ hfind_rx hw_rx =>
      have hf_r_eq : ∀ ℓ', (S_r.Ω.set (.var x) (.borrowShr ℓ_r w₀.ty)).findSharedLoanVal? ℓ' =
          S_r.Ω.findSharedLoanVal? ℓ' :=
        fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_r.uniqueLoanShr ℓ')
          (fun _ hw => by cases hx_r.symm.trans hw) rfl
      have hw₁_r : EvalVal S_r.Ω S_r.ρ w₁ (some hv_x) :=
        (hw_rx.congr_findSharedLoanVal?_eq (fun ℓ' => (hf_r_eq ℓ').symm)).congr_sym_all
          (fun σ => ((hlook_w (symVar σ)).trans
            (HLLCEnv.lookup?_set_ne S_r.ρ (progVar_ne_symVar x σ).symm hv_x)).symm)
      have hev₁' : EvalVal S_r.Ω S_r.ρ (.borrowShr ℓ_r τ_bor) (some hv_x) :=
        .borrowShr τ_bor ((hf_r_eq ℓ_r).symm.trans hfind_rx) hw₁_r
      cases hev₁.det hev₁'
      obtain ⟨ρ_mid, hrel_t, hlook_t⟩ := hstep x τ_bor (some hv_x) hx_l
      refine hrel_t.trans (StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_)
        (fun id w hid hnb => ?_) (fun idx => hlook_t (tmpVar idx)))
      · rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hc | hΩ_r
        · cases hc
        · obtain ⟨hv_s, hs_r⟩ := hS_r.toRhoWF.sym_bound σ (fun hf => hf hΩ_r)
          have hs₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (symVar σ) = some hv_s :=
            (HLLCEnv.lookup?_set_ne S_r.ρ (progVar_ne_symVar x σ).symm hv_x).trans hs_r
          exact ⟨hv_s, (hlook_t (symVar σ)).trans hs₁, hs₁⟩
      · obtain ⟨x₀, b₀, hb_r⟩ := hS_r.toRhoWF.abs_bound A hA
        have hb₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (backVar A.absId) = some (.lam x₀ b₀) :=
          (HLLCEnv.lookup?_set_ne S_r.ρ (progVar_ne_backVar x A.absId).symm hv_x).trans hb_r
        exact ⟨x₀, b₀, x₀, b₀, (hlook_t (backVar A.absId)).trans hb₁, hb₁, .refl _⟩
      · by_cases he : id = .var x
        · subst he; rw [State.set_self] at hid; injection hid with hw; subst hw
          have hx₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (progVar x) = some hv_x :=
            HLLCEnv.lookup?_set_self S_r.ρ (progVar x) hv_x
          exact ⟨hv_x, hv_x, (hlook_t (progVar x)).trans hx₁, hx₁, .borrowShr ℓ_r τ_bor hv_x⟩
        · rw [State.set_ne _ _ he] at hid
          obtain ⟨hv_id, hid_r, hev_id⟩ := hS_r.val_coherent id w hid hnb
          have hid₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (identToHLLC id) = some hv_id :=
            (HLLCEnv.lookup?_set_ne S_r.ρ (mt identToHLLC_inj.mp he) hv_x).trans hid_r
          exact ⟨hv_id, hv_id, (hlook_t (identToHLLC id)).trans hid₁, hid₁,
            ValLiveAgree.of_evalValWithPrev hev_id⟩

theorem reborrowSharedBorrow_valStateRel_mem_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ splits, p.2 ≠ ℓ_a) :
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  refine valStateRelEnv_borrowShr_of_step τ_bor hS_l
    (StateRelEnv.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
    (fun x τ hv₀? hx_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  refine ⟨_, StateRelEnv.reborrowSharedBorrow
    (S_l := S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)).lookup h_loan = _; rw [State.lookup_set_ne_root _ _ hne, hloan])
    (hpart.set_borrowShr_priv (.var x) ℓ_a τ)
    (hfreshLoan.set_of_false_priv (.var x) (by simp [Val.containsLoan, hne_1a]))
    hfreshAbs
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)).update h_loan _ = _; rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ_a τ))
    (EvalHoleOrVal.set_fresh_borrowShr τ hS_l hloan huniq heval hx_l)
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_of_false_priv (.var x)
      (by simp [Val.containsLoan, hne_splits_a p hp]))
    hneSplits
    hnodupSplits
    (RewriteBorrowShrList.mem_split_step hmem hrewSplits hx₂),
    lookup?_reborrow_setOpt_progVar v_fresh hv? S_l.ρ absId _ x hv₀?⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false_priv h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false_priv h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false_priv h₃ (.var x) rfl⟩

/-! ## 2. Loan-Origin Uniqueness and Resolution-Lifting Helpers -/

theorem list_nodup_map_snd_inj_priv {α β : Type} {splits : List (α × β)}
    (hnodup : (splits.map Prod.snd).Nodup) {p q : α × β}
    (hp : p ∈ splits) (hq : q ∈ splits) (heq : p.2 = q.2) : p = q := by
  induction splits with
  | nil => cases hp
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hq =>
        exfalso; rw [heq] at hnodup
        exact hnodup.1 (List.mem_map_of_mem hq)
    | tail _ hp =>
      cases hq with
      | head =>
        exfalso; rw [← heq] at hnodup
        exact hnodup.1 (List.mem_map_of_mem hp)
      | tail _ hq => exact ih hnodup.2 hp hq

theorem reborrowLoanRel_eq_of_step_priv {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    (hnodup : (splits.map Prod.snd).Nodup)
    (hne_fresh : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    {ℓ_l ℓ_r ℓ_l' : Loan}
    (hmem : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits)
    (hnot_fresh : ℓ_l ≠ ℓ₁)
    (hnot_splits : ∀ p ∈ splits, ℓ_l ≠ p.2)
    (hR : ℓ_l' ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l' ≠ p.2) ∧
      ((ℓ_r = ℓ₁ ∧ ℓ_l' = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l' = p.1 ∧ ℓ_r = p.2) ∨
       (ℓ_r ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_r ≠ p.2) ∧ ℓ_l' = ℓ_r))) :
    ℓ_l' = ℓ_l := by
  rcases hmem with rfl | hp
  · rcases hR.2.2 with ⟨rfl, _⟩ | ⟨q, hq, _, heq⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hnot_fresh rfl)
    · exact False.elim (hnot_splits q hq heq)
    · rfl
  · have hne_ℓ₁ : ℓ_r ≠ ℓ₁ := hne_fresh (ℓ_l, ℓ_r) hp
    have hnot_all : ¬ (∀ p ∈ splits, ℓ_r ≠ p.2) := fun h => h (ℓ_l, ℓ_r) hp rfl
    rcases hR.2.2 with ⟨hbad, _⟩ | ⟨q, hq, rfl, heq⟩ | ⟨_, hbad, _⟩
    · exact False.elim (hne_ℓ₁ hbad)
    · have heq_pair := list_nodup_map_snd_inj_priv hnodup hp hq heq
      subst heq_pair; rfl
    · exact False.elim (hnot_all hbad)

theorem h₀_r_cases_fresh
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ_bor : Loan} {τ_bor : Ty} {v₁ : Val} {ℓ_top : Loan}
    (hfreshAbs : Ω.FreshAbsId absId)
    {h₀_r : Hole} {ℓ_b : Loan} {w_r : Val}
    (habs : h₀_r.absId? = some absId)
    (hlook : (Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ_bor τ_bor, .loanShr ℓ_top v₁] }).lookup h₀_r = some (.loanShr ℓ_b w_r)) :
    (h₀_r = .abs absId 1 ∧ ℓ_b = ℓ_top ∧ w_r = v₁) ∨
    (∃ vh₀ : ValHole, h₀_r = ((Hole.abs absId 1).step .loanShr).append vh₀ ∧ v₁.lookup vh₀ = some (.loanShr ℓ_b w_r)) := by
  have hroot : h₀_r.root.absId? = some absId := by rwa [← Hole.absId?_eq_root_absId?]
  obtain ⟨idx, hroot_eq⟩ : ∃ idx, h₀_r.root = .abs absId idx := by
    cases hr : h₀_r.root with
    | id i => rw [hr] at hroot; cases hroot
    | abs a idx =>
      rw [hr] at hroot
      injection hroot with ha
      subst ha
      exact ⟨idx, rfl⟩
  obtain ⟨vh_root, heq_root⟩ := Hole.exists_root_append h₀_r
  rw [hroot_eq] at heq_root
  have h_ofRoot : Hole.ofRoot (.abs absId idx) = Hole.abs absId idx := rfl
  rw [h_ofRoot] at heq_root
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_bor τ_bor, .loanShr ℓ_top v₁] }
  have hfind : (Ω.pushAbs A).findAbs? absId = some A :=
    State.findAbs?_pushAbs_of_freshAbsId hfreshAbs
  rcases idx with _ | idx'
  · subst heq_root
    have hlook_abs : (Ω.pushAbs A).lookup (Hole.abs absId 0) = some (.borrowShr ℓ_bor τ_bor) := by
      simp [State.lookup, hfind, A]
    have hlook_app := State.lookup_append hlook_abs vh_root
    rw [hlook_app] at hlook
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ_bor) hlook
    cases hEq
  · rcases idx' with _ | idx''
    · subst heq_root
      rcases Hole.ValHole.cases_head vh_root with rfl | ⟨δ₀, vh₀, rfl⟩
      · have hlook_abs : (Ω.pushAbs A).lookup (Hole.abs absId 1) = some (.loanShr ℓ_top v₁) := by
          simp [State.lookup, hfind, A]
        rw [Hole.append_here] at hlook
        rw [hlook_abs] at hlook
        injection hlook with hEq
        injection hEq with hℓ hw
        subst hℓ; subst hw
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · rw [Hole.append_prepend] at hlook ⊢
        have hlook_abs : (Ω.pushAbs A).lookup (Hole.abs absId 1) = some (.loanShr ℓ_top v₁) := by
          simp [State.lookup, hfind, A]
        cases δ₀ with
        | loanShr =>
          have hstep_abs : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .loanShr) = some v₁ := by
            rw [State.lookup, hlook_abs]
          have hlook_app := State.lookup_append hstep_abs vh₀
          rw [hlook_app] at hlook
          exact Or.inr ⟨vh₀, rfl, hlook⟩
        | fst =>
          have hstep_abs : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .fst) = none := by
            rw [State.lookup, hlook_abs]
          have hnone := State.lookup_append_none hstep_abs vh₀
          rw [hnone] at hlook; cases hlook
        | snd =>
          have hstep_abs : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .snd) = none := by
            rw [State.lookup, hlook_abs]
          have hnone := State.lookup_append_none hstep_abs vh₀
          rw [hnone] at hlook; cases hlook
        | left =>
          have hstep_abs : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .left) = none := by
            rw [State.lookup, hlook_abs]
          have hnone := State.lookup_append_none hstep_abs vh₀
          rw [hnone] at hlook; cases hlook
        | right =>
          have hstep_abs : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .right) = none := by
            rw [State.lookup, hlook_abs]
          have hnone := State.lookup_append_none hstep_abs vh₀
          rw [hnone] at hlook; cases hlook
        | borrowMut =>
          have hstep_abs : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .borrowMut) = none := by
            rw [State.lookup, hlook_abs]
          have hnone := State.lookup_append_none hstep_abs vh₀
          rw [hnone] at hlook; cases hlook
    · have hlook_none : (Ω.pushAbs A).lookup (Hole.abs absId (idx'' + 2)) = none := by
        simp [State.lookup, hfind, A]
      have hnone := State.lookup_append_none hlook_none vh_root
      rw [heq_root, hnone] at hlook
      cases hlook

theorem State.lookup_update_step_loanShr_append_inv
    {Ω_l Ω₁ : State} {h₀_r : Hole} {vh : ValHole} {u u' w₁ : Val} {ℓ_b : Loan}
    (hlook : Ω_l.lookup ((h₀_r.step .loanShr).append vh) = some u)
    (hupd : Ω_l.update ((h₀_r.step .loanShr).append vh) u' = some Ω₁)
    (hlook₁ : Ω₁.lookup h₀_r = some (.loanShr ℓ_b w₁)) :
    ∃ w_l,
      Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l) ∧
      w_l.lookup vh = some u ∧
      w_l.update vh u' = some w₁ := by
  cases h₀ : Ω_l.lookup h₀_r with
  | none =>
    have hstep_none : Ω_l.lookup (h₀_r.step .loanShr) = none := by simp [State.lookup, h₀]
    rw [State.lookup_append_none hstep_none vh] at hlook
    cases hlook
  | some v₀ =>
    cases v₀ with
    | loanShr ℓ₀' w_l =>
      have hstep : Ω_l.lookup (h₀_r.step .loanShr) = some w_l := by simp [State.lookup, h₀]
      have hsub : w_l.lookup vh = some u := by
        rw [← State.lookup_append hstep vh]; exact hlook
      obtain ⟨w₁', hw_upd, hΩ_upd⟩ := State.update_append_inv hstep vh hupd
      have hΩ_upd₀ : Ω_l.update h₀_r (.loanShr ℓ₀' w₁') = some Ω₁ := by
        simpa [State.update, h₀] using hΩ_upd
      have hEq := (State.lookup_of_update hΩ_upd₀).symm.trans hlook₁
      injection hEq with hEq'
      injection hEq' with hℓ hw
      subst hℓ; subst hw
      exact ⟨w_l, rfl, hsub, hw_upd⟩
    | _ =>
      have hstep_none : Ω_l.lookup (h₀_r.step .loanShr) = none := by simp [State.lookup, h₀]
      rw [State.lookup_append_none hstep_none vh] at hlook
      cases hlook

def ValHole.depth_priv : ValHole → Nat
  | .here => 0
  | .step vh _ => vh.depth_priv + 1

theorem ValHole.ne_step_append_self (vh : ValHole) (δ : ValStep) (vh_rest : ValHole) :
    vh ≠ (vh.step δ).append vh_rest := by
  intro hEq
  have hlen := congrArg ValHole.depth_priv hEq
  have hdepth_app : ∀ (a b : ValHole), (a.append b).depth_priv = a.depth_priv + b.depth_priv := by
    intro a b
    induction b with
    | here => simp [ValHole.append, ValHole.depth_priv]
    | step b' _ ih => simp [ValHole.append, ValHole.depth_priv, ih]; omega
  rw [hdepth_app] at hlen
  simp only [ValHole.depth_priv] at hlen
  omega

theorem Hole.ne_step_loanShr_of_lookup_resolvePlace
    {Ω : State} (hwf : Ω.WF) {p : Place} {h_r : Hole} {u : Val}
    (hres : ResolvePlace Ω .imm p h_r)
    (hlook : Ω.lookup h_r = some u) :
    ∀ (h' : Hole), h_r ≠ h'.step .loanShr := by
  intro h' hEq
  subst hEq
  by_cases hloan : ∃ ℓ w, u = .loanShr ℓ w
  · obtain ⟨ℓ, w, rfl⟩ := hloan
    exact hwf.noStackedLoanShr.ne_step_loanShr_of_lookup_loanShr hlook h' rfl
  · exact ResolvePlace.ne_step_loanShr_of_not_loanShr hres hlook (fun ℓ w heq => hloan ⟨ℓ, w, heq⟩)

theorem ValHole.not_endsWithLoanShr_of_ne_step
    {h₀ h_r : Hole} {vh : ValHole}
    (heq : h_r = (h₀.step .loanShr).append vh)
    (hne : ∀ (h' : Hole), h_r ≠ h'.step .loanShr) :
    ¬ Hole.ValHole.EndsWithLoanShr vh := by
  rintro ⟨vh', rfl⟩
  rw [Hole.append_step] at heq
  exact hne _ heq

theorem ValHole.step_ne_loanShr_of_ne_step
    {h₀ h_r : Hole} {vh : ValHole}
    (heq : h_r = (h₀.step .loanShr).append vh)
    (hne : ∀ (h' : Hole), h_r ≠ h'.step .loanShr) :
    ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr := by
  intro vh' δ hvh rfl
  exact ValHole.not_endsWithLoanShr_of_ne_step heq hne ⟨vh', hvh⟩

theorem resolve_of_horigin_existing_loan
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {Ω_l : State} {p : Place} {r₀ : HoleRoot} {h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {splits : List (Loan × Loan)} {w_l w_r v_r : Val} {vh vh_l : ValHole}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hnotStep : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr)
    (hlook_vh : w_r.lookup vh = some v_r)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hlook₀_l : Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l))
    (hpl : Val.RPathLift w_l w_r vh vh_l)
    (horigin :
      (h₀_r.root = r₀ ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                Ω_l.lookup h₀_r = some (Val.loanShr ℓ_l w_l) →
                  LiftRel w_l w_r vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          (ℓ_l ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
            ((ℓ_b = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_b = p.2) ∨
             (ℓ_b ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_b ≠ p.2) ∧ ℓ_l = ℓ_b))) ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              Ω_l.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                LiftRel w_l w_r vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ResolvePlace Ω_l .imm p ((h₀_r.step .loanShr).append vh_l) := by
  have hlift := to_lift hpl hlook_vh hnotStep
  rcases horigin with ⟨_, _, _, hsame⟩ | ⟨ℓ_l, hR, hany⟩
  · exact hsame ℓ_b w_l vh_l hlook₀_l hlift
  · have hne_1 : ℓ_b ≠ ℓ₁ := (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l hfreshLoan).symm
    have hne_sp : ∀ q ∈ splits, ℓ_b ≠ q.2 :=
      fun q hq => (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l (hfreshSplits q hq)).symm
    rcases hR.2.2 with ⟨hbad, _⟩ | ⟨q, hq, _, hbad⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hne_1 hbad)
    · exact False.elim (hne_sp q hq hbad)
    · exact hany h₀_r w_l vh_l hlook₀_l hlift

theorem resolve_of_horigin_top_loan
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {Ω_l : State} {p : Place} {r₀ : HoleRoot} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan}
    {splits : List (Loan × Loan)} {v w_r v_r : Val} {vh vh_l : ValHole}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hnotStep : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr)
    (hlook_vh : w_r.lookup vh = some v_r)
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hℓ_b : ℓ_b = ℓ₀ ∨ ℓ_b = ℓ₁)
    (h₀_eq : h₀_r = h_loan ∨ h₀_r.insideAbs = Bool.true)
    (hpl : Val.RPathLift v w_r vh vh_l)
    (horigin :
      (h₀_r.root = r₀ ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                Ω_l.lookup h₀_r = some (Val.loanShr ℓ_l w_l) →
                  LiftRel w_l w_r vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          (ℓ_l ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
            ((ℓ_b = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_b = p.2) ∨
             (ℓ_b ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_b ≠ p.2) ∧ ℓ_l = ℓ_b))) ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              Ω_l.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                LiftRel w_l w_r vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ResolvePlace Ω_l .imm p ((h_loan.step .loanShr).append vh_l) := by
  have hlift := to_lift hpl hlook_vh hnotStep
  rcases horigin with ⟨_, hinAbs, _, hsame⟩ | ⟨ℓ_l, hR, hany⟩
  · rcases h₀_eq with rfl | htrue
    · exact hsame ℓ₀ v vh_l hlook_loan hlift
    · rw [htrue] at hinAbs; cases hinAbs
  · have hℓ_eq : ℓ_l = ℓ₀ := by
      rcases hℓ_b with rfl | rfl
      · have hne_1 : ℓ_b ≠ ℓ₁ := (State.ne_of_lookup_loanShr_of_freshLoan hlook_loan hfreshLoan).symm
        have hne_sp : ∀ q ∈ splits, ℓ_b ≠ q.2 :=
          fun q hq => (State.ne_of_lookup_loanShr_of_freshLoan hlook_loan (hfreshSplits q hq)).symm
        rcases hR.2.2 with ⟨hbad, _⟩ | ⟨q, hq, _, hbad⟩ | ⟨_, _, heq⟩
        · exact False.elim (hne_1 hbad)
        · exact False.elim (hne_sp q hq hbad)
        · exact heq
      · rcases hR.2.2 with ⟨_, heq⟩ | ⟨q, hq, _, hbad⟩ | ⟨hbad, _, _⟩
        · exact heq
        · exact False.elim (hneSplits q hq hbad.symm)
        · exact False.elim (hbad rfl)
    subst hℓ_eq
    exact hany h_loan v vh_l hlook_loan hlift

theorem Hole.insideAbs_abs_step_append (absId : AbsId) (idx : Nat) (δ : ValStep) (vh : ValHole) :
    (((Hole.abs absId idx).step δ).append vh).insideAbs = Bool.true := by
  induction vh with
  | here => simp [Hole.append, Hole.insideAbs]
  | step vh' δ' ih => simp [Hole.append, Hole.insideAbs, ih]

end LeanDev.LLBCSharp
