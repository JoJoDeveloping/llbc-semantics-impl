/-
  Unified inside-case (`¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId)`)
  place-resolution and `SharedLoanStep` preservation theorems for:
  - `sharedBorrow_reborrowSharedBorrow` (`sharedBorrow_reborrowSharedBorrow_inside`)
  - `sharedBorrow_reborrowSharedLoan` (`sharedBorrow_reborrowSharedLoan_inside`)
-/
import LeanDev.LLBCSharp.ReborrowLoanInsideHelpers
import LeanDev.LLBCSharp.ReborrowPostRelHelpers
import LeanDev.LLBCSharp.ReborrowLoanPostRelHelpers
import LeanDev.LLBCSharp.ReborrowSBInsideHelpers

namespace LeanDev.LLBCSharp

/-! ## 1. `Val.BorrowRewrite` and `Hole` / `State.pushAbs` Helpers -/

private inductive Val.BorrowRewrite : Val → Val → Prop where
  | lit (l : Lit) : Val.BorrowRewrite (.lit l) (.lit l)
  | borrowShr (ℓ₁ ℓ₂ : Loan) : Val.BorrowRewrite (.borrowShr ℓ₁) (.borrowShr ℓ₂)
  | borrowRes (ℓ₁ ℓ₂ : Loan) : Val.BorrowRewrite (.borrowRes ℓ₁) (.borrowRes ℓ₂)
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

private theorem Val.BorrowRewrite.refl (v : Val) : Val.BorrowRewrite v v := by
  induction v with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ ℓ
  | borrowRes ℓ => exact .borrowRes ℓ ℓ
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | left _ τ ih => exact .left τ ih
  | right _ τ ih => exact .right τ ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem Val.BorrowRewrite.symm {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    Val.BorrowRewrite v₂ v₁ := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ₁ ℓ₂ => exact .borrowShr ℓ₂ ℓ₁
  | borrowRes ℓ₁ ℓ₂ => exact .borrowRes ℓ₂ ℓ₁
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem Val.BorrowRewrite.trans {v₁ v₂ v₃ : Val}
    (h₁ : Val.BorrowRewrite v₁ v₂) (h₂ : Val.BorrowRewrite v₂ v₃) :
    Val.BorrowRewrite v₁ v₃ := by
  induction h₁ generalizing v₃ with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => exact h₂
  | borrowShr ℓ₁ _ =>
    cases h₂ with
    | borrowShr _ ℓ₃ => exact .borrowShr ℓ₁ ℓ₃
  | borrowRes ℓ₁ _ =>
    cases h₂ with
    | borrowRes _ ℓ₃ => exact .borrowRes ℓ₁ ℓ₃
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

private theorem Val.BorrowRewrite.sizeof_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.sizeof = v₂.sizeof := by
  induction h with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.sizeof, ih]
  | pair _ _ ih₁ ih₂ =>
    simp [Val.sizeof, ih₁, ih₂]

private theorem Val.BorrowRewrite.loanShr_inv_right {v₁ w₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite v₁ (.loanShr ℓ w₂)) :
    ∃ w₁, v₁ = .loanShr ℓ w₁ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

private theorem Val.BorrowRewrite.loanShr_inv_left {w₁ v₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite (.loanShr ℓ w₁) v₂) :
    ∃ w₂, v₂ = .loanShr ℓ w₂ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

private theorem Val.BorrowRewrite.lookup_right {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂)
    {vh : ValHole} {u₂ : Val} (hlook₂ : v₂.lookup vh = some u₂) :
    ∃ u₁, v₁.lookup vh = some u₁ ∧ Val.BorrowRewrite u₁ u₂ := by
  induction h generalizing vh u₂ with
  | lit l =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook₂
    exact ⟨.lit l, rfl, .lit l⟩
  | borrowShr ℓ₁ ℓ₂ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₂) hlook₂
    exact ⟨.borrowShr ℓ₁, rfl, .borrowShr ℓ₁ ℓ₂⟩
  | borrowRes ℓ₁ ℓ₂ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₂) hlook₂
    exact ⟨.borrowRes ℓ₁, rfl, .borrowRes ℓ₁ ℓ₂⟩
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

private theorem Val.BorrowRewrite.pathLift_right {v v₁ v₂ : Val} {vh vh_l : ValHole}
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

private theorem Val.BorrowRewrite.of_update_right {v₁ u₁ u₂ v₂ : Val} {vh : ValHole}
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

private theorem RewriteBorrowShr.lookup_borrowRewrite_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, .refl v₁⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowShr ℓ₀ ℓ₁))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩

private theorem RewriteBorrowShr.lookup_borrowRewrite_back
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, .refl v₂⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowShr ℓ₀) = some Ω_a :=
      (State.update_idem hupd_b (.borrowShr ℓ₀)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowShr ℓ₁) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowShr ℓ₁ ℓ₀)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩

private theorem RewriteBorrowShrRes.lookup_borrowRewrite_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, .refl v₁⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowShr ℓ₀ ℓ₁))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowRes ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowRes ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowRes ℓ₀ ℓ₁))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩

private theorem RewriteBorrowShrRes.lookup_borrowRewrite_back
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, .refl v₂⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowShr ℓ₀) = some Ω_a :=
      (State.update_idem hupd_b (.borrowShr ℓ₀)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowShr ℓ₁) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowShr ℓ₁ ℓ₀)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowRes ℓ₀) = some Ω_a :=
      (State.update_idem hupd_b (.borrowRes ℓ₀)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowRes ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowRes ℓ₁) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowRes ℓ₁ ℓ₀)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩

private theorem RewriteBorrowShrList.lookup_borrowRewrite_forward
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

private theorem RewriteBorrowShrList.lookup_borrowRewrite_back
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

private theorem Hole.step_append_eq_step_append_iff {h₁ h₂ : Hole} {δ₁ δ₂ : ValStep} {vh₁ vh₂ : ValHole}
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

@[simp]
private theorem Hole.absId?_step_priv (h : Hole) (δ : ValStep) :
    (h.step δ).absId? = h.absId? := rfl

@[simp]
private theorem Hole.absId?_append_priv (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

private theorem State.updateAbsVals_pushAbs_of_ne_priv {Ω : State} {A : RegionAbs} {id₀ : AbsId} {vals' : List Val}
    (hne : id₀ ≠ A.absId) :
    (Ω.pushAbs A).updateAbsVals id₀ vals' = (Ω.updateAbsVals id₀ vals').pushAbs A :=
  State.updateAbsVals_pushAbs_ne Ω A id₀ vals' hne

private theorem State.lookup_pushAbs_of_absId?_ne_priv {Ω : State} {A : RegionAbs} {h : Hole}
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

private theorem State.update_pushAbs_of_absId?_ne_priv {Ω : State} {A : RegionAbs} {h : Hole} {w : Val}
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

private theorem Val.canTakeImmBor_of_isPlainVal_priv {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | bot _ | borrowShr _ | borrowRes _ | borrowMut _ _ | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canTakeImmBor, iha h.1, ihb h.2]

private theorem SharedReborrowVal.canTakeImmBor_left_priv {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) :
    v.canTakeImmBor = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ => rfl
  | sym hplain _ _ _ => exact Val.canTakeImmBor_of_isPlainVal_priv hplain
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ iha ihb =>
    simp [Val.canTakeImmBor, iha, ihb]

private theorem SharedReborrowVal.sizeof_fresh_eq_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_f.sizeof = v.sizeof := by
  induction h with
  | lit _ | borrowShr _ => rfl
  | sym _ _ hsize _ => exact hsize.symm
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.sizeof, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.sizeof] using ih

private theorem Val.lookup_append_priv {v w : Val} {vh₀ : ValHole}
    (h₀ : v.lookup vh₀ = some w) (vh₁ : ValHole) :
    v.lookup (vh₀.append vh₁) = w.lookup vh₁ := by
  induction vh₁ with
  | here => exact h₀
  | step vh₁' δ ih =>
    cases δ <;> simp only [ValHole.append, Val.lookup, ih] <;>
      rcases w.lookup vh₁' with _ | ⟨⟩ <;> rfl

private theorem Hole.append_append_priv (h : Hole) (vh₁ vh₂ : ValHole) :
    (h.append vh₁).append vh₂ = h.append (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [Hole.append, ValHole.append, ih]

private theorem Hole.append_step_append_priv (h : Hole) (vh₁ : ValHole) (δ : ValStep) (vh₂ : ValHole) :
    ((h.append vh₁).step δ).append vh₂ = h.append ((vh₁.step δ).append vh₂) := by
  rw [← Hole.append_step, Hole.append_append_priv]

private theorem Val.canTakeImmBor_of_lookup_priv {v u : Val} {vh : ValHole}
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

/-! ## 2. Loan-Origin Uniqueness and Resolution-Lifting Helpers -/

private theorem list_nodup_map_snd_inj_priv {α β : Type} {splits : List (α × β)}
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

private theorem reborrowLoanRel_eq_of_step_priv {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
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

private theorem h₀_r_cases_fresh
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ_bor : Loan} {v₁ : Val} {ℓ_top : Loan}
    (hfreshAbs : Ω.FreshAbsId absId)
    {h₀_r : Hole} {ℓ_b : Loan} {w_r : Val}
    (habs : h₀_r.absId? = some absId)
    (hlook : (Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ_bor, .loanShr ℓ_top v₁] }).lookup h₀_r = some (.loanShr ℓ_b w_r)) :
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
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_bor, .loanShr ℓ_top v₁] }
  have hfind : (Ω.pushAbs A).findAbs? absId = some A :=
    State.findAbs?_pushAbs_of_freshAbsId hfreshAbs
  rcases idx with _ | idx'
  · subst heq_root
    have hlook_abs : (Ω.pushAbs A).lookup (Hole.abs absId 0) = some (.borrowShr ℓ_bor) := by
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

private theorem State.lookup_update_step_loanShr_append_inv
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

private def ValHole.depth_priv : ValHole → Nat
  | .here => 0
  | .step vh _ => vh.depth_priv + 1

private theorem ValHole.ne_step_append_self (vh : ValHole) (δ : ValStep) (vh_rest : ValHole) :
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

private theorem Hole.ne_step_loanShr_of_lookup_resolvePlace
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

private theorem ValHole.not_endsWithLoanShr_of_ne_step
    {h₀ h_r : Hole} {vh : ValHole}
    (heq : h_r = (h₀.step .loanShr).append vh)
    (hne : ∀ (h' : Hole), h_r ≠ h'.step .loanShr) :
    ¬ Hole.ValHole.EndsWithLoanShr vh := by
  rintro ⟨vh', rfl⟩
  rw [Hole.append_step] at heq
  exact hne _ heq

private theorem ValHole.step_ne_loanShr_of_ne_step
    {h₀ h_r : Hole} {vh : ValHole}
    (heq : h_r = (h₀.step .loanShr).append vh)
    (hne : ∀ (h' : Hole), h_r ≠ h'.step .loanShr) :
    ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr := by
  intro vh' δ hvh rfl
  exact ValHole.not_endsWithLoanShr_of_ne_step heq hne ⟨vh', hvh⟩

private theorem resolve_of_horigin_existing_loan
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

private theorem resolve_of_horigin_top_loan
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

private theorem Hole.insideAbs_abs_step_append (absId : AbsId) (idx : Nat) (δ : ValStep) (vh : ValHole) :
    (((Hole.abs absId idx).step δ).append vh).insideAbs = Bool.true := by
  induction vh with
  | here => simp [Hole.append, Hole.insideAbs]
  | step vh' δ' ih => simp [Hole.append, Hole.insideAbs, ih]

/-! ## 3. Core Step Lifting Along `SharedReborrowSyncKeep` and `SharedReborrowSyncFresh` for `reborrowSharedLoan` -/

private theorem reborrowSharedLoan_step_syncKeep
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {vh_k : ValHole}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (heq_sub : h_r = ((Hole.abs absId 1).step .loanShr).append vh_k)
    (hlook_k : v_keep.lookup vh_k = some v_r)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r) :
    ∃ vh_l v_l v'_l ℓ_l Ω'_l,
      SharedReborrowSyncKeep Ω_l v v_keep v_fresh splits vh_k vh_l ∧
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  have hfreshAbs_r : Ω_r.FreshAbsId absId :=
    State.FreshAbsId.of_rewriteBorrowShrList
      (State.FreshAbsId.of_rewriteBorrowShrRes (State.FreshAbsId.of_update hfreshAbs hupd) hrew)
      hrewSplits
  have hns_v : v.noStackedLoanShr = Bool.true := by
    have hns_loan := hΩ_l.noStackedLoanShr.of_lookup hloan
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns_loan
    exact hns_loan.2
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  rcases hloan_r with ⟨w_k, rfl, rfl⟩ | ⟨hnotLoan_k, hfresh_push, rfl⟩
  · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, _, hsp⟩ :=
      SharedReborrowSyncKeep.of_lookup_loanShr hpart hns_v hlook_k
    have hlook_l_full : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l w_l) :=
      (State.lookup_append hstep_l vh_l).trans hlook_l
    have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn Ω_l :=
      huniq.of_absId?_eq (by simp)
    have hupd_l_full : Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_l w_l) = some Ω_l :=
      State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
    have himm_l : (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true :=
      Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
    have hlook_r_full :
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r =
          some (.loanShr ℓ_r w_k) := by
      rw [heq_sub]
      exact (State.lookup_pushAbs_slot1_loanShr_append hfreshAbs_r vh_k).trans hlook_k
    have huniq_r :
        h_r.UniqueAbsIn (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
      rw [heq_sub]
      exact Hole.uniqueAbsIn_pushAbs_slot1_loanShr_append hfreshAbs_r vh_k
    have hupd_r_self := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r_full
    rw [hupd_r_self] at hupd_r
    injection hupd_r with hEq_r; subst hEq_r
    have hne_1 : ℓ₁ ≠ ℓ_l := State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full hfreshLoan
    have hne_sp : ∀ p ∈ splits, p.2 ≠ ℓ_l :=
      fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full (hfreshSplits p hp)
    refine ⟨vh_l, .loanShr ℓ_l w_l, .loanShr ℓ_l w_l, ℓ_l, Ω_l,
      hsync, hlook_l_full, himm_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_l_full, ?_⟩
    rcases hsp with ⟨rfl, _⟩ | hmem_sp
    · exact reborrowSL_valStateRel_same hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hne_1 hne_sp
    · exact reborrowSL_valStateRel_mem_split hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hmem_sp hne_1 hne_sp
  · obtain ⟨v'_k, hupd_k, _⟩ := Val.update_lookup_self v_keep vh_k hlook_k (.loanShr ℓ_r v_r)
    have hupd_r_push :
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r (.loanShr ℓ_r v_r) =
          some (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) := by
      rw [heq_sub]
      exact State.update_pushAbs_slot1_loanShr_append hfreshAbs_r hupd_k
    rw [hupd_r_push] at hupd_r
    injection hupd_r with hEq_r; subst hEq_r
    obtain ⟨hfresh_r, _, _, _⟩ :=
      reborrowSL_freshLoan_back hloan hpart hupd hrew hrewSplits hfresh_push
    rcases hpart.sync_wrap_or_split_fresh_of_lookup_keep hlook_k hnotLoan_k hnotStep_k hupd_k with
      ⟨vh_l, u_l, v'_l, hsync, hlook_l, hnotLoan_l, _, _, hupd_l, hpart'⟩ |
      ⟨vh_l, u_l, v'_l, vh_f_sym, w_sym, σ, τ, v_f_mid,
        hsync, hlook_l, hnotLoan_l, _, _, hupd_l, hpart_mid,
        hlook_sym, hupd_sym, hno_sym, hplain, hfreshSym, hsize, hty⟩ |
      ⟨vh_l, ℓ_a, u_l, u_f, splits_u, pre, suf, hsync, hfresh_at, hpart'⟩
    · obtain ⟨Ω'_l, hlook_l_full, hupd_l_full, hval⟩ :=
        reborrowSharedLoan_post_rel_keep_wrap hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_l hupd_l hpart'
      have himm_l : u_l.canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      exact ⟨vh_l, u_l, .loanShr ℓ_r u_l, ℓ_r, Ω'_l,
        hsync, hlook_l_full, himm_l, Or.inr ⟨hnotLoan_l, hfresh_r, rfl⟩, hupd_l_full, hval⟩
    · obtain ⟨Ω'_l, hlook_l_full, hupd_l_full, hval⟩ :=
        reborrowSharedLoan_post_rel_keep_sym_wrap hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_l hupd_l hpart_mid
          hlook_sym hupd_sym hplain hfreshSym hsize hty hno_sym
      have himm_l : u_l.canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      exact ⟨vh_l, u_l, .loanShr ℓ_r u_l, ℓ_r, Ω'_l,
        hsync, hlook_l_full, himm_l, Or.inr ⟨hnotLoan_l, hfresh_r, rfl⟩, hupd_l_full, hval⟩
    · have hlook_l : v.lookup vh_l = some (.loanShr ℓ_a u_l) := hfresh_at.lookup_left
      have hsplit_eq : splits = pre ++ suf := hfresh_at.splits_eq
      obtain ⟨hlook_l_full, hval⟩ :=
        reborrowSharedLoan_post_rel_keep_split hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_l hsplit_eq hpart'
      have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn Ω_l :=
        huniq.of_absId?_eq (by simp)
      have hupd_l_full : Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_a u_l) = some Ω_l :=
        State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
      have himm_l : (Val.loanShr ℓ_a u_l).canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      exact ⟨vh_l, .loanShr ℓ_a u_l, .loanShr ℓ_a u_l, ℓ_a, Ω_l,
        hsync, hlook_l_full, himm_l, Or.inl ⟨u_l, rfl, rfl⟩, hupd_l_full, hval⟩

private theorem reborrowSharedLoan_step_syncFresh
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh u_f v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {vh_f : ValHole}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (heq_sub : h_r = (h_loan.step .loanShr).append vh_f)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hrew_uf : Val.BorrowRewrite u_f v_r)
    (hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r) :
    ∃ vh_l v_l v'_l ℓ_l Ω'_l,
      SharedReborrowSyncFresh Ω_l v v_keep v_fresh splits vh_f vh_l ∧
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  have hnotNew : h_r.absId? ≠ some absId := by
    rw [heq_sub, Hole.absId?_append_priv, Hole.absId?_step_priv]
    exact Hole.absId?_ne_of_lookup_of_freshAbsId hloan hfreshAbs
  have hns_v : v.noStackedLoanShr = Bool.true := by
    have hns_loan := hΩ_l.noStackedLoanShr.of_lookup hloan
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns_loan
    exact hns_loan.2
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  have hrel := StateRel.reborrowSharedLoan (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits
  have hΩ_end := hrel.preserves_wf hΩ_l
  rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnotLoan_r, hfresh_push, rfl⟩
  · obtain ⟨w_f, rfl, _⟩ := hrew_uf.loanShr_inv_right
    obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, _, hsp⟩ :=
      SharedReborrowSyncFresh.of_lookup_loanShr hpart hns_v hlook_f
    have hlook_l_full : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l w_l) :=
      (State.lookup_append hstep_l vh_l).trans hlook_l
    have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn Ω_l :=
      huniq.of_absId?_eq (by simp)
    have hupd_l_full : Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_l w_l) = some Ω_l :=
      State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
    have himm_l : (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true :=
      Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
    have huniq_r := hΩ_end.allUniqueAbs.uniqueAbsIn h_r
    have hupd_r_self := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
    rw [hupd_r_self] at hupd_r
    injection hupd_r with hEq_r; subst hEq_r
    have hne_1 : ℓ₁ ≠ ℓ_l := State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full hfreshLoan
    have hne_sp : ∀ p ∈ splits, p.2 ≠ ℓ_l :=
      fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full (hfreshSplits p hp)
    refine ⟨vh_l, .loanShr ℓ_l w_l, .loanShr ℓ_l w_l, ℓ_l, Ω_l,
      hsync, hlook_l_full, himm_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_l_full, ?_⟩
    rcases hsp with ⟨rfl, _⟩ | hmem_sp
    · exact reborrowSL_valStateRel_same hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hne_1 hne_sp
    · exact reborrowSL_valStateRel_mem_split hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hmem_sp hne_1 hne_sp
  · have hnotLoan_f : ∀ ℓ w, u_f ≠ .loanShr ℓ w := by
      intro ℓ w hEq
      subst hEq
      obtain ⟨w₂, hEq_r, _⟩ := hrew_uf.loanShr_inv_left
      exact hnotLoan_r ℓ w₂ hEq_r
    obtain ⟨v'_f, hupd_f, _⟩ := Val.update_lookup_self v_fresh vh_f hlook_f (.loanShr ℓ_r u_f)
    obtain ⟨hfresh_r, _, _, _⟩ :=
      reborrowSL_freshLoan_back hloan hpart hupd hrew hrewSplits hfresh_push
    have hlook_r_base : Ω_r.lookup ((h_loan.step .loanShr).append vh_f) = some v_r := by
      rw [← heq_sub, ← State.lookup_pushAbs_of_absId?_ne_priv (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) hnotNew]
      exact hlook_r
    rcases hpart.sync_wrap_or_split_kept_of_lookup_fresh hlook_f hnotLoan_f hnotStep_f hupd_f with
      ⟨vh_l, u_l, v'_l, hsync, hlook_l, hnotLoan_l, _, _, hupd_l, hpart'⟩ |
      ⟨vh_l, ℓ_a, u_l, u_k, splits_u, pre, suf, hsync, hkept, hpart'⟩
    · obtain ⟨Ω'_l, u_r', Ω''_r, hlook_l_full, hupd_l_full, hlook_rf, hupd_rf, hval⟩ :=
        reborrowSharedLoan_post_rel_fresh_wrap hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_f hupd_f hlook_l hupd_l hpart'
      rw [hlook_r_base] at hlook_rf
      injection hlook_rf with hEq_u; subst hEq_u
      rw [State.update_pushAbs_of_absId?_ne_priv hnotNew, heq_sub, hupd_rf] at hupd_r
      injection hupd_r with hEq_r; subst hEq_r
      have himm_l : u_l.canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      exact ⟨vh_l, u_l, .loanShr ℓ_r u_l, ℓ_r, Ω'_l,
        hsync, hlook_l_full, himm_l, Or.inr ⟨hnotLoan_l, hfresh_r, rfl⟩, hupd_l_full, hval⟩
    · have hlook_l : v.lookup vh_l = some (.loanShr ℓ_a u_l) := hkept.lookup_left
      have hsplit_eq : splits = pre ++ suf := hkept.splits_eq
      obtain ⟨u_r', Ω''_r, hlook_l_full, hlook_rf, hupd_rf, hval⟩ :=
        reborrowSharedLoan_post_rel_fresh_split hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_f hupd_f hlook_l hsplit_eq hpart'
      rw [hlook_r_base] at hlook_rf
      injection hlook_rf with hEq_u; subst hEq_u
      rw [State.update_pushAbs_of_absId?_ne_priv hnotNew, heq_sub, hupd_rf] at hupd_r
      injection hupd_r with hEq_r; subst hEq_r
      have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn Ω_l :=
        huniq.of_absId?_eq (by simp)
      have hupd_l_full : Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_a u_l) = some Ω_l :=
        State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
      have himm_l : (Val.loanShr ℓ_a u_l).canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      exact ⟨vh_l, .loanShr ℓ_a u_l, .loanShr ℓ_a u_l, ℓ_a, Ω_l,
        hsync, hlook_l_full, himm_l, Or.inl ⟨u_l, rfl, rfl⟩, hupd_l_full, hval⟩

/-! ## 4. Branch 1 (`h_fresh : h_r.absId? = some absId`): Step and Resolution Theorems -/

theorem sharedBorrow_reborrowSharedLoan_fresh_step
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (h_fresh : h_r.absId? = some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r) :
    ∃ h₀_l ℓ_l₀ w_l vh_l v_l v'_l ℓ_l Ω'_l,
      ((h₀_r = .abs absId 1 ∧ ℓ_b = ℓ₀ ∧ w_r = v_keep ∧ h₀_l = h_loan ∧ ℓ_l₀ = ℓ₀ ∧ w_l = v) ∨
       (h₀_r.insideAbs = Bool.true ∧ ((ℓ_l₀ = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l₀, ℓ_b) ∈ splits))) ∧
      Ω_l.lookup h₀_l = some (.loanShr ℓ_l₀ w_l) ∧
      Val.RPathLift w_l w_r vh vh_l ∧
      (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
      Ω_l.lookup ((h₀_l.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update ((h₀_l.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  have hrel := StateRel.reborrowSharedLoan (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits
  have hne_step : ∀ h' : Hole, h_r ≠ h'.step .loanShr :=
    Hole.ne_step_loanShr_of_lookup_resolvePlace (hrel.preserves_wf hΩ_l) hres_r hlook_r
  have hnotStep_vh : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr :=
    ValHole.step_ne_loanShr_of_ne_step heq_hr hne_step
  have hfreshAbs_r : Ω_r.FreshAbsId absId :=
    State.FreshAbsId.of_rewriteBorrowShrList
      (State.FreshAbsId.of_rewriteBorrowShrRes (State.FreshAbsId.of_update hfreshAbs hupd) hrew)
      hrewSplits
  have habs₀ : h₀_r.absId? = some absId := by
    have heq := congrArg Hole.absId? heq_hr
    rw [h_fresh, Hole.absId?_append_priv, Hole.absId?_step_priv] at heq
    exact heq.symm
  rcases h₀_r_cases_fresh hfreshAbs_r habs₀ hlook₀_r with
    ⟨rfl, hℓ_b, hw_r⟩ | ⟨vh₀, h₀_eq, hlook_vh₀⟩
  · subst hℓ_b; subst hw_r
    have hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh :=
      ValHole.not_endsWithLoanShr_of_ne_step heq_hr hne_step
    obtain ⟨vh_l, v_l, v'_l, ℓ_l, Ω'_l, hsync, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
      reborrowSharedLoan_step_syncKeep hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
        heq_hr hlook_vh hnotStep_k hloan_r hupd_r
    exact ⟨h_loan, ℓ_b, v, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hloan, hsync.to_pathLift, hnotStep_vh, hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  · let vh_k : ValHole := (vh₀.step .loanShr).append vh
    have heq_sub : h_r = ((Hole.abs absId 1).step .loanShr).append vh_k := by
      rw [heq_hr, h₀_eq, Hole.append_step_append_priv]
    have hlook_k : v_keep.lookup vh_k = some v_r := by
      have hstep_vh₀ : v_keep.lookup (vh₀.step .loanShr) = some w_r := by
        simp [Val.lookup, hlook_vh₀]
      rw [Val.lookup_append_priv hstep_vh₀ vh, hlook_vh]
    have hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k :=
      ValHole.not_endsWithLoanShr_of_ne_step heq_sub hne_step
    obtain ⟨vh_l_full, v_l, v'_l, ℓ_l, Ω'_l, hsync, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
      reborrowSharedLoan_step_syncKeep hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
        heq_sub hlook_k hnotStep_k hloan_r hupd_r
    obtain ⟨vh₀_l, ℓ_l_in, w_l, vh₁_l, hvh_l_eq, hlook_in, _, hsp, hpl⟩ :=
      hsync.via_inner_loanShr rfl hlook_vh₀
    have hstep_loan : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
    have hlook₀_l : Ω_l.lookup ((h_loan.step .loanShr).append vh₀_l) = some (.loanShr ℓ_l_in w_l) := by
      rw [State.lookup_append hstep_loan vh₀_l, hlook_in]
    have h_hole_eq : (((h_loan.step .loanShr).append vh₀_l).step .loanShr).append vh₁_l =
        (h_loan.step .loanShr).append vh_l_full := by
      rw [Hole.append_step_append_priv, ← hvh_l_eq]
    have hinAbs₀ : h₀_r.insideAbs = Bool.true := by
      rw [h₀_eq]; exact Hole.insideAbs_abs_step_append absId 1 .loanShr vh₀
    exact ⟨(h_loan.step .loanShr).append vh₀_l, ℓ_l_in, w_l, vh₁_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inr ⟨hinAbs₀, hsp⟩, hlook₀_l, hpl, hnotStep_vh,
      h_hole_eq ▸ hlook_l, himm_l, hloan_l, h_hole_eq ▸ hupd_l, hval⟩

theorem sharedBorrow_reborrowSharedLoan_fresh
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {r₀ : HoleRoot} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (h_fresh : h_r.absId? = some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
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
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  obtain ⟨h₀_l, ℓ_l₀, w_l, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      hcases, hlook₀_l, hpl, hnotStep, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
    sharedBorrow_reborrowSharedLoan_fresh_step hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr h_fresh hlook₀_r hlook_vh
  refine ⟨(h₀_l.step .loanShr).append vh_l, v_l, v'_l, ℓ_l, Ω'_l,
    ?_, hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  rcases hcases with ⟨rfl, hℓ_b, hw_r, rfl, hℓ_l₀, rfl⟩ | ⟨hinAbs₀, hsp⟩
  · subst hℓ_b; subst hw_r; subst hℓ_l₀
    exact resolve_of_horigin_top_loan to_lift hnotStep hlook_vh hloan
      hfreshLoan hfreshSplits hneSplits (Or.inl rfl) (Or.inr rfl) hpl horigin
  · rcases horigin with ⟨_, hinAbs_false, _, _⟩ | ⟨ℓ_l_orig, hR, hany⟩
    · rw [hinAbs₀] at hinAbs_false; cases hinAbs_false
    · have hne_1 : ℓ_l₀ ≠ ℓ₁ := (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l hfreshLoan).symm
      have hne_sp : ∀ q ∈ splits, ℓ_l₀ ≠ q.2 :=
        fun q hq => (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l (hfreshSplits q hq)).symm
      have hℓ_eq : ℓ_l_orig = ℓ_l₀ :=
        reborrowLoanRel_eq_of_step_priv hnodupSplits hneSplits (hsp.imp And.left id) hne_1 hne_sp hR
      subst hℓ_eq
      exact hany h₀_l w_l vh_l hlook₀_l (to_lift hpl hlook_vh hnotStep)

/-! ## 5. Branch 2 (`¬ h_pos ∧ ¬ h_fresh`): Step and Resolution Theorems -/

private theorem ValStep.eq_loanShr_of_lookup_step_append
    {Ω : State} {h_loan : Hole} {ℓ : Loan} {w v_r : Val} {δ₀ : ValStep} {vh : ValHole}
    (hlook_loan : Ω.lookup h_loan = some (.loanShr ℓ w))
    (hlook_r : Ω.lookup ((h_loan.step δ₀).append vh) = some v_r) :
    δ₀ = .loanShr := by
  have hnone_of : ∀ δ, δ ≠ .loanShr → Ω.lookup (h_loan.step δ) = none := by
    intro δ hne; cases δ <;> first | exact False.elim (hne rfl) | simp [State.lookup, hlook_loan]
  by_cases h : δ₀ = .loanShr
  · exact h
  · rw [State.lookup_append_none (hnone_of δ₀ h) vh] at hlook_r; cases hlook_r

private theorem sharedBorrow_reborrowSharedLoan_keep_step_sub
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w₁ w_r w_r_loan v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh vh_f : ValHole}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup
      ((h_loan.step .loanShr).append vh_f) = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update
      ((h_loan.step .loanShr).append vh_f) v'_r = some Ω'_r)
    (heq_hr : (h_loan.step .loanShr).append vh_f = (h₀_r.step .loanShr).append vh)
    (hne_step : ∀ h' : Hole, (h_loan.step .loanShr).append vh_f ≠ h'.step .loanShr)
    (hnotStep_vh : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr)
    (hlook₀_1 : Ω₁.lookup h₀_r = some (.loanShr ℓ_b w₁))
    (hrew_w₁ : Val.BorrowRewrite w₁ w_r)
    (hlook₁_loan : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh))
    (hlook_push_loan : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_loan
      = some (.loanShr ℓ₁ w_r_loan))
    (hrew_vf : Val.BorrowRewrite v_fresh w_r_loan) :
    ∃ h₀_l ℓ_l₀ w_l vh_l v_l v'_l ℓ_l Ω'_l,
      ((h₀_r = h_loan ∧ ℓ_b = ℓ₁ ∧ h₀_l = h_loan ∧ ℓ_l₀ = ℓ₀ ∧ w_l = v) ∨
       (h₀_l = h₀_r ∧ ℓ_l₀ = ℓ_b) ∨
       (h₀_r.insideSharedValue = Bool.true ∧ ((ℓ_l₀ = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l₀, ℓ_b) ∈ splits))) ∧
      Ω_l.lookup h₀_l = some (.loanShr ℓ_l₀ w_l) ∧
      Val.RPathLift w_l w_r vh vh_l ∧
      (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
      Ω_l.lookup ((h₀_l.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update ((h₀_l.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  have hstep_push :
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup (h_loan.step .loanShr) =
        some w_r_loan := by
    simp [State.lookup, hlook_push_loan]
  have hlook_w_r_loan : w_r_loan.lookup vh_f = some v_r := by
    rw [← State.lookup_append hstep_push vh_f]; exact hlook_r
  obtain ⟨u_f, hlook_f, hrew_uf⟩ := hrew_vf.lookup_right hlook_w_r_loan
  have hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f :=
    ValHole.not_endsWithLoanShr_of_ne_step rfl hne_step
  obtain ⟨vh_l, v_l, v'_l, ℓ_l, Ω'_l, hsync, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
    reborrowSharedLoan_step_syncFresh hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      rfl hlook_f hrew_uf hnotStep_f hlook_r hloan_r hupd_r
  rcases Hole.step_append_eq_step_append_iff heq_hr.symm with
    ⟨h₀_eq, _, rfl⟩ | ⟨vh₀, hloan_eq, rfl⟩ | ⟨vh₀, h₀_eq, hvh_f_eq⟩
  · subst h₀_eq
    rw [hlook₁_loan] at hlook₀_1
    injection hlook₀_1 with hEq
    injection hEq with hℓ hw
    subst hw
    exact ⟨h₀_r, ℓ₀, v, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inl ⟨rfl, hℓ.symm, rfl, rfl, rfl⟩,
      hloan, hrew_w₁.pathLift_right hsync.to_pathLift, hnotStep_vh,
      hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  · obtain ⟨w_l, hlook₀_l, hsub_l, hw_upd⟩ :=
      State.lookup_update_step_loanShr_append_inv
        (hloan_eq ▸ hloan) (hloan_eq ▸ hupd) hlook₀_1
    have hpl₁ : Val.RPathLift w_l w₁ ((vh₀.step .loanShr).append vh_f) ((vh₀.step .loanShr).append vh_l) :=
      Val.RPathLift.of_update_loanShr_inside hsub_l hw_upd hsync.to_pathLift
    have hpl : Val.RPathLift w_l w_r ((vh₀.step .loanShr).append vh_f) ((vh₀.step .loanShr).append vh_l) :=
      hrew_w₁.pathLift_right hpl₁
    have h_hole_eq : (h₀_r.step .loanShr).append ((vh₀.step .loanShr).append vh_l) =
        (h_loan.step .loanShr).append vh_l := by
      rw [← Hole.append_step_append_priv, ← hloan_eq]
    exact ⟨h₀_r, ℓ_b, w_l, (vh₀.step .loanShr).append vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inr (Or.inl ⟨rfl, rfl⟩), hlook₀_l, hpl, hnotStep_vh,
      h_hole_eq.symm ▸ hlook_l, himm_l, hloan_l, h_hole_eq.symm ▸ hupd_l, hval⟩
  · have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by
      simp [State.lookup, hlook₁_loan]
    have hlook_vh₀ : v_fresh.lookup vh₀ = some (.loanShr ℓ_b w₁) := by
      rw [← State.lookup_append hstep₁ vh₀, ← h₀_eq]; exact hlook₀_1
    obtain ⟨vh₀_l, ℓ_l_in, w_l, vh₁_l, hvh_l_eq, hlook_in, _, hsp, hpl₁⟩ :=
      hsync.via_inner_loanShr hvh_f_eq hlook_vh₀
    have hstep_loan : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
    have hlook₀_l : Ω_l.lookup ((h_loan.step .loanShr).append vh₀_l) = some (.loanShr ℓ_l_in w_l) := by
      rw [State.lookup_append hstep_loan vh₀_l, hlook_in]
    have h_hole_eq : (((h_loan.step .loanShr).append vh₀_l).step .loanShr).append vh₁_l =
        (h_loan.step .loanShr).append vh_l := by
      rw [Hole.append_step_append_priv, ← hvh_l_eq]
    have hinShr₀ : h₀_r.insideSharedValue = Bool.true := by
      rw [h₀_eq]; exact Hole.insideSharedValue_step_loanShr_append h_loan vh₀
    exact ⟨(h_loan.step .loanShr).append vh₀_l, ℓ_l_in, w_l, vh₁_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inr (Or.inr ⟨hinShr₀, hsp⟩), hlook₀_l, hrew_w₁.pathLift_right hpl₁, hnotStep_vh,
      h_hole_eq ▸ hlook_l, himm_l, hloan_l, h_hole_eq ▸ hupd_l, hval⟩

theorem sharedBorrow_reborrowSharedLoan_keep_step
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hnot_pos : ¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId))
    (hnot_fresh : h_r.absId? ≠ some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r) :
    ∃ h₀_l ℓ_l₀ w_l vh_l v_l v'_l ℓ_l Ω'_l,
      ((h₀_r = h_loan ∧ ℓ_b = ℓ₁ ∧ h₀_l = h_loan ∧ ℓ_l₀ = ℓ₀ ∧ w_l = v) ∨
       (h₀_l = h₀_r ∧ ℓ_l₀ = ℓ_b) ∨
       (h₀_r.insideSharedValue = Bool.true ∧ ((ℓ_l₀ = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l₀, ℓ_b) ∈ splits))) ∧
      Ω_l.lookup h₀_l = some (.loanShr ℓ_l₀ w_l) ∧
      Val.RPathLift w_l w_r vh vh_l ∧
      (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
      Ω_l.lookup ((h₀_l.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update ((h₀_l.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  have hrel := StateRel.reborrowSharedLoan (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits
  have hΩ_end := hrel.preserves_wf hΩ_l
  have hne_step : ∀ h' : Hole, h_r ≠ h'.step .loanShr :=
    Hole.ne_step_loanShr_of_lookup_resolvePlace hΩ_end hres_r hlook_r
  have hnotStep_vh : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr :=
    ValHole.step_ne_loanShr_of_ne_step heq_hr hne_step
  have hnotNew₀ : h₀_r.absId? ≠ some absId := by
    rwa [heq_hr, Hole.absId?_append_priv, Hole.absId?_step_priv] at hnot_fresh
  have hlook₀_end : Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
    rwa [State.lookup_pushAbs_of_absId?_ne_priv hnotNew₀] at hlook₀_r
  obtain ⟨u_mid, hlook_mid, hrew_mid⟩ := hrewSplits.lookup_borrowRewrite_back hlook₀_end
  obtain ⟨u₁, hlook₀_1, hrew₁⟩ := hrew.lookup_borrowRewrite_back hlook_mid
  obtain ⟨w₁, rfl, hrew_w₁⟩ := (hrew₁.trans hrew_mid).loanShr_inv_right
  have hlook₁_loan : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  obtain ⟨u_mid_loan, hlook₂_loan, hrew_loan₁⟩ := hrew.lookup_borrowRewrite_forward hlook₁_loan
  obtain ⟨u_r_loan, hlook_r_loan, hrew_loan₂⟩ := hrewSplits.lookup_borrowRewrite_forward hlook₂_loan
  obtain ⟨w_r_loan, rfl, hrew_vf⟩ := (hrew_loan₁.trans hrew_loan₂).loanShr_inv_left
  have hnotNew_loan : h_loan.absId? ≠ some absId :=
    Hole.absId?_ne_of_lookup_of_freshAbsId hloan hfreshAbs
  have hlook_push_loan :
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_loan =
        some (.loanShr ℓ₁ w_r_loan) := by
    rw [State.lookup_pushAbs_of_absId?_ne_priv hnotNew_loan, hlook_r_loan]
  have hpref_or_eq : h_r = h_loan ∨ (h_loan.IsPrefixOf h_r ∧ h_r ≠ h_loan) := by
    by_cases heq : h_r = h_loan
    · exact Or.inl heq
    · by_cases hpref : h_loan.IsPrefixOf h_r
      · exact Or.inr ⟨hpref, heq⟩
      · by_cases hpref_r : h_r.IsPrefixOf h_loan
        · exact False.elim (hnot_pos ⟨Or.inr ⟨hpref_r, heq⟩, hnot_fresh⟩)
        · exact False.elim (hnot_pos ⟨Or.inl ⟨hpref, hpref_r⟩, hnot_fresh⟩)
  rcases hpref_or_eq with rfl | ⟨hpref, hne_hr⟩
  · rw [hlook_push_loan] at hlook_r
    injection hlook_r with hEq_vr; subst hEq_vr
    rcases hloan_r with ⟨w_r', hEq_loan, rfl⟩ | ⟨hnotLoan_r, _, _⟩
    · injection hEq_loan with hEq_ℓ hEq_w; subst hEq_ℓ hEq_w
      have huniq_r := hΩ_end.allUniqueAbs.uniqueAbsIn h_r
      have hupd_r_self := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_push_loan
      rw [hupd_r_self] at hupd_r
      injection hupd_r with hEq_r; subst hEq_r
      obtain ⟨w_l, hlook₀_l, hsub_l, hw_upd⟩ :=
        State.lookup_update_step_loanShr_append_inv
          (heq_hr ▸ hloan) (heq_hr ▸ hupd) hlook₀_1
      have hlook_w₁ : w₁.lookup vh = some (.loanShr ℓ₁ v_fresh) := Val.lookup_of_update hw_upd
      have hpl₁ : Val.RPathLift w_l w₁ vh vh :=
        Val.RPathLift.of_update_loanShr_not_inside hsub_l hw_upd hpart.sizeof_fresh_eq_priv hlook_w₁
          (ValHole.ne_step_append_self vh .loanShr)
      have hpl : Val.RPathLift w_l w_r vh vh := hrew_w₁.pathLift_right hpl₁
      have himm_l : (Val.loanShr ℓ₀ v).canTakeImmBor = Bool.true := hpart.canTakeImmBor_left_priv
      have hupd_l : Ω_l.update h_r (.loanShr ℓ₀ v) = some Ω_l :=
        State.update_self_of_lookup_uniqueAbsIn huniq hloan
      have hval := reborrowSL_valStateRel_01 (regions := regions) hΩ_l.noMixedLoans
        hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      exact ⟨h₀_r, ℓ_b, w_l, vh, .loanShr ℓ₀ v, .loanShr ℓ₀ v, ℓ₀, Ω_l,
        Or.inr (Or.inl ⟨rfl, rfl⟩), hlook₀_l, hpl, hnotStep_vh,
        heq_hr ▸ hloan, himm_l, Or.inl ⟨v, rfl, rfl⟩, heq_hr ▸ hupd_l, hval⟩
    · exact False.elim (hnotLoan_r ℓ₁ w_r_loan rfl)
  · obtain ⟨vh_full, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpref
    rcases Hole.ValHole.cases_head vh_full with rfl | ⟨δ₀, vh_f, rfl⟩
    · exact False.elim (hne_hr rfl)
    · rw [Hole.append_prepend] at hlook_r heq_hr hres_r hupd_r hne_step hnot_fresh
      have hδ₀ : δ₀ = .loanShr := ValStep.eq_loanShr_of_lookup_step_append hlook_push_loan hlook_r
      subst hδ₀
      exact sharedBorrow_reborrowSharedLoan_keep_step_sub hΩ_l hloan hpart hfreshLoan hfreshAbs
        hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
        hlook_r hloan_r hupd_r heq_hr hne_step hnotStep_vh hlook₀_1 hrew_w₁ hlook₁_loan hlook_push_loan hrew_vf

theorem sharedBorrow_reborrowSharedLoan_keep
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {r₀ : HoleRoot} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hnot_pos : ¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId))
    (hnot_fresh : h_r.absId? ≠ some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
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
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  obtain ⟨h₀_l, ℓ_l₀, w_l, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      hcases, hlook₀_l, hpl, hnotStep, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
    sharedBorrow_reborrowSharedLoan_keep_step hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr hnot_pos hnot_fresh hlook₀_r hlook_vh
  refine ⟨(h₀_l.step .loanShr).append vh_l, v_l, v'_l, ℓ_l, Ω'_l,
    ?_, hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  rcases hcases with ⟨rfl, hℓ_b, rfl, hℓ_l₀, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hinShr₀, hsp⟩
  · subst hℓ_b; subst hℓ_l₀
    exact resolve_of_horigin_top_loan to_lift hnotStep hlook_vh hloan
      hfreshLoan hfreshSplits hneSplits (Or.inr rfl) (Or.inl rfl) hpl horigin
  · exact resolve_of_horigin_existing_loan to_lift hnotStep hlook_vh
      hfreshLoan hfreshSplits hlook₀_l hpl horigin
  · rcases horigin with ⟨_, _, hinShr_false, _⟩ | ⟨ℓ_l_orig, hR, hany⟩
    · rw [hinShr₀] at hinShr_false; cases hinShr_false
    · have hne_1 : ℓ_l₀ ≠ ℓ₁ := (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l hfreshLoan).symm
      have hne_sp : ∀ q ∈ splits, ℓ_l₀ ≠ q.2 :=
        fun q hq => (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l (hfreshSplits q hq)).symm
      have hℓ_eq : ℓ_l_orig = ℓ_l₀ :=
        reborrowLoanRel_eq_of_step_priv hnodupSplits hneSplits (hsp.imp And.left id) hne_1 hne_sp hR
      subst hℓ_eq
      exact hany h₀_l w_l vh_l hlook₀_l (to_lift hpl hlook_vh hnotStep)

theorem sharedBorrow_reborrowSharedLoan_inside
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {r₀ : HoleRoot} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hnot_pos : ¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId))
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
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
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r := by
  by_cases h_fresh : h_r.absId? = some absId
  · exact sharedBorrow_reborrowSharedLoan_fresh to_lift hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr h_fresh hlook₀_r hlook_vh horigin
  · exact sharedBorrow_reborrowSharedLoan_keep to_lift hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr hnot_pos h_fresh hlook₀_r hlook_vh horigin

end LeanDev.LLBCSharp
