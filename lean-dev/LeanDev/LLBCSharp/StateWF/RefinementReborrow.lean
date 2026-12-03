/-
  ValCoherent Preservation for Shared Reborrows (`reborrowSharedLoan`, `reborrowSharedBorrow`).
-/
import LeanDev.LLBCSharp.StateWF.RefinementBase
import LeanDev.LLBCSharp.StateWF.BasicBase
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.StateWF.RefinementLoanShr

namespace LeanDev.LLBCSharp

/-- Structural leaf-level borrow-loan rewriting along `pairs : List (Loan × Loan)`. -/
inductive ValRewrites (pairs : List (Loan × Loan)) : Val → Val → Prop where
  | lit (l : Lit) : ValRewrites pairs (.lit l) (.lit l)
  | rawPtr (bi off : Nat) (τ : Ty) : ValRewrites pairs (.rawPtr bi off τ) (.rawPtr bi off τ)
  | sym (σ : SymId) (τ : Ty) : ValRewrites pairs (.sym σ τ) (.sym σ τ)
  | symB (σ : SymId) (τ : Ty) : ValRewrites pairs (.symB σ τ) (.symB σ τ)
  | bot (τ : Ty) : ValRewrites pairs (.bot τ) (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) : ValRewrites pairs (.loanMut ℓ τ) (.loanMut ℓ τ)
  | ignored (τ : Ty) : ValRewrites pairs (.ignored τ) (.ignored τ)
  | pair {a₁ b₁ a₂ b₂ : Val} (ha : ValRewrites pairs a₁ a₂) (hb : ValRewrites pairs b₁ b₂) :
      ValRewrites pairs (.pair a₁ b₁) (.pair a₂ b₂)
  | left {v₁ v₂ : Val} (τ : Ty) (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.left v₁ τ) (.left v₂ τ)
  | right {v₁ v₂ : Val} (τ : Ty) (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.right v₁ τ) (.right v₂ τ)
  | borrowMut (ℓ : Loan) {v₁ v₂ : Val} (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr (ℓ : Loan) {v₁ v₂ : Val} (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.loanShr ℓ v₁) (.loanShr ℓ v₂)
  | borrowShr_keep (ℓ : Loan) (τ : Ty) : ValRewrites pairs (.borrowShr ℓ τ) (.borrowShr ℓ τ)
  | borrowRes_keep (ℓ : Loan) (τ : Ty) : ValRewrites pairs (.borrowRes ℓ τ) (.borrowRes ℓ τ)
  | borrowShr_rew {ℓ_a ℓ_b : Loan} (τ : Ty) (hm : (ℓ_a, ℓ_b) ∈ pairs) :
      ValRewrites pairs (.borrowShr ℓ_a τ) (.borrowShr ℓ_b τ)
  | borrowRes_rew {ℓ_a ℓ_b : Loan} (τ : Ty) (hm : (ℓ_a, ℓ_b) ∈ pairs) :
      ValRewrites pairs (.borrowRes ℓ_a τ) (.borrowRes ℓ_b τ)

end LeanDev.LLBCSharp
