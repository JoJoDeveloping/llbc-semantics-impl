import LeanDev.LLBCSharp.IrisWP.StateRelReborrowLoan
import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadKeep
import LeanDev.LLBCSharp.IrisWP.ReborrowKeepBase
import LeanDev.LLBCSharp.IrisWP.ReborrowNodeKeep

/-!
# General soundness of `Le-Reborrow-SharedBorrow` (`StateRelReborrowBorrow`)

Soundness of `StateRelITree.reborrowSharedBorrow` for arbitrary `SharedReborrowVal Ω_l v v_keep v_fresh splits`
(nested shared loans inside the reborrowed value, including split loans). The node `loan^s ℓ₀ v` keeps its
name and becomes `loan^s ℓ₀ v_keep`; the fresh abstraction `{borrow^s ℓ₀, loan^s ℓ₁ v_fresh}` takes over the
loans of `v_fresh`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp


/-- Keep-side analogue of `RblgRen.valMatchesLLBC` (the reborrowed node keeps `v_k`). -/
theorem RblgRen.valMatchesLLBC_keep {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    {u_s : LLBC.Val} {hv_s : DataVal}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hp : ∀ p ∈ pairs, L p.2 = L p.1 ∧ S p.2 = S p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hSℓ : S ℓ₁ = S ℓ₀) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    {w w' : Val} (h : RblgRen ℓ₀ ℓ₁ pairs v v_k w w') :
    ∀ {u : LLBC.Val} {hv : DataVal}, ValMatchesLLBCShr L S ρ w u hv S_sym → ValMatchesLLBCShr L S ρ w' u hv S_sym := by
  induction h with
  | refl => exact id
  | shr hm τ | res hm τ =>
    intro u hv hm'; obtain ⟨u_s', hu, hs⟩ := hm'
    obtain ⟨hL, hS⟩ := hp _ hm
    exact ⟨u_s', by rw [hL]; exact hu, by rw [hS]; exact hs⟩
  | node hrew =>
    intro u hv hm
    obtain ⟨hs, hmv⟩ := hm
    have hhv : hv = hv_s := by
      have := hs.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hhv
    exact ⟨by rw [hSℓ]; exact hs, ValMatchesLLBCShr.of_valRewrites hp hrew
      (SharedReborrowVal.valMatches_keep hpart (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) hSs (fun _ _ => rfl) hmv)⟩
  | pair _ _ ih₀ ih₁ =>
    intro u hv hm; obtain ⟨u₀, u₁, hv₀, hv₁, hu, hhv, h₀, h₁⟩ := hm
    exact ⟨u₀, u₁, hv₀, hv₁, hu, hhv, ih₀ h₀, ih₁ h₁⟩
  | left τ _ ih | right τ _ ih =>
    intro u hv hm; obtain ⟨u₀, τ', hv₀, hu, hsz, hhv, h₀⟩ := hm
    exact ⟨u₀, τ', hv₀, hu, hsz, hhv, ih h₀⟩
  | borrowMut ℓ _ ih =>
    intro u hv hm; obtain ⟨u₀, hu, h₀⟩ := hm; exact ⟨u₀, hu, ih h₀⟩
  | loanShr ℓ _ ih =>
    intro u hv hm; obtain ⟨hs, h₀⟩ := hm; exact ⟨hs, ih h₀⟩

end LeanDev.LLBCSharp.IrisWP
