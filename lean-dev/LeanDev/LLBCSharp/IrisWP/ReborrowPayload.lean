import LeanDev.LLBCSharp.IrisWP.SharedReborrowBase

/-!
# Reborrow payload base (`ReborrowPayload`)

Small shared definitions for the payload transformations of the general shared reborrows:
- `movedOnly`: restriction of a fraction map to the nested loans moved fully to the keep side;
- `OwnShrPayload.fl_dom`: the issued-loan map of a payload is supported on its nested loans.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-- Restriction of `F` to the loans that a `SharedReborrowVal` moves fully to the keep side
    (`loanShr_keep`): loans not occurring in `v_f` and not involved in a split. -/
def movedOnly (v_f : Val) (splits : List (Loan × Loan)) (F : FracMap) : FracMap :=
  fun ℓ => if v_f.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
    then none else F ℓ

section FlDom

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- The issued-loan map `fl` of `OwnShrPayload` is supported on the nested loans of the value. -/
theorem OwnShrPayload.fl_dom {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} :
    ∀ (w : Val) {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {u : LLBC.Val} {hv : DataVal},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl w u hv S_sym ⊢
        ⌜∀ ℓ, (fl ℓ).isSome = Bool.true → w.containsLoanShr ℓ = Bool.true⌝ := by
  intro w
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro q a fb fl u hv
    dsimp only [OwnShrPayload]
    iintro H
    first
      | (icases H with ⟨%hp, _⟩; ipureintro; intro ℓ hs; rw [hp.2.2.2] at hs; simp at hs)
      | (icases H with ⟨%τ, %hp, _⟩; ipureintro; intro ℓ hs; rw [hp.2.2.2] at hs; simp at hs)
      | (icases H with ⟨%q', %a_pl, %u_pl, %hv_s, %hp, _⟩; ipureintro; intro ℓ hs;
          rw [hp.2.2.2.2] at hs; simp at hs)
      | (icases H with ⟨%hp, _⟩; ipureintro; intro ℓ hs; rw [hp.2.2.2.2] at hs; simp at hs)
      | (icases H with ⟨%hp, _⟩; ipureintro; intro ℓ hs; rw [hp.2.2.2.2.2] at hs; simp at hs)
      | (icases H with ⟨%_, %hp, _⟩; ipureintro; intro ℓ hs; rw [hp.2.2.2.2.2.2] at hs; simp at hs)
  | pair v₀ v₁ ih₀ ih₁ =>
    intro q a fb fl u hv
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    obtain ⟨-, -, -, rfl⟩ := hp
    icases ih₀ $$ H₀ with %h₀
    icases ih₁ $$ H₁ with %h₁
    ipureintro; intro ℓ hs
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    rcases hs with hs | hs
    · exact .inl (h₀ ℓ hs)
    · exact .inr (h₁ ℓ hs)
  | left v _ ih | right v _ ih =>
    intro q a fb fl u hv
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ', %hv₀, _, _, H, _⟩
    icases ih $$ H with %h
    ipureintro; intro ℓ hs; simpa [Val.containsLoanShr] using h ℓ hs
  | borrowMut _ v ih =>
    intro q a fb fl u hv
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %u₀, _, _, _, H⟩
    icases ih $$ H with %h
    ipureintro; intro ℓ hs; simpa [Val.containsLoanShr] using h ℓ hs
  | loanShr ℓ₀ v ih =>
    intro q a fb fl u hv
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %u₀, %fl_in, %hp, _, H⟩
    obtain ⟨-, -, -, rfl⟩ := hp
    icases ih $$ H with %h
    ipureintro; intro ℓ hs
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq]
    rcases hs with hs | hs
    · left; by_cases he : ℓ = ℓ₀
      · exact he
      · simp [FracMap.single, he] at hs
    · exact .inr (h ℓ hs)

end FlDom

end LeanDev.LLBCSharp.IrisWP
