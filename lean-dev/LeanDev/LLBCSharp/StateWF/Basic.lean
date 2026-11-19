/-
  Well-Formedness Invariants (`State.WF` / `StateWF` and `EnvState.WF` / `EnvStateWF`)
  on LLBC+ / LLBC# / Bundled HLLC States and Statements of Preservation & Inhabitation.
-/
import LeanDev.LLBCSharp.StateWF.BasicBase
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.LLBCSharp.Basic.Semantics

namespace LeanDev.LLBCSharp

/-- Bundled state well-formedness invariant on `EnvState = (Ω, ρ)`:
    combines `S.RhoWF`, `S.Ω.WF`, `S.Ω.UniqueLoanShr`, `S.Ω.LoanShrClean`,
    and `S.ValCoherent`. -/
structure EnvState.WF (S : EnvState) : Prop extends S.RhoWF where
  wf_Ω : S.Ω.WF
  uniqueLoanShr : S.Ω.UniqueLoanShr
  loanShrClean : S.Ω.LoanShrClean
  val_coherent : S.ValCoherent

/-- Alias for `EnvState.WF.val_coherent`. -/
abbrev EnvState.WF.valCoherent {S : EnvState} (h : S.WF) : S.ValCoherent :=
  h.val_coherent

/-- Alias for `EnvState.WF`. -/
abbrev EnvStateWF (S : EnvState) : Prop := S.WF

/-! ## Basic Congruence and Inhabitation / Preservation of `EnvState.WF` -/

theorem EvalVal.congr_findSharedLoanVal?_eq {Ω₁ Ω₂ : State} {ρ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (heval : EvalVal Ω₁ ρ v hv?)
    (hfind_eq : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ) :
    EvalVal Ω₂ ρ v hv? := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ ((hfind_eq _).trans hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ ((hfind_eq _).trans hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.congr_findSharedLoanVal?_eq {Ω₁ Ω₂ : State} {ρ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (heval : EvalValWithPrev Ω₁ ρ v prev? hv?)
    (hfind_eq : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ) :
    EvalValWithPrev Ω₂ ρ v prev? hv? := by
  induction heval with
  | lit l p => exact .lit l p
  | rawPtr bi off τ p => exact .rawPtr bi off τ p
  | sym σ τ p => exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hf hev =>
    exact .borrowShr τ p ((hfind_eq _).trans hf) (hev.congr_findSharedLoanVal?_eq hfind_eq)
  | borrowRes τ p hf hev =>
    exact .borrowRes τ p ((hfind_eq _).trans hf) (hev.congr_findSharedLoanVal?_eq hfind_eq)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

/-- The empty bundled state `EnvState.empty` satisfies `EnvState.WF` (inhabitation). -/
theorem EnvState.WF.empty : EnvState.empty.WF where
  toRhoWF := EnvState.rhoWF_empty
  wf_Ω := State.WF.empty
  uniqueLoanShr _ := ⟨fun id _ hg => by simp [EnvState.empty] at hg,
    fun _ _ _ _ _ h₁ _ _ => by simp [EnvState.empty] at h₁,
    by simp [EnvState.empty, State.empty, absSumCnt],
    fun ⟨⟨_, _, hg, _⟩, _⟩ => by simp [EnvState.empty] at hg⟩
  loanShrClean := ⟨fun _ _ hg => by simp [EnvState.empty] at hg,
    by simp [EnvState.empty, State.empty, absSumCnt]⟩
  val_coherent _ _ hg _ := by simp [EnvState.empty] at hg

/-- Build `EnvState.WF` for a concrete state given `NoTmpVars` and the concrete invariants. -/
theorem EnvState.WF.of_isConcrete {S : EnvState}
    (hconc : S.isConcrete) (hno : S.ρ.NoTmpVars) (hwf : S.Ω.WF)
    (huniq : S.Ω.UniqueLoanShr) (hclean : S.Ω.LoanShrClean) (hcoh : S.ValCoherent) :
    S.WF where
  toRhoWF := EnvState.rhoWF_of_isConcrete hconc hno
  wf_Ω := hwf
  uniqueLoanShr := huniq
  loanShrClean := hclean
  val_coherent := hcoh

theorem EnvState.RhoWF.erase {S : EnvState} (h : S.RhoWF) (id : Ident) :
    (S.erase id).RhoWF where
  sym_bound σ hnot := by
    apply h.sym_bound σ
    intro hfresh
    apply hnot
    rintro (⟨id', v, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [EnvState.erase, State.erase_apply] at hid'
      split at hid' <;> try contradiction
      exact hfresh (Or.inl ⟨id', v, hid', hcon⟩)
    · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
  abs_bound A hA := h.abs_bound A hA
  no_tmp := h.no_tmp

/-- Setting a loan-free environment identifier to `⊥` preserves `EnvState.WF`. -/
theorem EnvState.WF.set_bot {S : EnvState} (hS : S.WF) (id : Ident) (τ : Ty)
    (hnoLoans : ∀ w, S.Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (S.set id (.bot τ)).WF where
  toRhoWF := hS.toRhoWF.set_bot id τ
  wf_Ω := hS.wf_Ω.set_bot id τ hnoLoans
  uniqueLoanShr ℓ := (hS.uniqueLoanShr ℓ).of_set_zero_general id rfl
  loanShrClean := hS.loanShrClean.of_set_zero_general id rfl
  val_coherent id' w hg hnb := by
    by_cases he : id' = id
    · subst he
      change (S.Ω.set id' (.bot τ)) id' = some w at hg
      rw [State.set_self] at hg; injection hg with hw; subst hw
      simp [Val.isBot] at hnb
    · change (S.Ω.set id (.bot τ)) id' = some w at hg
      rw [State.set_ne _ _ he] at hg
      obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id' w hg hnb
      refine ⟨hv, hlook_ρ, hev.congr_findSharedLoanVal?_eq (fun ℓ => ?_)⟩
      exact State.findSharedLoanVal?_eq_of_set_no_loanShr (hS.uniqueLoanShr ℓ)
        (fun z hz => (hnoLoans z hz ℓ).1) rfl

/-- Erasing a loan-free environment identifier preserves `EnvState.WF`. -/
theorem EnvState.WF.erase {S : EnvState} (hS : S.WF) (id : Ident)
    (hnoLoans : ∀ w, S.Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (S.erase id).WF where
  toRhoWF := hS.toRhoWF.erase id
  wf_Ω := hS.wf_Ω.erase id hnoLoans
  uniqueLoanShr ℓ := (hS.uniqueLoanShr ℓ).of_erase id
  loanShrClean := hS.loanShrClean.of_erase id
  val_coherent id' w hg hnb := by
    change (S.Ω.erase id) id' = some w at hg
    rw [State.erase_apply] at hg; split at hg <;> try contradiction
    obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id' w hg hnb
    refine ⟨hv, hlook_ρ, hev.congr_findSharedLoanVal?_eq (fun ℓ => ?_)⟩
    exact State.findSharedLoanVal?_eq_of_erase_no_loanShr (hS.uniqueLoanShr ℓ)
      (fun z hz => (hnoLoans z hz ℓ).1)

end LeanDev.LLBCSharp
