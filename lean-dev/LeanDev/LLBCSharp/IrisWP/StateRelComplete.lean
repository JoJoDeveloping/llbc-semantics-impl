import LeanDev.LLBCSharp.IrisWP.StateRelReborrowBorrow

/-!
# Complete, Hook-Free Soundness of `StateRelHLLC` (`StateRelComplete`)

Assembles unconditional `stateRelHLLC_sound` from `StateRelSound`,
`stateRel_reborrowSharedLoan_general`, and `stateRel_reborrowSharedBorrow_general`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-- Complete, hook-free soundness of `StateRelHLLC` on `OwnStateFrameAt`. -/
theorem stateRelHLLC_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Ω_l Ω_r : State} {k_r k_l : HLLC.Expr} {ρ : HLLCEnv} {Φ : HLLC.Iris.Post GF}
    (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) (hwf : ReorgWF Ω_l ρ)
    (hk_r : ∀ j, k_r.hasVar (tmpVar j) = Bool.false) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wpM E prog_hllc (k_l.substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_r ρ' ∗
        HLLC.Iris.wpM E prog_hllc (k_r.substMany ρ') Φ := by
  induction hrel generalizing ρ with
  | refl _ _ =>
    iintro Hfr Hwp; imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf
    · iframe Hfr Hwp
  | @trans Ω₀ Ω₁ Ω₂ k₀ k₁ k₂ h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    iintro Hfr Hwp
    imod (ih₀₁ hwf (StateRelHLLC.hasVar_tmpVar_false h₁₂ hk_r)) $$ Hfr Hwp with ⟨%ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
    iapply (ih₁₂ hwf₁ hk_r) $$ Hfr₁ Hwp₁
  | @toSymbolic Ω_l _ h v σ τ k_r e_v hlook hplain hfresh hupd he hsize hty huniq =>
    exact stateRel_toSymbolic_sound hwf hlook hplain hfresh hupd he hsize hty huniq
  | @moveValue Ω_l _ h v u τ k_r e_v hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    exact stateRel_moveValue_sound hsub hwf hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnodup hfresh =>
    exact stateRel_toAbs_sound hsub hwf hk_r hlook htoAbs hnodup hfresh
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc =>
    exact stateRel_mergeAbs_sound hwf hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc
  | @clearAbs Ω_l A k_r hA hempty huniq =>
    exact frame_fupd_to_wp (stateRel_clearAbs_sound hwf hA hempty huniq)
  | @freshMutLoan Ω_l _ h v ℓ τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr =>
    cases h <;> exact stateRel_freshMutLoan_sound hsub hwf hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr
      hnotInAbs hty hhasAddr
  | @freshSharedLoan Ω_l _ h v ℓ k_r hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs
      hhasAddr =>
    exact frame_fupd_to_wp (stateRel_freshSharedLoan_sound hsub hwf hlook hfreshLoan hupd hnotLoanShr huniq
      hnotStepShr hcan hnotInAbs hnotInShr hhasAddr)
  | @reborrowMutBorrow Ω_l _ h ℓ₀ ℓ₁ v τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr
      hnotInAbs =>
    exact stateRel_reborrowMutBorrow_sound hsub hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInAbs
      hnotInShr
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r e_v hlook hfreshAnon he hty =>
    exact stateRel_freshSharedBorrow_sound hwf hlook hfreshAnon he hty
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact stateRel_reborrowSharedLoan_general hsub hwf hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | @absEndSharedLoan Ω_l Ω_r h ℓ v k_r _ hlook hnoBor hupd _ huniq =>
    refine frame_fupd_to_wp ?_
    iintro Hfr; iapply (reorg_endSharedLoan_sound hsub hwf hlook hnoBor hupd huniq); iexact Hfr
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf k_r hA hvals hloan huniq =>
    exact frame_ent_to_wp (stateRel_absEndDupSharedBorrow_sound hwf hA hvals hloan huniq)
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits =>
    exact stateRel_reborrowSharedBorrow_general hsub hwf hloan hpart hfreshLoan hfreshAbs hupd hrew he
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | @absClearValue Ω_l A v pre suf k_r hA hplain hvals huniq =>
    exact frame_ent_to_wp (stateRel_absClearValue_sound hwf hA hplain hvals huniq)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf k_r hA hvals hplain₀ hplain₁ huniq =>
    exact frame_ent_to_wp (stateRel_absDeconstructPair_sound hwf hA hvals hplain₀ hplain₁ huniq)
  | @absDeconstructSum Ω_l A w v τ pre suf k_r hA hw hvals hplain huniq =>
    exact frame_ent_to_wp (stateRel_absDeconstructSum_sound hwf hA hw hvals hplain huniq)
  | @anonValue Ω_l u v k_r e_v hfreshAnon hclear he =>
    exact stateRel_anonValue_sound hwf hfreshAnon hclear he
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    exact stateRel_absPerm_sound hwf hA hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old k_r hfresh hvalid =>
    exact frame_ent_to_wp (stateRel_substLoan_sound hwf hfresh hvalid)
  | @botCongr Ω_l _ h τ₁ τ₂ k_r hlook hupd hty huniq =>
    exact frame_fupd_to_wp (stateRel_botCongr_sound hwf hlook hupd hty huniq)
  | @borrowCongr Ω_l _ h ℓ τ₁ τ₂ v₁ v₂ k_r hv hlook hupd hty huniq =>
    exact frame_fupd_to_wp (stateRel_borrowCongr_sound hwf hv hlook hupd hty huniq)

end LeanDev.LLBCSharp.IrisWP
