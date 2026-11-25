import LeanDev.LLBCSharp.IrisWP.StateRelReborrowBorrow

/-!
# Complete, Hook-Free Soundness of `StateRelITree` (`StateRelComplete`)

Assembles unconditional `stateRelITree_sound` from `StateRelSound`,
`stateRel_reborrowSharedLoan_general`, and `stateRel_reborrowSharedBorrow_general`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-- Complete, hook-free soundness of `StateRelITree` on `OwnStateFrameAt`. -/
theorem stateRelITree_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hwf : ReorgWF Ω_l ρ) :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  induction hrel generalizing ρ with
  | refl _ _ =>
    unfold LLBC.Iris.LUpd
    iintro Hfr Hwp Hth; imodintro; isplitl [Hth]; · iexact Hth
    iexists ρ; isplitl []; · ipureintro; exact hwf
    · iframe Hfr Hwp
  | @trans Ω₀ Ω₁ Ω₂ k₀ k₁ k₂ h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    unfold LLBC.Iris.LUpd
    iintro Hfr Hwp Hth
    have ih1 := ih₀₁ hwf
    unfold LLBC.Iris.LUpd at ih1
    imod ih1 $$ Hfr Hwp Hth with ⟨Hth, %ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
    have ih2 := ih₁₂ hwf₁
    unfold LLBC.Iris.LUpd at ih2
    iapply ih2 $$ Hfr₁ Hwp₁ Hth
  | @toSymbolic Ω_l _ h v σ τ k_r f_v hlook hplain hfresh hupd he hsize hty huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_toSymbolic_sound hwf hlook hplain hfresh hupd he hsize hty huniq) $$ Hfr Hwp
  | @moveValue Ω_l _ h v u τ k_r f_v hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    exact stateRel_moveValue_sound hwf hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnodup hfresh =>
    exact stateRel_toAbs_sound hsub hwf hlook htoAbs hnodup hfresh
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_mergeAbs_sound hwf hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc) $$ Hfr Hwp
  | @clearAbs Ω_l A k_r hA hempty huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_fupd_to_wp (stateRel_clearAbs_sound hwf hA hempty huniq)) $$ Hfr Hwp
  | @freshMutLoan Ω_l _ h v ℓ τ u k_r f_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr =>
    iintro Hfr Hwp
    cases h <;> iapply (stateRel_freshMutLoan_sound hwf hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr
      hnotInAbs hty hhasAddr) $$ Hfr Hwp
  | @freshSharedLoan Ω_l _ h v ℓ k_r hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs
      hhasAddr =>
    refine frame_LUpd_to_wp ?_
    iintro Hfr
    iapply (stateRel_freshSharedLoan_sound hwf hlook hfreshLoan hupd hnotLoanShr huniq
      hnotStepShr hcan hnotInAbs hnotInShr hhasAddr)
    iexact Hfr
  | @reborrowMutBorrow Ω_l _ h ℓ₀ ℓ₁ v τ u k_r f_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr
      hnotInAbs =>
    exact stateRel_reborrowMutBorrow_sound hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInAbs
      hnotInShr
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r f_v hlook hfreshAnon he hty =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_freshSharedBorrow_sound hwf hlook hfreshAnon he hty) $$ Hfr Hwp
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r f_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact stateRel_reborrowSharedLoan_general hwf hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | @absEndSharedLoan Ω_l Ω_r h ℓ v k_r _ hlook hnoBor hupd _ huniq =>
    refine frame_LUpd_to_wp ?_
    iintro Hfr; iapply (reorg_endSharedLoan_sound hsub hwf hlook hnoBor hupd huniq); iexact Hfr
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf k_r hA hvals hloan huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absEndDupSharedBorrow_sound hwf hA hvals hloan huniq)) $$ Hfr Hwp
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r f_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits =>
    exact stateRel_reborrowSharedBorrow_general hwf hloan hpart hfreshLoan hfreshAbs hupd hrew he
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | @absClearValue Ω_l A v pre suf k_r hA hplain hvals huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absClearValue_sound hwf hA hplain hvals huniq)) $$ Hfr Hwp
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf k_r hA hvals hplain₀ hplain₁ huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absDeconstructPair_sound hwf hA hvals hplain₀ hplain₁ huniq)) $$ Hfr Hwp
  | @absDeconstructSum Ω_l A w v τ pre suf k_r hA hw hvals hplain huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absDeconstructSum_sound hwf hA hw hvals hplain huniq)) $$ Hfr Hwp
  | @anonValue Ω_l u v k_r f_v hfreshAnon hclear he =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_anonValue_sound hwf hfreshAnon hclear he) $$ Hfr Hwp
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_absPerm_sound hwf hA hperm huniq) $$ Hfr Hwp
  | @substLoan Ω_l ℓ_new ℓ_old k_r hfresh hvalid =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_substLoan_sound hwf hfresh hvalid)) $$ Hfr Hwp
  | @botCongr Ω_l _ h τ₁ τ₂ k_r hlook hupd hty huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_fupd_to_wp (stateRel_botCongr_sound hwf hlook hupd hty huniq)) $$ Hfr Hwp
  | @borrowCongr Ω_l _ h ℓ τ₁ τ₂ v₁ v₂ k_r hv hlook hupd hty huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_fupd_to_wp (stateRel_borrowCongr_sound hwf hv hlook hupd hty huniq)) $$ Hfr Hwp
  | @congr _ _ _ _ _ _ heq ih =>
    rw [heq ρ]
    exact ih hwf

end LeanDev.LLBCSharp.IrisWP
