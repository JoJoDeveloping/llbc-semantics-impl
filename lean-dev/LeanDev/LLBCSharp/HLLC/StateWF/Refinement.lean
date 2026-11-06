/-
  Preservation of `State.WF` and `EnvState.WF` Across HLLC Refinement (`StateRelHLLC`, `StateRelEnv`).
-/
import LeanDev.LLBCSharp.StateWF.Refinement
import LeanDev.LLBCSharp.HLLC.StateWF.Basic

namespace LeanDev.LLBCSharp

/-- Embed an HLLC continuation-transforming refinement step into the base `StateRel`. -/
theorem StateRelHLLC.toStateRel {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (h : StateRelHLLC Ω_l Ω_r k e) : StateRel Ω_l Ω_r := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq =>
    exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty =>
    exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq =>
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ =>
    exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq =>
    exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid =>
    exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq =>
    exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq =>
    exact .borrowCongr hv hlook hupd hty huniq

/-- Forward preservation of `State.WF` under HLLC-translating refinement `StateRelHLLC`. -/
theorem StateRelHLLC.preserves_wf {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hΩ : Ω_l.WF) : Ω_r.WF :=
  hrel.toStateRel.preserves_wf hΩ

/-- Embed an environment-level refinement step into the base `StateRel`. -/
theorem StateRelEnv.toStateRel {S_l S_r : EnvState}
    (h : StateRelEnv S_l S_r) : StateRel S_l.Ω S_r.Ω := by
  induction h with
  | refl => exact .refl _
  | envEquiv => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook _ htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq =>
    exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty =>
    exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq =>
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ =>
    exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq =>
    exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid =>
    exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq =>
    exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq =>
    exact .borrowCongr hv hlook hupd hty huniq

/-- Forward preservation of bundled `EnvState.WF` under `StateRelEnv`. -/
theorem StateRelEnv.preserves_wf {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hS : S_l.WF) : S_r.WF :=
  ⟨hrel.preserves_rhoWF hS.toRhoWF, hrel.toStateRel.preserves_wf hS.wf_Ω⟩

/-- Alias for forward preservation of `EnvState.WF` under `StateRelEnv`. -/
theorem EnvState.WF.of_stateRelEnv {S_l S_r : EnvState}
    (hS : S_l.WF) (hrel : StateRelEnv S_l S_r) : S_r.WF :=
  hrel.preserves_wf hS

end LeanDev.LLBCSharp
