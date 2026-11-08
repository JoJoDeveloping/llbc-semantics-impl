/-
  Bridges between the `State`-level refinement `StateRel` (bootstrap copy in
  `LLBCPlus/ReservedBorrow.lean`), the syntactic HLLC continuation-transforming refinement
  `StateRelHLLC`, and the bundled `EnvState` refinement `StateRelEnv`:

  - `StateRelEnv.toStateRel` / `StateRelHLLC.toStateRel`: forget the HLLC environment /
    continuation data.
  - `StateRel.exists_stateRelEnv_of_wf` / `StateRelHLLC.exists_stateRelEnv_of_wf`: given a
    well-formed bundled source state `⟨Ω₁, ρ₁⟩`, every `State`-level refinement step
    `Ω₁ ≤ Ω₂` lifts to `StateRelEnv ⟨Ω₁, ρ₁⟩ ⟨Ω₂, ρ₂⟩` for some `ρ₂` (no `SemWF` or
    `ContWellTyped` needed, in contrast to `StateRelHLLC.eval_hllc`).
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrow
import LeanDev.LLBCSharp.StateWF.Refinement

namespace LeanDev.LLBCSharp

set_option autoImplicit false

/-! ## 1. Projections to the `State`-level refinement -/

/-- Forget the HLLC environment component of a `StateRelEnv` derivation. -/
theorem StateRelEnv.toStateRel {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    StateRel S₀.Ω S₁.Ω := by
  induction h with
  | refl _ => exact .refl _
  | envEquiv _ _ _ _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh _ _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook _ htoAbs hnodup hfresh => exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty => exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner
      huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner
      huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq => exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq => exact .borrowCongr hv hlook hupd hty huniq

/-- Forget the HLLC continuation data of a `StateRelHLLC` derivation. -/
theorem StateRelHLLC.toStateRel {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : StateRelHLLC Ω₀ Ω₁ k₁ k₀) : StateRel Ω₀ Ω₁ := by
  induction h with
  | refl _ _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook htoAbs hnodup hfresh => exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty => exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner
      huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner
      huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq => exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq => exact .borrowCongr hv hlook hupd hty huniq

/-! ## 2. Lifting `StateRel` to `StateRelEnv` on well-formed bundled states -/

private theorem plainVal_no_bot_bor' {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.hasNoBotLoanMutIgnored = Bool.true ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBotLoanMutIgnored, Val.containsBorrowShrRes]

private theorem isAnonClearable_no_sym_bor' {v : Val} (hc : v.isAnonClearable = Bool.true) :
    (∀ σ, v.containsSym σ = Bool.false) ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsSym, Val.containsBorrowShrRes]

private theorem insideSharedValue_false_of_not_insideBorrowed' {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    cases δ <;> simp [Hole.insideSharedValue, ValStep.isShared, ValStep.isBorrowed, ih hb.2] at hb ⊢

private theorem evalVal_of_findSharedLoanVal?_all_eq' {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    {z : Val} {out : Option HLLC.Val} (hev : EvalVal Ω₁ ρ₁ z out) :
    EvalVal Ω₂ ρ₂ z out :=
  (hev.congr_findSharedLoanVal?_eq hfind).congr_sym_all hsym

/-- Existence of `RefreshHoleRootEnv` after relocating a value from hole `h` into a fresh anonymous
variable, provided the post-state is well-formed and shared-loan lookups are unchanged. -/
private theorem refreshHoleRootEnv_exists_of_relocate' {S_l : EnvState} {Ω₂ : State}
    (hS : S_l.WF) (hWF₂ : Ω₂.WF) (huniq₂ : Ω₂.UniqueLoanShr) (h : Hole) (ρ_in : HLLCEnv)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ_in.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) :
    ∃ ρ', RefreshHoleRootEnv Ω₂ h ρ_in ρ' := by
  cases hr : h.rootIdent? with
  | none => exact ⟨ρ_in, .noneRoot hr⟩
  | some id_r =>
    obtain ⟨ρ', href⟩ := RefreshIdentEnv.exists Ω₂ id_r ρ_in (fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ (fun ℓ hc => by
        have hbor₂ := containsBorrowShrRes_of_lookup (h := .id id_r) hw hc
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (huniq₂ ℓ)
          (hWF₂.borrowShrResHasLoan ℓ hbor₂)
        obtain ⟨hv_z, hev₁⟩ := hS.evalVal_of_findSharedLoanVal? ((hfind ℓ).symm.trans hf₂)
        exact ⟨z, some hv_z, hf₂, evalVal_of_findSharedLoanVal?_all_eq' hfind hsym hev₁⟩))
    exact ⟨ρ', .someRoot hr href⟩

/-- Every `State`-level refinement step from a well-formed bundled state `⟨Ω₁, ρ₁⟩` lifts to a
`StateRelEnv` step into some target environment `ρ₂` (no `SemWF` / `ContWellTyped` required). -/
theorem StateRel.exists_stateRelEnv_of_wf {Ω₁ Ω₂ : State} (hrel : StateRel Ω₁ Ω₂)
    {ρ₁ : HLLCEnv} (hS₁ : EnvState.WF { Ω := Ω₁, ρ := ρ₁ }) :
    ∃ ρ₂ : HLLCEnv, StateRelEnv { Ω := Ω₁, ρ := ρ₁ } { Ω := Ω₂, ρ := ρ₂ } := by
  induction hrel generalizing ρ₁ with
  | refl _ => exact ⟨ρ₁, .refl _⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    obtain ⟨ρ_mid, hr₀₁⟩ := ih₀₁ hS₁
    obtain ⟨ρ₂, hr₁₂⟩ := ih₁₂ (hr₀₁.preserves_wf hS₁)
    exact ⟨ρ₂, hr₀₁.trans hr₁₂⟩
  | @toSymbolic Ω_l Ω_r h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    obtain ⟨hno, hnob⟩ := plainVal_no_bot_bor' hplain
    obtain ⟨hv, hev⟩ := hS₁.evalVal_some hno
      (fun σ' hs => hS₁.sym_bound σ' (fun hf => hf (EnvState.containsSym_of_lookup hlook hs)))
      (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    exact ⟨_, .toSymbolic (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hplain hfresh hupd hev hsize hty huniq⟩
  | @moveValue Ω_l Ω_m h v u τ hlook hnoOuter hnotBor hnotAbs hupd hfresh hsize hnotBot hty =>
    obtain ⟨hv?, heval⟩ := hS₁.exists_evalHoleOrVal h v
      (fun ℓ hb => containsBorrowShrRes_of_lookup hlook hb)
    obtain ⟨e_v, he_v⟩ := heval.toHoleOrValToExprHLLC
    have hhllc := StateRelHLLC.moveValue (k_r := .val (.lit .unit)) hlook hnoOuter hnotBor hnotAbs
      hupd hfresh he_v hsize hnotBot hty
    obtain ⟨ρ₂, href⟩ := refreshHoleRootEnv_exists_of_relocate' hS₁
      (hhllc.preserves_wf hS₁.wf_Ω)
      (hhllc.preserves_uniqueLoanShr hS₁.wf_Ω.allUniqueAbs hS₁.uniqueLoanShr)
      h (ρ₁.setOpt (anonVar u) hv?)
      (fun ℓ => findSharedLoanVal?_hole_relocate hS₁.wf_Ω.allUniqueAbs hS₁.uniqueLoanShr
        (insideSharedValue_false_of_not_insideBorrowed' hnotBor) hlook hupd hfresh rfl
        (Nat.le_refl _) rfl)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ₁ (anonVar_ne_symVar u σ).symm hv?)
    exact ⟨ρ₂, .moveValue (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hnoOuter hnotBor hnotAbs hupd hfresh
      heval href hsize hnotBot hty⟩
  | @toAbs Ω_l u v As hlook htoAbs hnodup hfresh =>
    have hsrc : ∃ e_s, ToAbsSourceExpr Ω_l ρ₁ u v e_s := by
      cases hlk : ρ₁.lookup? (anonVar u) with
      | some hv => exact ⟨_, .bound hlk⟩
      | none =>
        cases hbot : v.isBot with
        | true => exact ⟨_, .unbound hbot hlk⟩
        | false =>
          obtain ⟨hv_u, hlk_u, _⟩ := hS₁.val_coherent (.unnamed u) v hlook hbot
          have hlk_u' : ρ₁.lookup? (anonVar u) = some hv_u := hlk_u
          rw [hlk] at hlk_u'
          cases hlk_u'
    obtain ⟨e_s, hs_u⟩ := hsrc
    obtain ⟨ρ_out, htoEnv⟩ := htoAbs.exists_env e_s (ρ₁.erase (anonVar u)) 0
    exact ⟨ρ_out, .toAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hs_u htoEnv hnodup hfresh⟩
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact ⟨_, .mergeAbs (S_l := { Ω := _, ρ := ρ₁ }) hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁
      hfreshAbs hnoDupShr hnoDupMut⟩
  | clearAbs hA hempty huniq => exact ⟨_, .clearAbs (S_l := { Ω := _, ρ := ρ₁ }) hA hempty huniq⟩
  | @freshMutLoan Ω_l Ω_m h v ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    obtain ⟨hv?, heval⟩ := hS₁.exists_evalHoleOrVal h v
      (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook hb)
    obtain ⟨e_v, he_v⟩ := heval.toHoleOrValToExprHLLC
    have hhllc := StateRelHLLC.freshMutLoan (k_r := .val (.lit .unit)) hlook hfreshLoan hupd
      hfreshAnon he_v hsize hnotInShr hnotInAbs hty
    obtain ⟨ρ₂, href⟩ := refreshHoleRootEnv_exists_of_relocate' hS₁
      (hhllc.preserves_wf hS₁.wf_Ω)
      (hhllc.preserves_uniqueLoanShr hS₁.wf_Ω.allUniqueAbs hS₁.uniqueLoanShr)
      h (initFreshMutLoanRootEnv h v τ (ρ₁.setOpt (anonVar u) hv?))
      (fun ℓ' => findSharedLoanVal?_hole_relocate hS₁.wf_Ω.allUniqueAbs hS₁.uniqueLoanShr
        hnotInShr hlook hupd hfreshAnon rfl (Nat.le_refl _) rfl)
      (fun σ => (initFreshMutLoanRootEnv_lookup?_symVar h v τ _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (anonVar_ne_symVar u σ).symm hv?))
    exact ⟨ρ₂, .freshMutLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan hupd hfreshAnon heval
      href hsize hnotInShr hnotInAbs hty⟩
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact ⟨ρ₁, .freshSharedLoan (S_l := { Ω := _, ρ := ρ₁ }) hlook hfreshLoan hupd hnotLoanShr
      huniq hnotStepShr hcan⟩
  | @reborrowMutBorrow Ω_l Ω_m h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    obtain ⟨hv?, heval⟩ := hS₁.exists_evalHoleOrVal h v (fun ℓ' hb =>
      containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
    exact ⟨_, .reborrowMutBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan hupd hfreshAnon
      heval hsize huniq hty⟩
  | @freshSharedBorrow Ω_l h ℓ v u τ hlook hfreshAnon hty =>
    obtain ⟨hv?, heval⟩ := hS₁.exists_evalHoleOrVal h v (fun ℓ' hb =>
      containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
    exact ⟨_, .freshSharedBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshAnon heval hty⟩
  | @reborrowSharedLoan Ω_l Ω_m₁ Ω_m₂ Ω_m₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨hv?, heval⟩ := hS₁.exists_evalHoleOrVal h_loan v (fun ℓ' hb =>
      containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
    exact ⟨_, .reborrowSharedLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) (regions := regions) hlook hpart
      hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact ⟨ρ₁, .absEndSharedLoan (S_l := { Ω := _, ρ := ρ₁ }) hinAbs hlook hnoBor hupd hfreshLoan
      huniq⟩
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact ⟨ρ₁, .absEndDupSharedBorrow (S_l := { Ω := _, ρ := ρ₁ }) hA hvals hloan huniq⟩
  | @reborrowSharedBorrow Ω_l Ω_m₁ Ω_m₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨hv?, heval⟩ := hS₁.exists_evalHoleOrVal h_loan v (fun ℓ' hb =>
      containsBorrowShrRes_of_lookup hloan (by simpa [Val.containsBorrowShrRes] using hb))
    exact ⟨_, .reborrowSharedBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) (regions := regions) hloan hpart
      hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits⟩
  | absClearValue hA hplain hvals huniq =>
    exact ⟨ρ₁, .absClearValue (S_l := { Ω := _, ρ := ρ₁ }) hA hplain hvals huniq⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨ρ₁, .absDeconstructPair (S_l := { Ω := _, ρ := ρ₁ }) hA hvals hplain₀ hplain₁ huniq⟩
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact ⟨ρ₁, .absDeconstructSum (S_l := { Ω := _, ρ := ρ₁ }) hA hw hvals hplain huniq⟩
  | @anonValue Ω_l u v hfreshAnon hclear =>
    obtain ⟨hnosym, hnob⟩ := isAnonClearable_no_sym_bor' hclear
    obtain ⟨hv, hevd⟩ := hS₁.evalValDefault_some (v := v)
      (fun σ hs => by rw [hnosym σ] at hs; cases hs)
      (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    exact ⟨_, .anonValue (S_l := { Ω := Ω_l, ρ := ρ₁ }) hfreshAnon hclear hevd⟩
  | absPerm hA hperm huniq => exact ⟨_, .absPerm (S_l := { Ω := _, ρ := ρ₁ }) hA hperm huniq⟩
  | substLoan hfresh hvalid => exact ⟨ρ₁, .substLoan (S_l := { Ω := _, ρ := ρ₁ }) hfresh hvalid⟩
  | botCongr hlook hupd hty huniq =>
    exact ⟨ρ₁, .botCongr (S_l := { Ω := _, ρ := ρ₁ }) hlook hupd hty huniq⟩
  | borrowCongr hv hlook hupd hty huniq =>
    exact ⟨ρ₁, .borrowCongr (S_l := { Ω := _, ρ := ρ₁ }) hv hlook hupd hty huniq⟩

/-- `StateRelHLLC` variant of `StateRel.exists_stateRelEnv_of_wf`. -/
theorem StateRelHLLC.exists_stateRelEnv_of_wf {Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr}
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁) {ρ₁ : HLLCEnv} (hS₁ : EnvState.WF { Ω := Ω₁, ρ := ρ₁ }) :
    ∃ ρ₂ : HLLCEnv, StateRelEnv { Ω := Ω₁, ρ := ρ₁ } { Ω := Ω₂, ρ := ρ₂ } :=
  hrel.toStateRel.exists_stateRelEnv_of_wf hS₁

/-- Bundled form of `StateRel.exists_stateRelEnv_of_wf`. -/
theorem StateRel.exists_envState_of_wf {S₁ : EnvState} {Ω₂ : State}
    (hrel : StateRel S₁.Ω Ω₂) (hS₁ : S₁.WF) :
    ∃ S₂ : EnvState, S₂.Ω = Ω₂ ∧ StateRelEnv S₁ S₂ := by
  rcases S₁ with ⟨Ω₁, ρ₁⟩
  obtain ⟨ρ₂, h⟩ := hrel.exists_stateRelEnv_of_wf hS₁
  exact ⟨_, rfl, h⟩

end LeanDev.LLBCSharp
