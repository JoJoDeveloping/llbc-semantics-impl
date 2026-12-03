import LeanDev.LLBCSharp.IrisWP.ReorgCompleteNestedBase
import LeanDev.LLBCSharp.IrisWP.ReorgSoundEndAbsFinal
import LeanDev.LLBCSharp.IrisWP.ReorgSoundSplitPendingFinal
import LeanDev.LLBCSharp.IrisWP.ReorgNestedWFBridge
import LeanDev.LLBCSharp.IrisWP.ReorgNestedWFBridge2

/-!
# Complete Stage 1b `ReorgITreeM` Soundness (`ReorgCompleteNested`)

Assembles the unconditional Stage 1b `ReorgITreeM` soundness dispatcher
(`reorgITreeM_full_nested_sound` and `reorgNestedSoundProp`) over `NestedReorgBaseWF`,
`OwnStateNestedBaseFrameAt`, and `StateRelCompleteNested.NestedCtxWF` (`UniversalNestedCtxWF`),
covering **all 11** `ReorgITreeM` constructors + `seq`/`none`/`congr`:
- 9 lifted Stage 1a rules + `seq`/`none`/`congr` via `ReorgCompleteNestedBase`
- `.endAbstractionNested` via `ReorgSoundEndAbsFinal.reorg_endAbstractionNested_sound` +
  `ReorgNestedWFBridge` + `ReorgNestedWFBridge2`
- `.splitPendingMutBorrow` via `ReorgSoundSplitPendingFinal.reorg_splitPendingMutBorrow_sound` +
  `ReorgNestedWFBridge` + `ReorgNestedWFBridge2`
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Bridges `NestedReorgBaseWF` ↔ `NestedReorgWF` & `OwnStateNestedBaseFrameAt` ↔ `OwnStateNestedFrameAt` -/

section WFFrameBridge

private theorem nestedCountSym_eq (σ : SymId) (v : Val) :
    nestedCountSym σ v = v.countSym σ := by
  induction v with
  | sym σ' _ | symB σ' _ | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [nestedCountSym, Val.countSym] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [nestedCountSym, Val.countSym, ih₀, ih₁]

private theorem nestedCountLoanMut_eq (ℓ : Loan) (v : Val) :
    nestedCountLoanMut ℓ v = v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' _ | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [nestedCountLoanMut, Val.countLoanMut] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [nestedCountLoanMut, Val.countLoanMut, ih₀, ih₁]

private theorem nestedValContainsSymWithTy_eq (v : Val) (σ : SymId) (τ : Ty) :
    nestedValContainsSymWithTy v σ τ = valContainsSymWithTy v σ τ := by
  induction v with
  | sym _ _ | symB _ _ | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [nestedValContainsSymWithTy, valContainsSymWithTy] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [nestedValContainsSymWithTy, valContainsSymWithTy, ih₀, ih₁]

private theorem atMostOneOf_congr {f g : Val → Nat} {Ω : State}
    (hfg : ∀ v, f v = g v) (h : AtMostOneOf g Ω) : AtMostOneOf f Ω := by
  have hlist : ∀ vs : List Val, listSumCnt f vs = listSumCnt g vs := fun vs => by
    unfold listSumCnt
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [hfg v, ih]
  have habs : ∀ rs : List RegionAbs, absSumCnt f rs = absSumCnt g rs := fun rs => by
    unfold absSumCnt
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hlist a.vals, ih]
  refine ⟨fun id v hg => by simpa [hfg v] using h.1 id v hg,
    fun id₁ id₂ v₁ v₂ hne h₁ h₂ hc => by
      simpa [hfg v₂] using h.2.1 id₁ id₂ v₁ v₂ hne h₁ h₂ (by simpa [hfg v₁] using hc),
    by simpa [habs Ω.abs] using h.2.2.1, ?_⟩
  rintro ⟨⟨id, v, hg, hc⟩, ha⟩
  exact h.2.2.2 ⟨⟨id, v, hg, by simpa [hfg v] using hc⟩, by simpa [habs Ω.abs] using ha⟩

private theorem exists_valContainsAnySymWithTy_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    ∃ τ, valContainsAnySymWithTy v σ τ = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.containsSym, beq_iff_eq] at h
    exact ⟨τ', by simp [valContainsAnySymWithTy, h]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    obtain ⟨τ, hτ⟩ := ih h
    exact ⟨τ, by simpa [valContainsAnySymWithTy] using hτ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨τ, hτ⟩ := ih₀ h₀
      exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
    · obtain ⟨τ, hτ⟩ := ih₁ h₁
      exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases h

private theorem hole_absRoot_of_insideAbs {h : Hole} (hia : h.insideAbs = Bool.true) :
    ∃ absId idx, h.root = .abs absId idx := by
  induction h with
  | id _ => cases hia
  | abs absId idx => exact ⟨absId, idx, rfl⟩
  | step _ _ ih => exact ih hia

/-- Build `NestedReorgWF Ω ρ` from `NestedReorgBaseWF Ω ρ` plus the 3 extra pure fields
    (`absNoNestedRef`, `pendingInSlotNodup`, `pendingOutSlotNodup`). -/
theorem nestedReorgBaseWF_to_nestedReorgWF {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω ρ)
    (habs : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, nestedAbsValNoNestedRef w = Bool.true)
    (hpIn : ∀ A ∈ Ω.abs, A.pendingProjLoansData.Nodup)
    (hpOut : ∀ A ∈ Ω.abs, A.pendingProjBorrowsData.Nodup) :
    NestedReorgWF Ω ρ where
  allUniqueAbs := hwf.wf.allUniqueAbs
  uniqueSym := fun σ =>
    atMostOneOf_congr (nestedCountSym_eq σ) (atMostOneSym_iff.mp (hwf.wf.uniqueSym σ))
  uniqueLoanMut := fun ℓ =>
    atMostOneOf_congr (nestedCountLoanMut_eq ℓ) (atMostOneLoanMut_iff.mp (hwf.wf.uniqueLoanMut ℓ))
  uniqueBorrowMut := fun ℓ => atMostOneBorrowMut_iff.mp (hwf.wf.uniqueBorrowMut ℓ)
  uniqueLoanShr := hwf.uniqueLoanShr
  loanShrClean := hwf.loanShrClean
  envBorrowsHaveLoan := hwf.envBorrowsHaveLoan
  symWT := fun σ τ hc => by
    have hc' : stateContainsSymWithTy Ω σ τ := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, (nestedValContainsSymWithTy_eq v σ τ) ▸ hv⟩
      · exact .inr ⟨A, hA, v, hv, (nestedValContainsSymWithTy_eq v σ τ) ▸ hcv⟩
    exact hwf.symWT σ τ hc'
  absNoNestedRef := habs
  inSlotNodup := hwf.projWF.inSlotNodup
  outSlotNodup := hwf.projWF.outSlotNodup
  keyPresUnique := hwf.projWF.keyPresUnique
  keyPresUniqueAbs := hwf.projWF.keyPresUniqueAbs
  keyPresUniqueLoan := fun A hA ℓ₁ σ τ₁ h₁ ℓ₂ τ₂ h₂ =>
    (hwf.projWF.keyPresUniqueLoan A hA ℓ₁ σ τ₁ h₁ ℓ₂ τ₂ h₂).symm
  noKeyPresInValSyms := fun A hA ℓ σ τ hkp hcon => by
    have hno := hwf.projWF.noKeyPresInValSyms A hA ℓ σ τ hkp
    rcases hcon with ⟨id, v, hg, hs⟩ | ⟨B, hB, hs⟩
    · obtain ⟨τ', hτ'⟩ := exists_valContainsAnySymWithTy_of_containsSym hs
      exact hno ⟨τ', .inl ⟨id, v, hg, hτ'⟩⟩
    · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hs
      obtain ⟨v, hv, hvs⟩ := hs
      obtain ⟨τ', hτ'⟩ := exists_valContainsAnySymWithTy_of_containsSym hvs
      exact hno ⟨τ', .inr ⟨B, hB, v, hv, hτ'⟩⟩
  keyPresHasMoreProjLoans := hwf.projWF.keyPresHasMoreProjLoans
  waitsIrrefl := hwf.waitsOnWF.irrefl
  waitsNodup := hwf.waitsOnWF.nodup
  waitsTargetsExist := hwf.waitsOnWF.targets_exist
  waitsAcyclic := hwf.waitsOnWF.acyclic
  pendingLoanTy := hwf.pendingProjWF.loan_ty
  pendingBorrowTy := hwf.pendingProjWF.borrow_ty
  pendingInSlotNodup := hpIn
  pendingOutSlotNodup := hpOut
  pendingProjWF := hwf.pendingProjWF

private theorem nestedReorgWF_to_stateSymWT {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    (hwf : NestedReorgWF Ω ρ) : StateSymWT Ω ρ := fun σ τ hc => by
  have hc' : nestedStateContainsSymWithTy Ω σ τ := by
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hcv⟩
    · exact .inl ⟨id, v, hg, (nestedValContainsSymWithTy_eq v σ τ).symm ▸ hv⟩
    · exact .inr ⟨A, hA, v, hv, (nestedValContainsSymWithTy_eq v σ τ).symm ▸ hcv⟩
  exact hwf.symWT σ τ hc'

private theorem nestedAbsBorrowMutPayloadOK_eq_absBorrowMutPayloadOK (v : Val) :
    nestedAbsBorrowMutPayloadOK v = absBorrowMutPayloadOK v := by
  induction v <;> simp [nestedAbsBorrowMutPayloadOK, absBorrowMutPayloadOK, *]

private theorem absValNoNestedRef_eq_nestedAbsValNoNestedRef (v : Val) :
    nestedAbsValNoNestedRef v = absValNoNestedRef v := by
  induction v <;>
    simp [nestedAbsValNoNestedRef, absValNoNestedRef,
      nestedAbsBorrowMutPayloadOK_eq_absBorrowMutPayloadOK, *]

private theorem ownStateNestedBaseFrameAt_eq_frame {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext =
      OwnStateNestedFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext :=
  rfl

end WFFrameBridge

/-! ## Section 2: Unconditional 11-Rule `ReorgITreeM` Soundness Dispatcher -/

section ReorgCompleteSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem reorg_nested_LUpd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan}
    {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω₀ Ω₁ : State} {ρ : SemEnv Eff} {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hbase_fin : ∀ ρ' : SemEnv Eff, NestedReorgWF Ω₁ ρ' → NestedReorgBaseWF Ω₁ ρ')
    (hstep : ⊢ OwnStateNestedFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜NestedReorgWF Ω₁ ρ'⌝ ∗
        OwnStateNestedFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  rw [ownStateNestedBaseFrameAt_eq_frame]
  unfold LLBC.Iris.LUpd at hstep ⊢; iintro Hfr Hwp Hth; ihave Hres' := hstep $$ Hfr Hwp Hth
  imod Hres' with ⟨Hth', %ρ', %hwf', Hfr', Hwp'⟩; imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ', ctx; isplitl []; · ipureintro; exact ⟨hbase_fin ρ' hwf', hctx⟩
  · rw [ownStateNestedBaseFrameAt_eq_frame]; iframe Hfr' Hwp'

private theorem reorg_nested_LUpd {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    {Ω₀ Ω₁ : State} {ρ : SemEnv Eff} {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hbase_fin : ∀ ρ' : SemEnv Eff, NestedReorgWF Ω₁ ρ' → NestedReorgBaseWF Ω₁ ρ')
    (hstep : ⊢ OwnStateNestedFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgWF Ω₁ ρ' ∧ UniversalNestedCtxWF ctx'⌝ ∗
        OwnStateNestedFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  rw [ownStateNestedBaseFrameAt_eq_frame]
  unfold LLBC.Iris.LUpd at hstep ⊢; iintro Hfr Hwp Hth; ihave Hres' := hstep $$ Hfr Hwp Hth
  imod Hres' with ⟨Hth', %ρ', %ctx', ⟨%hwf', %hctx'⟩, Hfr', Hwp'⟩
  imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ', ctx'; isplitl []; · ipureintro; exact ⟨hbase_fin ρ' hwf', hctx'⟩
  · rw [ownStateNestedBaseFrameAt_eq_frame]; iframe Hfr' Hwp'

/-- Soundness of `ReorgITreeM.endAbstractionNested` over `NestedReorgBaseWF`,
    `OwnStateNestedBaseFrameAt`, and `NestedCtxWF`. -/
theorem endAbstractionNested_nested_sound {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {m : SymMode} {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink} {k k_shr : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hwaits : A.waitsOn = [])
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hwf : NestedReorgBaseWF Ω ρ) (hctx : NestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (Ω_p.removeWaitsOnAll A.absId) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx' (Ω_p.removeWaitsOnAll A.absId) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ) := by
  have habsNoNestedRef : ∀ B ∈ Ω.abs, ∀ w ∈ B.vals, nestedAbsValNoNestedRef w = Bool.true :=
    fun B hB w hw => by rw [absValNoNestedRef_eq_nestedAbsValNoNestedRef]; exact hwf.absNoNestedRef B hB w hw
  have hslot := hwf.pendingProjSlotWF
  have hresolved := releaseAbsValsNested_resolved_of_pendingProjWF hwf.pendingProjWF hrel
  have hnotInProjs_nested := releaseAbsValsNested_notInProjs_nested hrel
  have hnestedNoRefInRef := releaseAbsValsNested_nestedNoRefInRef hrel
  have hwf_n := nestedReorgBaseWF_to_nestedReorgWF hwf habsNoNestedRef hslot.inSlotNodup hslot.outSlotNodup
  have hreorg : ReorgITreeM (E := Eff) (R := R) m Ω (Ω_p.removeWaitsOnAll A.absId) k
      (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr) :=
    .endAbstractionNested hm hA hnoLoans hwaits hrel hrelProjs hshr huniq
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hwf_part := endAbstractionNested_preserves_partialStateWF hwf.wf hA hrel hrelProjs huniq
  have hwf_proj := endAbstractionNested_preserves_stateProjWF hwf.wf.allUniqueAbs hwf.projWF
    hwf.wf.uniqueBorrowMut hwf.pendingProjWF hA hnoLoans hrel hrelProjs huniq hslot hnestedNoRefInRef
  have hwf_waits := ReorgITreeM.endAbstractionNested_preserves_waitsOnWF hrel hrelProjs hshr hwf.waitsOnWF
  have hwf_pend := ReorgITreeM.endAbstractionNested_preserves_pendingProjWF hA hnoLoans
    hrel hrelProjs hshr huniq hresolved hwf.pendingProjWF
  have hwf_slot' := hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF
  exact reorg_nested_LUpd_sameCtx hctx
    (fun ρ' hwf' => {
      wf := hwf_part, uniqueLoanShr := hu', loanShrClean := hclean',
      envBorrowsHaveLoan := hebl', sharedLoansBorrowsHaveLoan := hshr',
      symWT := nestedReorgWF_to_stateSymWT hwf', projWF := hwf_proj,
      waitsOnWF := hwf_waits, pendingProjWF := hwf_pend,
      pendingProjSlotWF := hwf_slot',
      absNoNestedRef := fun B hB w hw => by
        rw [← absValNoNestedRef_eq_nestedAbsValNoNestedRef]; exact hwf'.absNoNestedRef B hB w hw })
    (reorg_endAbstractionNested_sound hwf_n hm hA hnoLoans hwaits hrel hrelProjs hshr huniq
      hctx hresolved hnotInProjs_nested)

/-- Soundness of `ReorgITreeM.splitPendingMutBorrow` over `NestedReorgBaseWF`,
    `OwnStateNestedBaseFrameAt`, and `NestedCtxWF`. -/
theorem splitPendingMutBorrow_nested_sound {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj} {k : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
        (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true)))
    (hnoShrPipe : noShrPipeSymB R_reg v_gb = Bool.true)
    (hnoKP_pipe : A_pipe.projs.all (fun p => match p with
      | .keyPres ℓ_b _ _ => v_gb.countBorrowMut ℓ_b == 0
      | _ => Bool.true) = Bool.true)
    (hwaitsPipe : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (hwf : NestedReorgBaseWF Ω ρ) (hctx : NestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (Ω₂.updateAbs pipeId
          (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx'
          (Ω₂.updateAbs pipeId
            (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ) := by
  have habsNoNestedRef : ∀ B ∈ Ω.abs, ∀ w ∈ B.vals, nestedAbsValNoNestedRef w = Bool.true :=
    fun B hB w hw => by rw [absValNoNestedRef_eq_nestedAbsValNoNestedRef]; exact hwf.absNoNestedRef B hB w hw
  have hslot := hwf.pendingProjSlotWF
  have hsplitTy := splitPendingSymBMatchesTy_of_argOK hsplitOK
  have hnoDupPipeProj := splitPending_noDupPipeProj_of_projWF hwf.projWF hbor hupd₁ hupd₂ hpipe
  obtain ⟨absId, idx, hroot⟩ := hole_absRoot_of_insideAbs hloanAbs
  have hwf_n := nestedReorgBaseWF_to_nestedReorgWF hwf habsNoNestedRef hslot.inSlotNodup hslot.outSlotNodup
  have hbase_fin := splitPendingMutBorrow_preserves_nestedReorgBaseWF (m := .llbcSharp)
    (k := k) hwf hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
    hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe hsplitTy
  have hwaitsPipe' : absId ∈ A_pipe.waitsOn := by
    have hw := hwaitsPipe; rw [hroot] at hw; exact List.contains_iff_mem.mp hw
  have hnoKP_pipe' : ∀ p ∈ A_pipe.projs, ∀ ℓ_b σ τ_kp, p = .keyPres ℓ_b σ τ_kp →
      v_gb.countBorrowMut ℓ_b = 0 := fun p hp ℓ_b σ τ_kp hpeq => by
    have ha := List.all_eq_true.mp hnoKP_pipe p hp
    subst hpeq; exact beq_iff_eq.mp ha
  exact reorg_nested_LUpd
    (fun _ hwf' => { hbase_fin with symWT := nestedReorgWF_to_stateSymWT hwf' })
    (reorg_splitPendingMutBorrow_sound (R := R) (k := k) hwf_n hloan hloanAbs hroot hbor hnotInBor
      hnotInAbs hborTy hvalid hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hnoOtherPend hsplitOK
      hnoShrPipe hwaitsPipe' hnoDupPipeProj hnoKP_pipe' hctx)

/-- Unconditional Stage 1b `ReorgITreeM` soundness theorem covering all 11 constructors
    plus `seq`/`none`/`congr`. -/
theorem reorgITreeM_full_nested_sound {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hreorg : ReorgITreeM m Ω₀ Ω₁ k₁ k₀)
    (hwf : NestedReorgBaseWF Ω₀ ρ) (hctx : NestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k₀ ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k₁ ρ') Φ) :=
  reorgITreeM_nested_sound_of_nestedHooks
    (fun _ => endAbstractionNested_nested_sound)
    (fun _ => splitPendingMutBorrow_nested_sound)
    hsub hreorg hreorg.baseBatch2OK hwf hctx

/-- Unconditional `StmtSoundNestedDriver.ReorgNestedSoundProp (CtxWF := NestedCtxWF)`. -/
theorem reorgNestedSoundProp :
    ReorgNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF :=
  fun {_ _ _ _ _ _ _ _} hsub {_ _ _ _ _ _ _ _} hreorg hwf hctx =>
    reorgITreeM_full_nested_sound hsub hreorg hwf hctx

end ReorgCompleteSound

end LeanDev.LLBCSharp.IrisWP
