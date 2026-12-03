import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedEndMutLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedEndShrLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedActResLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedEndAbsLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandRefLift
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver
import LeanDev.LLBCSharp.IrisWP.StateRelCompleteNested

/-!
# Stage 1b `ReorgITreeM` Soundness Router (`ReorgCompleteNestedBase`)

Assembles the Stage 1b `ReorgITreeM` soundness router (`reorgITreeM_nested_sound_of_nestedHooks`
and `reorgNestedSoundProp_of_nestedHooks`) over `NestedReorgBaseWF`, `OwnStateNestedBaseFrameAt`,
and `NestedCtxWF` (`UniversalNestedCtxWF`), discharging:
- all 9 lifted Stage 1a non-nested constructors (`endMutBorrow`, `endSharedReservedBorrow`,
  `endSharedLoan`, `activateReserved`, `expandPair`, `expandSymPair`, `expandSymRefMut`,
  `expandSymRef`, `endAbstraction`), plus `seq`, `none`, and `congr`,
- parameterized cleanly over the two nested-only reorganization hooks `EndAbsNestedSoundProp`
  (`.endAbstractionNested`) and `SplitPendingSoundProp` (`.splitPendingMutBorrow`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `ReorgITreeM.BaseBatch2OK` & Nested Hook Predicates -/

section ReorgBaseBatch2

/-- Batch 2 structural witness for `ReorgITreeM` constructors on Stage 1b
    `NestedReorgBaseWF` / `OwnStateNestedBaseFrameAt` / `UniversalNestedCtxWF`
    (all previously queued Fixes #10, #14, #18–#20 side conditions now live directly
    on the `ReorgITreeM` rules themselves). -/
inductive _root_.LeanDev.LLBCSharp.ReorgITreeM.BaseBatch2OK
    {E : LeanDev.ITree.Effect} {R : Type} {m : SymMode} :
    ∀ {Ω Ω' : State} {k e : ContITree E R}, ReorgITreeM m Ω Ω' k e → Prop where
  | endMutBorrow {Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot} :
      BaseBatch2OK (.endMutBorrow (Ω := Ω) (Ω₁ := Ω₁) (Ω' := Ω') (h_loan := h_loan)
        (h_borrow := h_borrow) (ℓ := ℓ) (τ := τ) (v := v) (k := k)
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot)
  | endSharedReservedBorrow {Ω Ω' h h_loan ℓ v v' k hlook hv hnotInBor hnotInAbs hloan hupd} :
      BaseBatch2OK (.endSharedReservedBorrow (Ω := Ω) (Ω' := Ω') (h := h) (h_loan := h_loan)
        (ℓ := ℓ) (v := v) (v' := v') (k := k) hlook hv hnotInBor hnotInAbs hloan hupd)
  | endSharedLoan {Ω Ω' h ℓ v k hlook hnoBor hupd hfres_abs huniq} :
      BaseBatch2OK (.endSharedLoan (Ω := Ω) (Ω' := Ω') (h := h) (ℓ := ℓ) (v := v) (k := k)
        hlook hnoBor hupd hfres_abs huniq)
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v k
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty} :
      BaseBatch2OK (.activateReserved (Ω := Ω) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω₃ := Ω₃) (Ω' := Ω')
        (h_loan := h_loan) (h_borrow := h_borrow) (ℓ := ℓ) (τ := τ) (τ_b := τ_b) (v := v) (k := k)
        hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty)
  | expandPair {Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq} :
      BaseBatch2OK (.expandPair (Ω := Ω) (Ω' := Ω') (h := h) (σ := σ) (σ₀ := σ₀) (σ₁ := σ₁)
        (τ₀ := τ₀) (τ₁ := τ₁) (k := k) hm hlook hfresh₀ hfresh₁ hne hupd huniq)
  | expandSymPair {Ω Ω₁ h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr} :
      BaseBatch2OK (.expandSymPair (Ω := Ω) (Ω₁ := Ω₁) (h := h) (σ := σ) (σ₀ := σ₀) (σ₁ := σ₁)
        (τ₀ := τ₀) (τ₁ := τ₁) (k := k) hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr)
  | expandSymRefMut {Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf k
      hm hlook hnoBor hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs} :
      BaseBatch2OK (.expandSymRefMut (Ω := Ω) (Ω₁ := Ω₁) (h := h) (ownerId := ownerId)
        (A_owner := A_owner) (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀) (R_reg := R_reg)
        (pre := pre) (suf := suf) (k := k) hm hlook hnoBor hfreshLoan hfreshSym₀ hupd huniq
        howner huniqOwner hprojs hmemReg hnoOther hnotAbs)
  | expandSymRef {Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ k
      hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn habsShr} :
      BaseBatch2OK (.expandSymRef (Ω := Ω) (Ω₁ := Ω₁) (h := h) (ownerId := ownerId)
        (A_owner := A_owner) (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀) (k := k)
        hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn habsShr)
  | endAbstraction {Ω Ω_mid Ω' A pairs shrPairs kpPairs links k k_shr
      hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq} :
      BaseBatch2OK (.endAbstraction (Ω := Ω) (Ω_mid := Ω_mid) (Ω' := Ω') (A := A)
        (pairs := pairs) (shrPairs := shrPairs) (kpPairs := kpPairs) (links := links)
        (k := k) (k_shr := k_shr) hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq)
  | endAbstractionNested {Ω Ω_mid Ω_p A pairs nestedPairs shrPairs kpPairs links k k_shr
      hm hA hnoLoans hwaits hrel hrelProjs hshr huniq} :
      BaseBatch2OK (.endAbstractionNested (Ω := Ω) (Ω_mid := Ω_mid) (Ω_p := Ω_p) (A := A)
        (pairs := pairs) (nestedPairs := nestedPairs) (shrPairs := shrPairs) (kpPairs := kpPairs)
        (links := links) (k := k) (k_shr := k_shr)
        hm hA hnoLoans hwaits hrel hrelProjs hshr huniq)
  | splitPendingMutBorrow {Ω Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg
      pre_p suf_p k hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe} :
      BaseBatch2OK (.splitPendingMutBorrow (Ω := Ω) (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (h_loan := h_loan) (h_borrow := h_borrow) (pipeId := pipeId) (A_pipe := A_pipe)
        (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (R_reg := R_reg) (pre_p := pre_p) (suf_p := suf_p)
        (k := k) hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
        hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe)
  | seq {Ω₀ Ω₁ Ω₂ k k₁ k₂ h₁ h₂} :
      BaseBatch2OK h₁ → BaseBatch2OK h₂ →
      BaseBatch2OK (.seq (Ω₀ := Ω₀) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (k := k) (k₁ := k₁) (k₂ := k₂) h₁ h₂)
  | none {Ω k} :
      BaseBatch2OK (.none (Ω := Ω) (k := k))
  | congr {Ω₀ Ω₁ k k_out k_out' h heq} :
      BaseBatch2OK h →
      BaseBatch2OK (.congr (Ω₀ := Ω₀) (Ω₁ := Ω₁) (k := k) (k_out := k_out) (k_out' := k_out') h heq)

/-- Every `ReorgITreeM` derivation satisfies `BaseBatch2OK` unconditionally. -/
theorem _root_.LeanDev.LLBCSharp.ReorgITreeM.baseBatch2OK
    {E : LeanDev.ITree.Effect} {R : Type} {m : SymMode} :
    ∀ {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R} (h : ReorgITreeM m Ω₀ Ω₁ k₁ k₀),
      h.BaseBatch2OK := by
  intro Ω₀ Ω₁ k₁ k₀ h
  induction h with
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot =>
    exact @ReorgITreeM.BaseBatch2OK.endMutBorrow E R m Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' k hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact @ReorgITreeM.BaseBatch2OK.endSharedReservedBorrow E R m Ω Ω' h h_loan ℓ v v' k hlook hv hnotInBor hnotInAbs hloan hupd
  | @endSharedLoan Ω Ω' h ℓ v k hlook hnoBor hupd hfres_abs huniq =>
    exact @ReorgITreeM.BaseBatch2OK.endSharedLoan E R m Ω Ω' h ℓ v k hlook hnoBor hupd hfres_abs huniq
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v k
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    exact @ReorgITreeM.BaseBatch2OK.activateReserved E R m Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v k
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact @ReorgITreeM.BaseBatch2OK.expandPair E R m Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq
  | @expandSymPair Ω Ω₁ h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr =>
    exact @ReorgITreeM.BaseBatch2OK.expandSymPair E R m Ω Ω₁ h σ σ₀ σ₁ τ₀ τ₁ k hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr
  | @expandSymRefMut Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf k
      hm hlook hnoBor hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs =>
    exact @ReorgITreeM.BaseBatch2OK.expandSymRefMut E R m Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf k
      hm hlook hnoBor hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs
  | @expandSymRef Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ k
      hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn habsShr =>
    exact @ReorgITreeM.BaseBatch2OK.expandSymRef E R m Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ k
      hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn habsShr
  | @endAbstraction Ω Ω_mid Ω' A pairs shrPairs kpPairs links k k_shr
      hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq =>
    exact @ReorgITreeM.BaseBatch2OK.endAbstraction E R m Ω Ω_mid Ω' A pairs shrPairs kpPairs links k k_shr
      hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq
  | @endAbstractionNested Ω Ω_mid Ω_p A pairs nestedPairs shrPairs kpPairs links k k_shr
      hm hA hnoLoans hwaits hrel hrelProjs hshr huniq =>
    exact @ReorgITreeM.BaseBatch2OK.endAbstractionNested E R m Ω Ω_mid Ω_p A pairs nestedPairs shrPairs kpPairs links k k_shr
      hm hA hnoLoans hwaits hrel hrelProjs hshr huniq
  | @splitPendingMutBorrow Ω Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg
      pre_p suf_p k hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe =>
    exact @ReorgITreeM.BaseBatch2OK.splitPendingMutBorrow E R m Ω Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg
      pre_p suf_p k hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe
  | @seq Ω₀ Ω₁ Ω₂ k k₁ k₂ h₁ h₂ ih₁ ih₂ =>
    exact @ReorgITreeM.BaseBatch2OK.seq E R m Ω₀ Ω₁ Ω₂ k k₁ k₂ h₁ h₂ ih₁ ih₂
  | @none Ω k =>
    exact @ReorgITreeM.BaseBatch2OK.none E R m Ω k
  | @congr Ω₀ Ω₁ k k_out k_out' h heq ih =>
    exact @ReorgITreeM.BaseBatch2OK.congr E R m Ω₀ Ω₁ k k_out k_out' h heq ih

/-- Hook signature for `ReorgITreeM.endAbstractionNested` over `OwnStateNestedBaseFrameAt`
    and `NestedReorgBaseWF`. -/
def EndAbsNestedSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {m : SymMode} {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    {k k_shr : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF},
    (m = .llbcPlus ∨ m = .llbcSharp) →
    Ω.findAbs? A.absId = some A →
    A.hasNoActiveLoans = Bool.true →
    A.waitsOn = [] →
    ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs →
    ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links →
    BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr →
    Ω.UniqueAbsAt A.absId →
    NestedReorgBaseWF Ω ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF (Ω_p.removeWaitsOnAll A.absId) ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (Ω_p.removeWaitsOnAll A.absId) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ)

/-- Hook signature for `ReorgITreeM.splitPendingMutBorrow` over `OwnStateNestedBaseFrameAt`
    and `NestedReorgBaseWF`. -/
def SplitPendingSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj} {k : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF},
    Ω.lookup h_loan = some (.loanMut ℓ τ_in) →
    h_loan.insideAbs = Bool.true →
    Ω.lookup h_borrow = some (.borrowMut ℓ v_gb) →
    h_borrow.insideBorrowedValue = Bool.false →
    h_borrow.insideAbs = Bool.false →
    (τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true) →
    v_gb.canSplitPendingMut = Bool.true →
    Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁ →
    Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂ →
    Ω₂.findAbs? pipeId = some A_pipe →
    A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p →
    h_loan.UniqueAbsIn Ω →
    Ω₂.UniqueAbsAt pipeId →
    SplitPendingArgOK R_reg v_gb τ_in = Bool.true →
    (∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
        (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true))) →
    noShrPipeSymB R_reg v_gb = Bool.true →
    A_pipe.projs.all (fun p => match p with
      | .keyPres ℓ_b _ _ => v_gb.countBorrowMut ℓ_b == 0
      | _ => Bool.true) = Bool.true →
    (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true →
    NestedReorgBaseWF Ω ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (Ω₂.updateAbs pipeId
          (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (Ω₂.updateAbs pipeId
            (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ)

end ReorgBaseBatch2

/-! ## Section 2: Unified `ReorgITreeM` Soundness Router -/

section ReorgNestedRouter

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem reorg_frame_LUpd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω₀ Ω₁ : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hstep : ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt E iprop(⌜NestedReorgBaseWF Ω₁ ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ S_sym_ext)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ) := by
  iintro Hfr Hwp
  ihave Hres := hstep $$ Hfr
  imod Hres with ⟨%hwf', Hfr'⟩
  iapply LLBC.Iris.LUpd_intro
  iexists ρ, ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp

private theorem reorg_lift_fupd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω₀ Ω₁ : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ ={E}=∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω₁ ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  ihave Hres := hstep $$ Hfr Hwp
  imod Hres with ⟨%ρ', %hwf', Hfr', Hwp'⟩
  imodintro
  iexists ρ', ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp'

private theorem reorg_lift_LUpd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω₀ Ω₁ : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜NestedReorgBaseWF Ω₁ ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  unfold LLBC.Iris.LUpd at hstep ⊢
  iintro Hfr Hwp Hth
  ihave Hres := hstep $$ Hfr Hwp Hth
  imod Hres with ⟨Hth', %ρ', %hwf', Hfr', Hwp'⟩
  imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ', ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp'

/-- Unified Stage 1b `ReorgITreeM` soundness theorem over `NestedReorgBaseWF`,
    `OwnStateNestedBaseFrameAt`, and `NestedCtxWF` (`UniversalNestedCtxWF`), discharging all
    9 lifted Stage 1a rules + `seq`/`none`/`congr`, given the two nested-only reorganization hooks. -/
theorem reorgITreeM_nested_sound_of_nestedHooks
    (hendAbsNested : EndAbsNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hsplitPending : SplitPendingSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hreorg : ReorgITreeM m Ω₀ Ω₁ k₁ k₀) (hbatch : hreorg.BaseBatch2OK)
    (hwf : NestedReorgBaseWF Ω₀ ρ) (hctx : NestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k₀ ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k₁ ρ') Φ) := by
  induction hbatch generalizing ρ ctx with
  | endMutBorrow =>
    rename_i hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot
    exact reorg_lift_LUpd_sameCtx hctx
      (reorg_endMutBorrow_nested_sound hwf hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂
        hsize hplain_abs huniq hty hnoPending hnonNestedSlot hctx)
  | endSharedReservedBorrow =>
    rename_i hlook hv hnotInBor hnotInAbs hloan hupd
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_endSharedReservedBorrow_nested_sound hwf hlook hv hnotInBor hnotInAbs hloan hupd)
  | endSharedLoan =>
    rename_i hlook hnoBor hupd hfres_abs huniq
    exact reorg_lift_LUpd_sameCtx hctx
      (reorg_endSharedLoan_nested_wp_sound hsub hwf hlook hnoBor hupd hfres_abs huniq)
  | activateReserved =>
    rename_i hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_activateReserved_nested_sound hsub hwf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
        hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty)
  | expandPair =>
    rename_i hm hlook hfresh₀ hfresh₁ hne hupd huniq
    exact reorg_lift_fupd_sameCtx hctx
      (reorg_expandPair_nested_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq)
  | expandSymPair =>
    rename_i hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr
    exact reorg_lift_fupd_sameCtx hctx
      (reorg_expandSymPair_nested_sound hwf hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr hctx)
  | expandSymRefMut =>
    rename_i hm hlook hnoBor hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOther hnotAbs
    exact reorg_lift_fupd_sameCtx hctx
      (reorg_expandSymRefMut_nested_sound hwf hm hlook hnoBor hfreshLoan hfreshSym₀ hupd huniq
        howner huniqOwner hprojs hmemReg hnoOther hnotAbs hctx)
  | expandSymRef =>
    rename_i hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn habsShr
    exact reorg_lift_fupd_sameCtx hctx
      (reorg_expandSymRef_nested_sound hwf hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq
        howner huniqOwner hhasOwn habsShr)
  | endAbstraction =>
    rename_i hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq
    exact reorg_lift_LUpd_sameCtx hctx
      (reorg_endAbstraction_nested_base_sound hwf hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs
        hshr huniq hctx)
  | endAbstractionNested =>
    rename_i hm hA hnoLoans hwaits hrel hrelProjs hshr huniq
    exact hendAbsNested hsub hm hA hnoLoans hwaits hrel hrelProjs hshr huniq hwf hctx
  | splitPendingMutBorrow =>
    rename_i hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe
    exact hsplitPending hsub hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe hwf hctx
  | seq _ _ ih₁ ih₂ =>
    iintro Hfr Hwp
    ihave Hstep₁ := ih₁ hwf hctx $$ Hfr Hwp
    imod Hstep₁ with ⟨%ρ_mid, %ctx_mid, ⟨%hwf_mid, %hctx_mid⟩, Hfr_mid, Hwp_mid⟩
    iapply (ih₂ hwf_mid hctx_mid) $$ Hfr_mid Hwp_mid
  | none =>
    iintro Hfr Hwp
    iapply LLBC.Iris.LUpd_intro
    iexists ρ, ctx
    isplitl []; · ipureintro; exact ⟨hwf, hctx⟩
    · iframe Hfr Hwp
  | @congr _ _ _ _ _ h heq _ ih =>
    rw [heq ρ]
    exact ih hwf hctx

/-- Adapter turning `reorgITreeM_nested_sound_of_nestedHooks` into
    `StmtSoundNestedDriver.ReorgNestedSoundProp (CtxWF := NestedCtxWF)` given global
    `ReorgITreeM.BaseBatch2OK` and the two nested-only hooks. -/
theorem reorgNestedSoundProp_of_nestedHooks
    (hendAbsNested : EndAbsNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hsplitPending : SplitPendingSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hbatch : ∀ {R : Type} {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree Eff R}
      (h : ReorgITree (E := Eff) (R := R) Ω₀ Ω₁ k₁ k₀), h.BaseBatch2OK) :
    ReorgNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF :=
  fun {_ _ _ _ _ _ _ _} hsub {_ _ _ _ _ _ _ _} hreorg hwf hctx =>
    reorgITreeM_nested_sound_of_nestedHooks hendAbsNested hsplitPending hsub hreorg
      (hbatch hreorg) hwf hctx

end ReorgNestedRouter

end LeanDev.LLBCSharp.IrisWP
