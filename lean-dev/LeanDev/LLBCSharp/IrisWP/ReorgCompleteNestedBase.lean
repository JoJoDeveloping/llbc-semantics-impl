import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedEndMutLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedEndShrLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedActResLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedEndAbsLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandRefLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundStatic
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
- parameterized cleanly over the four nested-only / Stage 2b reorganization hooks
  `EndAbsNestedSoundProp` (`.endAbstractionNested`),
  `SplitPendingSoundProp` (`.splitPendingMutBorrow`),
  `ExpandSymRefMutNestedSoundProp` (`.expandSymRefMutNested`), and
  `SplitPendingMultiSoundProp` (`.splitPendingMutBorrowMulti`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Nested Hook Predicates -/

section ReorgNestedHooks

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
    {shrPairs : List (Unnamed × Loan × Ty)} {links : List ProjReleaseLink}
    {k k_shr : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
    (m = .llbcPlus ∨ m = .llbcSharp) →
    Ω.findAbs? A.absId = some A →
    A.hasNoActiveLoans = Bool.true →
    A.waitsOn = [] →
    ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs →
    ReleaseAbsProjsI Ω_mid A.projs Ω_p links →
    BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr →
    Ω.UniqueAbsAt A.absId →
    A.isStatic = Bool.false →
    NestedReorgBaseWF Ω ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF (Ω_p.removeWaitsOnAll A.absId) ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (Ω_p.removeWaitsOnAll A.absId) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ)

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
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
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
    (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true →
    NestedReorgBaseWF Ω ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF ((Ω₂.updateAbs pipeId
          (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
            pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)) ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          ((Ω₂.updateAbs pipeId
            (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
              pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ)

/-- Hook signature for `ReorgITreeM.expandSymRefMutNested` over `OwnStateNestedBaseFrameAt`
    and `NestedReorgBaseWF`. -/
def ExpandSymRefMutNestedSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {m : SymMode} {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
    {pre suf : List AbsProj} {k : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
    (m = .llbcPlus ∨ m = .llbcSharp) →
    Ω.lookup h = some (.symB σ (.refMut r τ₀)) →
    τ₀.hasBorrows = Bool.true →
    τ₀.nestedMutShapeOk = Bool.true →
    τ₀.containsRegion r = Bool.false →
    τ₀.noRefInRef = Bool.true →
    (τ₀.hasShrBorrows = Bool.false ∨ τ₀.containsAnyRegion R_reg = Bool.false) →
    Ω.FreshLoan ℓ →
    Ω.FreshSym σ₀ →
    Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁ →
    h.UniqueAbsIn Ω →
    Ω₁.findAbs? ownerId = some A_owner →
    Ω₁.UniqueAbsAt ownerId →
    A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf →
    r ∈ R_reg →
    (∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ)) →
    (∀ B ∈ Ω₁.abs, B.absId ≠ ownerId → ∀ p ∈ B.projs,
      p.isProjLoans = Bool.true → p.symId = σ →
      r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions)) →
    h.insideAbs = Bool.false →
    NestedReorgBaseWF Ω ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ)

/-- Hook signature for `ReorgITreeM.splitPendingMutBorrowMulti` over `OwnStateNestedBaseFrameAt`
    and `NestedReorgBaseWF`. -/
def SplitPendingMultiSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {targets : List SplitPendingTarget} {k : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
    targets ≠ [] →
    (targets.map SplitPendingTarget.pipeId).Nodup →
    targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
    Ω.lookup h_loan = some (.loanMut ℓ τ_in) →
    h_loan.insideAbs = Bool.true →
    Ω.lookup h_borrow = some (.borrowMut ℓ v_gb) →
    h_borrow.insideBorrowedValue = Bool.false →
    h_borrow.insideAbs = Bool.false →
    (τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true) →
    v_gb.canSplitPendingMut = Bool.true →
    Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁ →
    Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂ →
    (∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true) →
    h_loan.UniqueAbsIn Ω →
    SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in = Bool.true →
    (∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p
        | none => B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ t ∈ targets, ∃ ℓ' τ' R',
              AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true))) →
    (∀ t ∈ targets, SplitPendingTargetNoOverlap t.R_reg v_gb τ_in = Bool.true) →
    (∀ ℓ_m ∈ nestedBorrowMutIds v_gb τ_in, ∀ B ∈ Ω₂.abs, ∀ p ∈ B.projs,
      ¬ (p.isPendingProjLoans = Bool.true ∧ p.containsLoan ℓ_m = Bool.true)) →
    NestedReorgBaseWF Ω ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (updateAbsListMulti Ω₂ targets v_gb τ_in) ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (updateAbsListMulti Ω₂ targets v_gb τ_in) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ)

end ReorgNestedHooks

/-! ## Section 2: Unified `ReorgITreeM` Soundness Router -/

section ReorgNestedRouter

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem reorg_frame_LUpd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω₀ Ω₁ : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt E iprop(⌜NestedReorgBaseWF Ω₁ ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ S_sym_ext)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ) := by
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
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ ={E}=∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω₁ ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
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
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜NestedReorgBaseWF Ω₁ ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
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
    9 lifted Stage 1a rules + `seq`/`none`/`congr`, given the four nested/Stage-2b hooks. -/
theorem reorgITreeM_nested_sound_of_nestedHooks
    (hendAbsNested : EndAbsNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hsplitPending : SplitPendingSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hexpandNested : ExpandSymRefMutNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hsplitMulti : SplitPendingMultiSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hreorg : ReorgITreeM m Ω₀ Ω₁ k₁ k₀)
    (hwf : NestedReorgBaseWF Ω₀ ρ) (hctx : NestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₀ ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₁ ρ') Φ) := by
  induction hreorg generalizing ρ ctx with
  | endMutBorrow =>
    rename_i hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty hnoPending hnonNestedSlot hnotStatic
    exact reorg_lift_LUpd_sameCtx hctx
      (reorg_endMutBorrow_nested_sound hwf hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂
        hsize hplain_abs huniq hty hnoPending hnonNestedSlot hnotStatic hctx)
  | endSharedReservedBorrow =>
    rename_i hlook hv hnotInBor hnotInAbs hloan hupd
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_endSharedReservedBorrow_nested_sound hwf hlook hv hnotInBor hnotInAbs hloan hupd)
  | endSharedLoan =>
    rename_i hlook hnoBor hupd hfres_abs huniq hnoTopBsr hnotTopStatic
    exact reorg_lift_LUpd_sameCtx hctx
      (reorg_endSharedLoan_nested_wp_sound hsub hwf hlook hnoBor hupd hfres_abs huniq hnoTopBsr hnotTopStatic)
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
  | expandSymRefMutNested =>
    rename_i hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfreshLoan hfreshSym₀ hupd
      huniq howner huniqOwner hprojs hmemReg hnoOtherOwner hnoOtherR hnotAbs
    exact hexpandNested hsub hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfreshLoan
      hfreshSym₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOtherOwner hnoOtherR hnotAbs hwf hctx
  | expandSymRef =>
    rename_i hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn habsShr
    exact reorg_lift_fupd_sameCtx hctx
      (reorg_expandSymRef_nested_sound hwf hm hlook hflat hnoMut hfreshLoan hfreshSym₀ hupd huniq
        howner huniqOwner hhasOwn habsShr)
  | endAbstraction =>
    rename_i hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq hnotStatic
    exact reorg_lift_LUpd_sameCtx hctx
      (reorg_endAbstraction_nested_base_sound hwf hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs
        hshr huniq hnotStatic hctx)
  | endAbstractionNested =>
    rename_i hm hA hnoLoans hwaits hrel hrelProjs hshr huniq hnotStatic
    exact hendAbsNested hsub hm hA hnoLoans hwaits hrel hrelProjs hshr huniq hnotStatic hwf hctx
  | splitPendingMutBorrow =>
    rename_i hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hwaitsPipe
    exact hsplitPending hsub hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hwaitsPipe hwf hctx
  | splitPendingMutBorrowMulti =>
    rename_i htargets_ne htargets_nd htargets_disj hloan hloanAbs hbor hnotInBor hnotInAbs
      hborTy hvalid hupd₁ hupd₂ hpipes huniqLoan hsplitOK hnoOtherPend
      htargetNoOverlap hnoPendNestedBor
    exact hsplitMulti hsub htargets_ne htargets_nd htargets_disj hloan hloanAbs hbor hnotInBor hnotInAbs
      hborTy hvalid hupd₁ hupd₂ hpipes huniqLoan hsplitOK hnoOtherPend
      htargetNoOverlap hnoPendNestedBor hwf hctx
  | dropStaticMut =>
    rename_i hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_dropStaticMut_nested_sound hwf hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd)
  | dropStaticLoanMut =>
    rename_i hA hstatic hvals hnoBor hfreshLoan huniq
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_dropStaticLoanMut_nested_sound hwf hA hstatic hvals hnoBor hfreshLoan huniq)
  | freezeStatic =>
    rename_i hlook hnotInBor hnotInAbs hplainTy hupd hnoBorMut hA hstatic hvals hnoBor hnr huniq hfreshLeak hnoBorRes
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_freezeStatic_nested_sound hwf hlook hnotInBor hnotInAbs hplainTy hupd hnoBorMut
        hA hstatic hvals hnoBor hnr huniq hfreshLeak hnoBorRes)
  | clearStaticAbs =>
    rename_i hA hstatic hempty hwaits hnoWaiter huniq
    exact reorg_frame_LUpd_sameCtx hctx
      (reorg_clearStaticAbs_nested_sound hwf hA hstatic hempty hwaits hnoWaiter huniq)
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
  | congr _ heq ih =>
    rw [heq ρ]
    exact ih hwf hctx

/-- Adapter turning `reorgITreeM_nested_sound_of_nestedHooks` into
    `StmtSoundNestedDriver.ReorgNestedSoundProp (CtxWF := NestedCtxWF)` given
    the four nested / Stage 2b hooks. -/
theorem reorgNestedSoundProp_of_nestedHooks
    (hendAbsNested : EndAbsNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hsplitPending : SplitPendingSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hexpandNested : ExpandSymRefMutNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF)
    (hsplitMulti : SplitPendingMultiSoundProp (hlc := hlc) GF Eff NestedCtxWF) :
    ReorgNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF :=
  fun {_ _ _ _ _ _ _ _} hsub {_ _ _ _ _ _ _ _} hreorg hwf hctx =>
    reorgITreeM_nested_sound_of_nestedHooks hendAbsNested hsplitPending hexpandNested hsplitMulti
      hsub hreorg hwf hctx

end ReorgNestedRouter

end LeanDev.LLBCSharp.IrisWP
