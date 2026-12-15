import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.LLBCBridgeRules
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.StateWF.NestedWF

/-!
# Stage 1b Nested `StateRelITree` Soundness (`StateRelSoundNested`)

Companion module to `StateRelSound` proving Stage 1b `OwnStateNested` soundness for:
1. `NestedResCtx` congruence/extension and `OwnStateNested` structural focusing helpers.
2. `stateRel_clearAbs_nested_sound` (`clearAbs` with `hwaits` and `hnoWaiter`).
3. `mergeAbsWaits` core helper theorems (`remapMergedChildOutBack` / `remapWaitingBacks` over
   `allInSlotData` / `allOutSlotData` + `childVals₀ ++ childVals₁` with `∃ ctx'`).
4. `joinNestedMutBor` core helper theorems (under `v₀.canMove = true`, allocating ghost sync
   state and extending `ctx` to `ctx'` across `A_outer ← A_pipe ← A_main`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section StateRelNestedHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: `NestedResCtx` Congruence & `OwnStateNested` Structural Helpers -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absNestedLoanResiduals_congr_ctx {c₀ c₁ : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal}
      {nestedIns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv,
        c₀.resLoan p.1 v shr hv ⊢ c₁.resLoan p.1 v shr hv) →
      absNestedLoanResiduals c₀ slots hvs nestedIns ⊢
        absNestedLoanResiduals c₁ slots hvs nestedIns
  | [], [], [], _ => .rfl
  | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns, h => by
    dsimp only [absNestedLoanResiduals]
    have htl : ∀ ns, absNestedLoanResiduals c₀ rest hvs ns ⊢
        absNestedLoanResiduals c₁ rest hvs ns :=
      fun ns => absNestedLoanResiduals_congr_ctx (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => exact .rfl
      | cons p resRest =>
        dsimp only
        exact BI.sep_mono (h (ℓ, τ) List.mem_cons_self hn p.1 p.2 hv) (htl resRest)
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact htl nestedIns

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsNested_congr_ctx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {c₀ c₁ : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → ∀ v shr,
        c₀.resBor p.1 v shr ⊢ c₁.resBor p.1 v shr) →
      absMutBorrowOutputsNested (GF := GF) γt L c₀ slots hvs ⊢
        absMutBorrowOutputsNested γt L c₁ slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsNested]
    have htl := absMutBorrowOutputsNested_congr_ctx (γt := γt) (L := L)
      (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v_new, %shr_new, Hpt, Hbag, Hres, %Hp⟩
        iexists v_new, shr_new
        iframe Hpt Hbag
        isplitl [Hres]
        · iapply (h (ℓ, τ) List.mem_cons_self hn v_new shr_new); iexact Hres
        · ipureintro; exact Hp
      · iapply htl; iexact Htl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_mono .rfl htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjInputs_congr_ctx {γt : LLBC.ThreadId} {c₀ c₁ : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ ps → ∀ v shr,
        c₁.resBor ℓ v shr ⊢ c₀.resBor ℓ v shr) →
      absPendingProjInputs (GF := GF) γt c₁ ps hvs ⊢
        absPendingProjInputs γt c₀ ps hvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | .pendingProjLoans ℓ τ R :: ps, hvs, h => by
    dsimp only [absPendingProjInputs]
    have hhd := h ℓ τ R List.mem_cons_self
    have htl : ∀ hs, absPendingProjInputs (GF := GF) γt c₁ ps hs ⊢
        absPendingProjInputs γt c₀ ps hs :=
      fun hs => absPendingProjInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
    cases giveBackDataTy? R τ with
    | none =>
      dsimp only [pendingProjLoanShrAtom]
      refine BI.sep_mono ?_ (htl hvs)
      iintro ⟨%v_new, %shr_new, Hres, Hps⟩
      iexists v_new, shr_new; iframe Hps
      iapply (hhd v_new shr_new); iexact Hres
    | some _ =>
      dsimp only [pendingProjLoanAtom]
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        dsimp only
        refine BI.sep_mono ?_ (htl hvs')
        iintro ⟨%v_new, %shr_new, Hres, Hps, Hpm⟩
        iexists v_new, shr_new; iframe Hps Hpm
        iapply (hhd v_new shr_new); iexact Hres
  | .projLoans _ _ _ :: ps, hvs, h =>
    by dsimp only [absPendingProjInputs]; exact absPendingProjInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .projBorrows _ _ _ :: ps, hvs, h =>
    by dsimp only [absPendingProjInputs]; exact absPendingProjInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .pendingProjBorrows _ _ _ :: ps, hvs, h =>
    by dsimp only [absPendingProjInputs]; exact absPendingProjInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrInputs_congr_ctx {γt : LLBC.ThreadId} {c₀ c₁ : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ ps → ∀ v shr,
        c₁.resBor ℓ v shr ⊢ c₀.resBor ℓ v shr) →
      absPendingProjShrInputs (GF := GF) γt c₁ ps ⊢
        absPendingProjShrInputs γt c₀ ps
  | [], _ => .rfl
  | .pendingProjLoans ℓ τ R :: ps, h => by
    dsimp only [absPendingProjShrInputs, pendingProjLoanShrAtom]
    refine BI.sep_mono ?_ (absPendingProjShrInputs_congr_ctx
      (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm)))
    iintro ⟨%v_new, %shr_new, Hres, Hps⟩
    iexists v_new, shr_new; iframe Hps
    iapply (h ℓ τ R List.mem_cons_self v_new shr_new); iexact Hres
  | .projLoans _ _ _ :: ps, h =>
    by dsimp only [absPendingProjShrInputs]; exact absPendingProjShrInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .projBorrows _ _ _ :: ps, h =>
    by dsimp only [absPendingProjShrInputs]; exact absPendingProjShrInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .pendingProjBorrows _ _ _ :: ps, h =>
    by dsimp only [absPendingProjShrInputs]; exact absPendingProjShrInputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_congr_ctx {γt : LLBC.ThreadId} {M : CoPset}
    {c₀ c₁ : NestedResCtx GF} {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ ps →
        (c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ) ∧
        (∀ v shr hv, c₁.resLoan ℓ v shr hv ⊢ c₀.resLoan ℓ v shr hv)) →
      absPendingProjOutputs (GF := GF) γt M c₀ inTable ps hvs ⊢
        absPendingProjOutputs γt M c₁ inTable ps hvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs, h => by
    dsimp only [absPendingProjOutputs]
    obtain ⟨hsl, hrl⟩ := h ℓ τ R List.mem_cons_self
    have htl : ∀ hs, absPendingProjOutputs (GF := GF) γt M c₀ inTable ps hs ⊢
        absPendingProjOutputs γt M c₁ inTable ps hs :=
      fun hs => absPendingProjOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
    cases giveBackDataTy? R τ with
    | none =>
      dsimp only [pendingProjBorrowShrAtom]
      refine BI.sep_mono ?_ (htl hvs)
      iintro Hw %v_gb %shr_gb %hv_gb Hres
      iapply Hw
      iapply (hrl v_gb shr_gb hv_gb); iexact Hres
    | some _ =>
      dsimp only [pendingProjBorrowAtom]
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        dsimp only
        have hval : lookupPendingLoanInVal c₁ inTable ℓ τ = lookupPendingLoanInVal c₀ inTable ℓ τ := by
          simp [lookupPendingLoanInVal, hsl]
        rw [hval]
        refine BI.sep_mono ?_ (htl hvs')
        iintro Hw %v_gb %shr_gb Hres
        iapply Hw
        iapply (hrl v_gb shr_gb _); iexact Hres
  | .projLoans _ _ _ :: ps, hvs, h =>
    by dsimp only [absPendingProjOutputs]; exact absPendingProjOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .projBorrows _ _ _ :: ps, hvs, h =>
    by dsimp only [absPendingProjOutputs]; exact absPendingProjOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .pendingProjLoans _ _ _ :: ps, hvs, h =>
    by dsimp only [absPendingProjOutputs]; exact absPendingProjOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_congr_ctx_indep_on {γt : LLBC.ThreadId} {M : CoPset}
    {c₀ c₁ : NestedResCtx GF} {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ ps →
        ∀ v shr hv₁ hv₂, c₁.resLoan ℓ v shr hv₁ ⊢ c₀.resLoan ℓ v shr hv₂) →
      absPendingProjOutputs (GF := GF) γt M c₀ t₀ ps hvs ⊢
        absPendingProjOutputs γt M c₁ t₁ ps hvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs, h => by
    dsimp only [absPendingProjOutputs]
    have hrl := h ℓ τ R List.mem_cons_self
    have htl : ∀ hs, absPendingProjOutputs (GF := GF) γt M c₀ t₀ ps hs ⊢
        absPendingProjOutputs γt M c₁ t₁ ps hs :=
      fun hs => absPendingProjOutputs_congr_ctx_indep_on (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
    cases giveBackDataTy? R τ with
    | none =>
      dsimp only [pendingProjBorrowShrAtom]
      refine BI.sep_mono ?_ (htl hvs)
      iintro Hw %v_gb %shr_gb %hv_gb Hres
      iapply Hw
      iapply (hrl v_gb shr_gb hv_gb hv_gb); iexact Hres
    | some _ =>
      dsimp only [pendingProjBorrowAtom]
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        dsimp only
        refine BI.sep_mono ?_ (htl hvs')
        iintro Hw %v_gb %shr_gb Hres
        iapply Hw
        iapply (hrl v_gb shr_gb _ _); iexact Hres
  | .projLoans _ _ _ :: ps, hvs, h
  | .projBorrows _ _ _ :: ps, hvs, h
  | .pendingProjLoans _ _ _ :: ps, hvs, h => by
    dsimp only [absPendingProjOutputs]
    exact absPendingProjOutputs_congr_ctx_indep_on (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrOutputs_congr_ctx {γt : LLBC.ThreadId} {M : CoPset}
    {c₀ c₁ : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ ps →
        ∀ v shr hv, c₁.resLoan ℓ v shr hv ⊢ c₀.resLoan ℓ v shr hv) →
      absPendingProjShrOutputs (GF := GF) γt M c₀ ps ⊢
        absPendingProjShrOutputs γt M c₁ ps
  | [], _ => .rfl
  | .pendingProjBorrows ℓ τ R :: ps, h => by
    dsimp only [absPendingProjShrOutputs, pendingProjBorrowShrAtom]
    refine BI.sep_mono ?_ (absPendingProjShrOutputs_congr_ctx
      (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm)))
    iintro Hw %v_gb %shr_gb %hv_gb Hres
    iapply Hw
    iapply (h ℓ τ R List.mem_cons_self v_gb shr_gb hv_gb); iexact Hres
  | .projLoans _ _ _ :: ps, h =>
    by dsimp only [absPendingProjShrOutputs]; exact absPendingProjShrOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .projBorrows _ _ _ :: ps, h =>
    by dsimp only [absPendingProjShrOutputs]; exact absPendingProjShrOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))
  | .pendingProjLoans _ _ _ :: ps, h =>
    by dsimp only [absPendingProjShrOutputs]; exact absPendingProjShrOutputs_congr_ctx (fun l t r hm => h l t r (List.mem_cons_of_mem _ hm))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absChildOutInputs_congr_ctx {c₀ c₁ : NestedResCtx GF} {consId : AbsId} :
    ∀ {pids : List AbsId} {hvs : List DataVal},
      (∀ pid ∈ pids, c₁.edgeChildTys pid consId = c₀.edgeChildTys pid consId ∧
        (∀ outs, c₁.remAbs pid consId outs ⊢ c₀.remAbs pid consId outs)) →
      absChildOutInputs c₁ consId pids hvs ⊢ absChildOutInputs c₀ consId pids hvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | pid :: pids, hvs, h => by
    obtain ⟨hct, hrem⟩ := h pid List.mem_cons_self
    dsimp only [absChildOutInputs]
    rw [hct]
    split
    · exact BI.sep_mono (hrem _) (absChildOutInputs_congr_ctx
        (fun p hp => h p (List.mem_cons_of_mem _ hp)))
    · exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absChildOutShrInputs_congr_ctx {c₀ c₁ : NestedResCtx GF} {consId : AbsId} :
    ∀ {pids : List AbsId},
      (∀ pid ∈ pids, c₁.remAbsShr pid consId ⊢ c₀.remAbsShr pid consId) →
      absChildOutShrInputs c₁ consId pids ⊢ absChildOutShrInputs c₀ consId pids
  | [], _ => .rfl
  | pid :: pids, h => by
    dsimp only [absChildOutShrInputs]
    exact BI.sep_mono (h pid List.mem_cons_self)
      (absChildOutShrInputs_congr_ctx (fun p hp => h p (List.mem_cons_of_mem _ hp)))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absChildOutOutputs_congr_ctx {c₀ c₁ : NestedResCtx GF} {prodId : AbsId} :
    ∀ {cids : List AbsId} {cvs : List DataVal},
      (∀ cid ∈ cids, c₀.edgeChildTys prodId cid = c₁.edgeChildTys prodId cid ∧
        (∀ outs, c₀.remAbs prodId cid outs ⊢ c₁.remAbs prodId cid outs)) →
      absChildOutOutputs c₀ prodId cids cvs ⊢ absChildOutOutputs c₁ prodId cids cvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | cid :: cids, cvs, h => by
    obtain ⟨hct, hrem⟩ := h cid List.mem_cons_self
    dsimp only [absChildOutOutputs]
    rw [hct]
    split
    · exact BI.sep_mono (hrem _) (absChildOutOutputs_congr_ctx
        (fun c hc => h c (List.mem_cons_of_mem _ hc)))
    · exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absChildOutShrOutputs_congr_ctx {c₀ c₁ : NestedResCtx GF} {prodId : AbsId} :
    ∀ {cids : List AbsId},
      (∀ cid ∈ cids, c₀.remAbsShr prodId cid ⊢ c₁.remAbsShr prodId cid) →
      absChildOutShrOutputs c₀ prodId cids ⊢ absChildOutShrOutputs c₁ prodId cids
  | [], _ => .rfl
  | cid :: cids, h => by
    dsimp only [absChildOutShrOutputs]
    exact BI.sep_mono (h cid List.mem_cons_self)
      (absChildOutShrOutputs_congr_ctx (fun c hc => h c (List.mem_cons_of_mem _ hc)))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgeSliceAux_congr {et₀ et₁ : AbsId → AbsId → List DataTy}
    {prodId consId : AbsId} :
    ∀ {cs : List AbsId} {vs : List DataVal},
      (∀ c ∈ cs, et₀ prodId c = et₁ prodId c) →
      edgeSliceAux et₀ prodId consId cs vs = edgeSliceAux et₁ prodId consId cs vs
  | [], _, _ => rfl
  | c :: cs, vs, h => by
    dsimp only [edgeSliceAux]
    rw [h c List.mem_cons_self]
    split
    · rfl
    · exact edgeSliceAux_congr (fun d hd => h d (List.mem_cons_of_mem _ hd))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraOutsEval_congr_ctx {c₀ c₁ : NestedResCtx GF} {prodId : AbsId}
    (hcons : c₀.consumers prodId = c₁.consumers prodId)
    (hct : ∀ cid ∈ c₀.consumers prodId, c₀.edgeChildTys prodId cid = c₁.edgeChildTys prodId cid) :
    ∀ {extraOuts : List (AbsId × (List DataVal → IProp GF))} {childVals : List DataVal},
      extraOutsEval (GF := GF) c₀ prodId extraOuts childVals =
        extraOutsEval c₁ prodId extraOuts childVals
  | [], _ => rfl
  | p :: ps, childVals => by
    dsimp only [extraOutsEval, List.foldr_cons]
    have hslice : edgeSliceOf c₀ prodId p.1 childVals = edgeSliceOf c₁ prodId p.1 childVals := by
      dsimp only [edgeSliceOf]; rw [← hcons]; exact edgeSliceAux_congr hct
    rw [hslice]
    exact congrArg (fun x => iprop(_ ∗ x)) (extraOutsEval_congr_ctx hcons hct)

theorem InterpAbsNested.congr_ctx_on {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {c₀ c₁ : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    (hcons_self : c₁.consumers A.absId = c₀.consumers A.absId)
    (hct_self : ∀ cid ∈ c₀.consumers A.absId, c₀.edgeChildTys A.absId cid = c₁.edgeChildTys A.absId cid)
    (hrem_self : ∀ cid ∈ c₀.consumers A.absId, ∀ outs, c₀.remAbs A.absId cid outs ⊢ c₁.remAbs A.absId cid outs)
    (hremShr_self : ∀ cid ∈ c₀.consumers A.absId, c₀.remAbsShr A.absId cid ⊢ c₁.remAbsShr A.absId cid)
    (hct_waits : ∀ pid ∈ A.waitsOn, c₁.edgeChildTys pid A.absId = c₀.edgeChildTys pid A.absId ∧
      (∀ outs, c₁.remAbs pid A.absId outs ⊢ c₀.remAbs pid A.absId outs) ∧
      (c₁.remAbsShr pid A.absId ⊢ c₀.remAbsShr pid A.absId))
    (hbor_out : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr,
      c₀.resBor p.1 v shr ⊢ c₁.resBor p.1 v shr)
    (hloan_out : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv,
      c₀.resLoan p.1 v shr hv ⊢ c₁.resLoan p.1 v shr hv)
    (hpend_l : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → ∀ v shr,
      c₁.resBor ℓ v shr ⊢ c₀.resBor ℓ v shr)
    (hpend_b : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
      c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ ∧
      (∀ v shr hv, c₁.resLoan ℓ v shr hv ⊢ c₀.resLoan ℓ v shr hv))
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hin_waits : ∀ p ∈ extraIn, p.1 ∈ A.waitsOn := by intro p hp; cases hp) :
    InterpAbsNested (GF := GF) γt M L S S_sym c₀ A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym c₁ A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  have hall_in : A.allInSlotData c₁.edgeChildTys = A.allInSlotData c₀.edgeChildTys := by
    simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
    congr 2; exact List.map_congr_left fun pid hpid => by
      rw [(hct_waits pid hpid).1]
  have hct_len : c₁.childTys A.absId = c₀.childTys A.absId := by
    simp only [NestedResCtx.childTys, hcons_self, List.flatMap]
    congr 1; exact List.map_congr_left fun cid hcid => (hct_self cid hcid).symm
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    ihave Hpend0 := (absPendingProjShrInputs_congr_ctx hpend_l) $$ Hpend_s
    ihave Hch0 := (absChildOutShrInputs_congr_ctx fun pid hpid => (hct_waits pid hpid).2.2) $$ Hch_s
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend0 Hch0 HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpso HexShrOut
    isplitl [Hpend_so]
    · iapply (absPendingProjShrOutputs_congr_ctx fun ℓ τ R hm => (hpend_b ℓ τ R hm).2) $$ Hpend_so
    · rw [hcons_self]
      iapply (absChildOutShrOutputs_congr_ctx hremShr_self) $$ Hch_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
    rw [hall_in] at hlen
    ihave Hpend0 := (absPendingProjInputs_congr_ctx hpend_l) $$ Hpend
    ihave Hch0 := (absChildOutInputs_congr_ctx fun pid hpid =>
      ⟨(hct_waits pid hpid).1, (hct_waits pid hpid).2.1⟩) $$ Hch
    ihave Hch_s0 := (absChildOutShrInputs_congr_ctx fun pid hpid => (hct_waits pid hpid).2.2) $$ Hch_s
    irevert HexIn
    rw [extraInsEval_congr_ctx A.absId (c₀ := c₁) (c₁ := c₀) (fun p hp => (hct_waits p.1 (hin_waits p hp)).1.symm), hall_in]
    iintro HexIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnd, hcov⟩
      Hwp Hmut Hpmut Hpend0 Hch0 Hch_s0 Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hlen_out, %hnd_o, %hcov_o⟩,
        HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []
    · ipureintro; rw [hct_len]; exact ⟨hlen_out, hnd_o, hcov_o⟩
    iframe HΨ Hpout Hshr_out Hpso HexShrOut
    isplitl [Hbm]; · iapply (absMutBorrowOutputsNested_congr_ctx hbor_out) $$ Hbm
    isplitl [Hpend_out]
    · iapply (absPendingProjOutputs_congr_ctx hpend_b) $$ Hpend_out
    isplitl [HresLoan]
    · iapply (absNestedLoanResiduals_congr_ctx hloan_out) $$ HresLoan
    isplitl [Hrem]
    · rw [hcons_self]
      iapply (absChildOutOutputs_congr_ctx fun cid hcid =>
        ⟨hct_self cid hcid, hrem_self cid hcid⟩) $$ Hrem
    isplitl [HremShr]
    · rw [hcons_self]
      iapply (absChildOutShrOutputs_congr_ctx hremShr_self) $$ HremShr
    · rw [← extraOutsEval_congr_ctx hcons_self.symm hct_self]
      iexact Hextra

theorem InterpAbsNested.congr_ctx_on_indep {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {c₀ c₁ : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    (hcons_self : c₁.consumers A.absId = c₀.consumers A.absId)
    (hct_self : ∀ cid ∈ c₀.consumers A.absId, c₀.edgeChildTys A.absId cid = c₁.edgeChildTys A.absId cid)
    (hrem_self : ∀ cid ∈ c₀.consumers A.absId, ∀ outs, c₀.remAbs A.absId cid outs ⊢ c₁.remAbs A.absId cid outs)
    (hremShr_self : ∀ cid ∈ c₀.consumers A.absId, c₀.remAbsShr A.absId cid ⊢ c₁.remAbsShr A.absId cid)
    (hct_waits : ∀ pid ∈ A.waitsOn, c₁.edgeChildTys pid A.absId = c₀.edgeChildTys pid A.absId ∧
      (∀ outs, c₁.remAbs pid A.absId outs ⊢ c₀.remAbs pid A.absId outs) ∧
      (c₁.remAbsShr pid A.absId ⊢ c₀.remAbsShr pid A.absId))
    (hbor_out : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr,
      c₀.resBor p.1 v shr ⊢ c₁.resBor p.1 v shr)
    (hloan_out : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv,
      c₀.resLoan p.1 v shr hv ⊢ c₁.resLoan p.1 v shr hv)
    (hpend_l : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → ∀ v shr,
      c₁.resBor ℓ v shr ⊢ c₀.resBor ℓ v shr)
    (hpend_b : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
      ∀ v shr hv₁ hv₂, c₁.resLoan ℓ v shr hv₁ ⊢ c₀.resLoan ℓ v shr hv₂)
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hin_waits : ∀ p ∈ extraIn, p.1 ∈ A.waitsOn := by intro p hp; cases hp) :
    InterpAbsNested (GF := GF) γt M L S S_sym c₀ A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym c₁ A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  have hall_in : A.allInSlotData c₁.edgeChildTys = A.allInSlotData c₀.edgeChildTys := by
    simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
    congr 2; exact List.map_congr_left fun pid hpid => by
      rw [(hct_waits pid hpid).1]
  have hct_len : c₁.childTys A.absId = c₀.childTys A.absId := by
    simp only [NestedResCtx.childTys, hcons_self, List.flatMap]
    congr 1; exact List.map_congr_left fun cid hcid => (hct_self cid hcid).symm
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    ihave Hpend0 := (absPendingProjShrInputs_congr_ctx hpend_l) $$ Hpend_s
    ihave Hch0 := (absChildOutShrInputs_congr_ctx fun pid hpid => (hct_waits pid hpid).2.2) $$ Hch_s
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend0 Hch0 HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpso HexShrOut
    isplitl [Hpend_so]
    · iapply (absPendingProjShrOutputs_congr_ctx fun ℓ τ R hm v shr hv => hpend_b ℓ τ R hm v shr hv hv) $$ Hpend_so
    · rw [hcons_self]
      iapply (absChildOutShrOutputs_congr_ctx hremShr_self) $$ Hch_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
    rw [hall_in] at hlen
    ihave Hpend0 := (absPendingProjInputs_congr_ctx hpend_l) $$ Hpend
    ihave Hch0 := (absChildOutInputs_congr_ctx fun pid hpid =>
      ⟨(hct_waits pid hpid).1, (hct_waits pid hpid).2.1⟩) $$ Hch
    ihave Hch_s0 := (absChildOutShrInputs_congr_ctx fun pid hpid => (hct_waits pid hpid).2.2) $$ Hch_s
    irevert HexIn
    rw [extraInsEval_congr_ctx A.absId (c₀ := c₁) (c₁ := c₀) (fun p hp => (hct_waits p.1 (hin_waits p hp)).1.symm), hall_in]
    iintro HexIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnd, hcov⟩
      Hwp Hmut Hpmut Hpend0 Hch0 Hch_s0 Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hlen_out, %hnd_o, %hcov_o⟩,
        HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []
    · ipureintro; rw [hct_len]; exact ⟨hlen_out, hnd_o, hcov_o⟩
    iframe HΨ Hpout Hshr_out Hpso HexShrOut
    isplitl [Hbm]; · iapply (absMutBorrowOutputsNested_congr_ctx hbor_out) $$ Hbm
    isplitl [Hpend_out]
    · iapply (absPendingProjOutputs_congr_ctx_indep_on hpend_b) $$ Hpend_out
    isplitl [HresLoan]
    · iapply (absNestedLoanResiduals_congr_ctx hloan_out) $$ HresLoan
    isplitl [Hrem]
    · rw [hcons_self]
      iapply (absChildOutOutputs_congr_ctx fun cid hcid =>
        ⟨hct_self cid hcid, hrem_self cid hcid⟩) $$ Hrem
    isplitl [HremShr]
    · rw [hcons_self]
      iapply (absChildOutShrOutputs_congr_ctx hremShr_self) $$ HremShr
    · rw [← extraOutsEval_congr_ctx hcons_self.symm hct_self]
      iexact Hextra

theorem OwnAbsEntryNested.congr_ctx_on {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {c₀ c₁ : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    (hcons_self : c₁.consumers A.absId = c₀.consumers A.absId)
    (hct_self : ∀ cid ∈ c₀.consumers A.absId, c₀.edgeChildTys A.absId cid = c₁.edgeChildTys A.absId cid)
    (hrem_self : ∀ cid ∈ c₀.consumers A.absId, ∀ outs, c₀.remAbs A.absId cid outs ⊢ c₁.remAbs A.absId cid outs)
    (hremShr_self : ∀ cid ∈ c₀.consumers A.absId, c₀.remAbsShr A.absId cid ⊢ c₁.remAbsShr A.absId cid)
    (hct_waits : ∀ pid ∈ A.waitsOn, c₁.edgeChildTys pid A.absId = c₀.edgeChildTys pid A.absId ∧
      (∀ outs, c₁.remAbs pid A.absId outs ⊢ c₀.remAbs pid A.absId outs) ∧
      (c₁.remAbsShr pid A.absId ⊢ c₀.remAbsShr pid A.absId))
    (hbor_out : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr,
      c₀.resBor p.1 v shr ⊢ c₁.resBor p.1 v shr)
    (hloan_out : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv,
      c₀.resLoan p.1 v shr hv ⊢ c₁.resLoan p.1 v shr hv)
    (hpend_l : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → ∀ v shr,
      c₁.resBor ℓ v shr ⊢ c₀.resBor ℓ v shr)
    (hpend_b : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
      c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ ∧
      (∀ v shr hv, c₁.resLoan ℓ v shr hv ⊢ c₀.resLoan ℓ v shr hv))
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ c₀ q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ c₁ q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · exact .rfl
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hb, %hq, %hdisj_t, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hb, hq, hdisj_t, hin_w⟩
  iframe Hraw Hpsh Hpmut Hres
  iapply (InterpAbsNested.congr_ctx_on hcons_self hct_self hrem_self hremShr_self
    hct_waits hbor_out hloan_out hpend_l hpend_b (extraOuts := extraOuts) (extraIn := extraIn)
    (extraShrOuts := extraShrOuts) (extraShrIn := extraShrIn) hin_w)
  iexact Hinter

theorem OwnAbsListNested.congr_ctx_on {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {c₀ c₁ : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (h : ∀ A ∈ abs,
      c₁.consumers A.absId = c₀.consumers A.absId ∧
      (∀ cid ∈ c₀.consumers A.absId, c₀.edgeChildTys A.absId cid = c₁.edgeChildTys A.absId cid) ∧
      (∀ cid ∈ c₀.consumers A.absId, ∀ outs, c₀.remAbs A.absId cid outs ⊢ c₁.remAbs A.absId cid outs) ∧
      (∀ cid ∈ c₀.consumers A.absId, c₀.remAbsShr A.absId cid ⊢ c₁.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, c₁.edgeChildTys pid A.absId = c₀.edgeChildTys pid A.absId ∧
        (∀ outs, c₁.remAbs pid A.absId outs ⊢ c₀.remAbs pid A.absId outs) ∧
        (c₁.remAbsShr pid A.absId ⊢ c₀.remAbsShr pid A.absId)) ∧
      (∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr,
        c₀.resBor p.1 v shr ⊢ c₁.resBor p.1 v shr) ∧
      (∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv,
        c₀.resLoan p.1 v shr hv ⊢ c₁.resLoan p.1 v shr hv) ∧
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → ∀ v shr,
        c₁.resBor ℓ v shr ⊢ c₀.resBor ℓ v shr) ∧
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
        c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ ∧
        (∀ v shr hv, c₁.resLoan ℓ v shr hv ⊢ c₀.resLoan ℓ v shr hv))) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ c₀ fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ c₁ fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h A (List.mem_of_getElem? hk)
    exact OwnAbsEntryNested.congr_ctx_on h1 h2 h3 h4 h5 h6 h7 h8 h9

theorem OwnAbsEntryNested.extract_dom_join {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜(∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
       (∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ)⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨_, %hq, _, _⟩, _, _, _, _, ⟨%hfout, _⟩⟩
    ipureintro; exact ⟨hq, hfout⟩
  · iintro ⟨_, %v_back, _, %hq, %hf, %hwf, _⟩
    ipureintro
    refine ⟨fun ℓ hsome => by simp [hq ℓ] at hsome, fun ℓ => ?_⟩
    rw [hf ℓ]
    have hv_ok := ((LLBCSharp.RegionAbs.staticWF_iff A).mp hwf).2.2.2.2
    have hfalse : A.containsTopBorrowShrRes ℓ = Bool.false := by
      simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, List.any_eq_false]
      intro v hv
      have hst := hv_ok v hv
      cases v <;> simp [LLBCSharp.Val.isStaticAbsVal] at hst <;> simp [LLBCSharp.Val.containsTopBorrowShrRes]
    rw [hfalse]; rfl

theorem OwnAbsEntryNested.congr_fracs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q₀ q₁ f₀ f₁ : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hq : q₁ = q₀) (hf : f₁ = f₀) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q₀ f₀ A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q₁ f₁ A
        extraOuts extraIn extraShrOuts extraShrIn := by
  subst hq hf; exact .rfl

theorem OwnAbsListNested.congr_fracs_join {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q₀ q₁ f₀ f₁ : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hq : ∀ A ∈ abs, q₁ A.absId = q₀ A.absId)
    (hf : ∀ A ∈ abs, f₁ A.absId = f₀ A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx q₀ f₀ abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx q₁ f₁ abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_fracs (hq A (List.mem_of_getElem? hk)) (hf A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.pushAbs_join {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (abs : List RegionAbs) (A : RegionAbs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut (abs ++ [A])
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) := by
  dsimp only [OwnAbsListNested]
  exact (BI.BigSepL.bigSepL_append).trans
    (BI.sep_congr_right (BI.BigSepL.bigSepL_cons.trans BI.sep_emp))

theorem OwnAbsListNested.focus_abs_join {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hnodup : (abs.map RegionAbs.absId).Nodup) (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId))
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsListNested]
      rw [List.filter_cons, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsListNested] at ih ⊢
      rw [List.filter_cons]
      simp only [bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

theorem OwnStateNested.extract_pure {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    let f_total := FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
       (stateValSymBs Ω).Nodup ∧
       (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
       (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
         ∃ sr, S_sym p.symId = some sr ∧
           (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
       ls_pool.Nodup ∧
       (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
       (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
       (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
         f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
       (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
         optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
       (∀ ℓ q, qTargets ℓ = some q →
         Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
       (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
       (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
         ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
           ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
       ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
       (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
         Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
       (∀ ℓ us, S_ext ℓ = some us →
         (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
       (∀ P ∈ Ω.abs,
         (ctx.consumers P.absId).Nodup ∧
         (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
         (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
         ctx.consumers P.absId = P.consumers)⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  intro _
  unfold OwnStateNested
  iintro ⟨%edges, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact hp
  iexists edges
  isplitl []; · ipureintro; exact ⟨hp, hedges⟩
  iframe Henv Habs Hpool Hsb

private theorem OwnStateNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback : ∀ A ∈ Ω.abs, ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ' := by
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_env, hshr_abs, hqt, hS, ?_,
      hagree.congr_env (fun σ hnf => by simpa [SemEnv.getVar] using (hsym σ hnf).symm),
      hL_ext, hS_ext, hdag⟩, hedges⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns,
      hm.congr_env (fun σ hc => by
        simpa [SemEnv.getVar] using (hsym σ (not_freshSym_of_findSharedLoanVal? hf hc)).symm)⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (fun hnb => by simpa [SemEnv.getVar] using hid id v hget hnb) fun σ hcs => by
        simpa [SemEnv.getVar] using (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_env hback) $$ Habs
  · iframe Hpool Hsb

theorem OwnStateNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → S_sym' σ = S_sym σ)
    (hproj_sym : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId := by
      intro A hA p hp hnp
      exact hsym p.symId fun hf => hf (Or.inr ⟨A, hA,
        (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨p, hp,
          (LLBCSharp.AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩))⟩)) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym' uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd,
      fun σ hmem => by
        rw [hsym σ (fun hf => hf (mem_stateValSymBs_imp_containsSym hmem))]
        exact hsb_some σ hmem,
      fun A hA p hp hnp => by
        rw [hproj_sym A hA p hp hnp]; exact hproj_some A hA p hp hnp,
      hls, hcov, hpool_res, hshr_env, hshr_abs, hqt, hS, ?_, hagree,
      hL_ext, hS_ext, hdag⟩, hedges⟩
    intro ℓ v_shr hf
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns,
      hm.congr_symCtx (fun σ hc => (hsym σ (not_freshSym_of_findSharedLoanVal? hf
        (valContainsSym_of_valContainsSymB hc))).symm)⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_symCtx fun σ hcs =>
        (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx fun A hA σ hcs =>
      hsym σ (fun hf => hf (Or.inr ⟨A, hA, (Bool.or_eq_true _ _).mpr (Or.inr hcs)⟩))) $$ Habs
  isplitl [Hpool]; · iexact Hpool
  · iapply (symRawShrBagOf_congr_symCtx fun σ hmem =>
      hsym σ (fun hf => hf (mem_stateValSymBs_imp_containsSym hmem))) $$ Hsb

/-! ## Section 2: `stateRel_clearAbs_nested_sound` & `stateRel_absTaintNoPureShr_nested_sound` -/

/-- Stage 1b `clearAbs` soundness over `OwnStateNested` (with `hwaits : A.waitsOn = []` and
    `hnoWaiter`), plus preservation of `State.WaitsOnWF` and `State.PendingProjWF`. -/
theorem stateRel_clearAbs_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hu : Ω_l.UniqueLoanShr) (hwf_wo : Ω_l.WaitsOnWF) (hwf_pp : Ω_l.PendingProjWF)
    (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
    (_hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ ⊢
      ⌜(Ω_l.removeAbs A.absId).WaitsOnWF ∧ (Ω_l.removeAbs A.absId).PendingProjWF⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext (Ω_l.removeAbs A.absId) ρ := by
  have hmem := List.mem_of_find?_eq_some hA
  have hwf_wo' := StateRelITree.clearAbs_preserves_waitsOnWF hnoWaiter hwf_wo
  have hwf_pp' := StateRelITree.clearAbs_preserves_pendingProjWF hA hempty hnoWaiter huniq hwf_pp
  have hA_no_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    simp [LLBCSharp.RegionAbs.containsBorrowShrRes, hempty.1]
  have hA_no_ls : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    simp [LLBCSharp.RegionAbs.containsLoanShr, hempty.1]
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hall : Ω_l.AllUniqueAbs := hnd
  have hedges' : HandoffEdgesWF (Ω_l.removeAbs A.absId) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    have hPne : P.absId ≠ A.absId := fun heq => hnoWaiter C hC (heq ▸ hPid ▸ hPw)
    have hCne : C.absId ≠ A.absId := fun heq => by
      have hCA := eq_of_find?_of_countP_le_one hA huniq hC (beq_iff_eq.mpr heq)
      subst hCA; rw [_hwaits] at hPw; cases hPw
    exact ⟨⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hPne⟩, hPid⟩,
      ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hCne⟩, hCid, hPw⟩⟩
  have hfind_rem : ∀ ℓ, (Ω_l.removeAbs A.absId).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_clearAbs hall hu hA hempty ℓ
  icases (OwnAbsListNested.focus_abs_join hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  icases OwnAbsEntryNested.extract_dom_join $$ HA with ⟨_, ⟨%hq_dom, %hf_dom⟩⟩
  have hqreq_none : ∀ ℓ, fracsAbsReq A.absId ℓ = none := fun ℓ => by
    cases h : fracsAbsReq A.absId ℓ with
    | none => rfl
    | some _ => have := hq_dom ℓ (by simp [h]); rw [hA_no_ls ℓ] at this; cases this
  have hfout_none : ∀ ℓ, fracsAbsOut A.absId ℓ = none := fun ℓ => by
    cases h : fracsAbsOut A.absId ℓ with
    | none => rfl
    | some _ =>
      have := hf_dom ℓ
      rw [h, LLBCSharp.RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hA_no_br ℓ)] at this
      cases this
  have hfold_out : foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsAbsOut = foldAbsFrac Ω_l.abs fracsAbsOut := by
    rw [foldAbsFrac_removeAbs fracsAbsOut hmem hnd]; funext ℓ; dsimp only [FracMap.add]
    rw [hfout_none ℓ]; rfl
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω_l.removeAbs A.absId).env fracsEnv)
        (foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsAbsOut)) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsAbsOut)) ℓ := fun ℓ => by
    rw [hfold_out]; rfl
  have hclshr_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ =>
    ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩, fun h => h.imp id fun ⟨B, hB, hc⟩ => by
      refine ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq); subst hBA; rw [hA_no_ls ℓ] at hc; cases hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ =>
    ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩, fun h => h.imp id fun ⟨B, hB, hc⟩ => by
      refine ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq); subst hBA; rw [hA_no_br ℓ] at hc; cases hc⟩
  have hsb_perm : (stateValSymBs (Ω_l.removeAbs A.absId)).Perm (stateValSymBs Ω_l) := by
    dsimp only [LLBCSharp.State.removeAbs, stateValSymBs]
    have hrem := absValSymBs_removeAbs hmem hnd
    have hnil : A.vals.flatMap valAllSymBs = [] := by simp [hempty.1]
    rw [hnil, List.nil_append] at hrem
    exact List.Perm.append_left _ hrem.symm
  have hnd' : ((Ω_l.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω_l.removeAbs A.absId).containsLoan ℓ ∧
      ¬ (Ω_l.removeAbs A.absId).containsLoanShr ℓ ∧
      ¬ (Ω_l.removeAbs A.absId).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    have hA_no_loan : A.containsLoan ℓ = Bool.false := by
      simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
        LLBCSharp.RegionAbs.containsProjsLoan, hempty]
    have hA_no_lm : A.containsLoanMut ℓ = Bool.false := by
      simp [LLBCSharp.RegionAbs.containsLoanMut, hempty.1]
    refine ⟨?_, ?_, ?_, heqL⟩
    · rcases hcl with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
        have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
        subst hBA; rw [hA_no_loan] at hc; cases hc
    · exact fun hc => hnshr ((hclshr_eq ℓ).mp hc)
    · rintro (hE | ⟨B, hB, hc⟩)
      · exact hnmut (.inl hE)
      · exact hnmut (.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
  isplitl []; · ipureintro; exact ⟨hwf_wo', hwf_pp'⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd', hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm),
      fun B hB p hp hnp => hproj_some B (List.mem_filter.mp hB).1 p hp hnp,
      hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      fun ℓ ⟨id, v, hg, hc⟩ => by rw [hft_eq ℓ]; exact hshr_e ℓ ⟨id, v, hg, hc⟩,
      fun ℓ B hB hc => by rw [hft_eq ℓ]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hc,
      fun ℓ q hq => by
        obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
        exact ⟨(hcbor_eq ℓ).mpr hb, fun hc => hn ((hclshr_eq ℓ).mp hc), by rw [hft_eq ℓ]; exact hf⟩,
      fun ℓ hs => by rw [hft_eq ℓ] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind_rem ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ),
      hL_ext', hS_ext,
      fun P hP => by
        obtain ⟨hnd_c, hiff, hect, hcons⟩ := hdag P (List.mem_filter.mp hP).1
        refine ⟨hnd_c, fun cid => ?_, hect, hcons⟩
        constructor
        · intro hmem
          obtain ⟨C, hC, hCid, hPw⟩ := (hiff cid).mp hmem
          have hCne : C.absId ≠ A.absId := fun heq => by
            have hCA := eq_of_find?_of_countP_le_one hA huniq hC (beq_iff_eq.mpr heq)
            subst hCA; rw [_hwaits] at hPw; cases hPw
          exact ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hCne⟩, hCid, hPw⟩
        · rintro ⟨C, hC, hCid, hPw⟩
          exact (hiff cid).mpr ⟨C, (List.mem_filter.mp hC).1, hCid, hPw⟩⟩, hedges'⟩
  dsimp only [LLBCSharp.State.removeAbs] at hsb_perm ⊢
  iframe Henv Habs_rem Hpool
  · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem OwnAbsEntryNested.taintNoPureShr {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hnotStatic : A.isStatic = Bool.false) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out
        { A with noPureShr := Bool.true } extraOuts extraIn extraShrOuts extraShrIn := by
  let A' : RegionAbs := { A with noPureShr := Bool.true }
  change OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
      extraOuts extraIn extraShrOuts extraShrIn ⊢
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A'
      extraOuts extraIn extraShrOuts extraShrIn
  have his : A'.isStatic = Bool.false := hnotStatic
  have hv : A'.vals = A.vals := rfl
  have hp : A'.projs = A.projs := rfl
  have hw : A'.waitsOn = A.waitsOn := rfl
  have hid : A'.absId = A.absId := rfl
  have hcls : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ := fun _ => rfl
  have hctbr : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := fun _ => rfl
  have hall_in : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := rfl
  have hall_out : A'.allOutSlotData = A.allOutSlotData := rfl
  have hlm : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
  have hbm : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
  have hn_lm : A'.numLoansMut = A.numLoansMut := rfl
  have hpld : A'.projLoansData = A.projLoansData := rfl
  have hn_in : A'.numInSlots = A.numInSlots := rfl
  have hppld : A'.pendingProjLoansData = A.pendingProjLoansData := rfl
  have hn_bm : A'.numBorrowsMut = A.numBorrowsMut := rfl
  have hn_out : A'.numOutSlots = A.numOutSlots := rfl
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  simp only [hnotStatic, his, Bool.false_eq_true, ↓reduceIte, hv, hp, hw, hid, hcls, hctbr,
    hall_in, hall_out, hlm, hbm, hn_lm, hpld, hn_in, hppld, hn_bm, hn_out]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hq, %hdisj_t, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, ⟨%hfout, Hboth⟩⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback, hq, hdisj_t, hin_w⟩
  iframe Hraw Hpsh Hpmut Hres
  isplitl []; · ipureintro; exact hfout
  isplit
  · iintro ⟨%hp1, %hnp⟩; cases hnp
  · icases BI.and_elim_r $$ Hboth with Hfun
    iexact Hfun

/-- Stage 1b `absTaintNoPureShr` soundness over `OwnStateNested`, plus preservation of
    `State.WaitsOnWF` and `State.PendingProjWF`. -/
theorem stateRel_absTaintNoPureShr_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hwf_wo : Ω_l.WaitsOnWF) (hwf_pp : Ω_l.PendingProjWF)
    (hA : Ω_l.findAbs? A.absId = some A) (huniq : Ω_l.UniqueAbsAt A.absId)
    (hnotStatic : A.isStatic = Bool.false) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ ⊢
      ⌜(Ω_l.updateAbsNoPureShr A.absId Bool.true).WaitsOnWF ∧
        (Ω_l.updateAbsNoPureShr A.absId Bool.true).PendingProjWF⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
        (Ω_l.updateAbsNoPureShr A.absId Bool.true) ρ := by
  let upd : RegionAbs → RegionAbs := fun B =>
    if B.absId == A.absId then { B with noPureShr := Bool.true } else B
  have hwf_wo' : (Ω_l.updateAbsNoPureShr A.absId Bool.true).WaitsOnWF := by
    dsimp only [LLBCSharp.State.updateAbsNoPureShr]
    exact hwf_wo.of_map_abs (fun B => by split <;> rfl) (fun B => by split <;> rfl)
  have hwf_pp' : (Ω_l.updateAbsNoPureShr A.absId Bool.true).PendingProjWF := {
    loan_ty := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
      split at hEq <;> subst hEq <;> exact hwf_pp.loan_ty C₀ hC₀ ℓ' τ' R' hp
    loan_borrow := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
      have hres : ∃ B ∈ Ω_l.abs, Val.borrowMut ℓ' (.ignored τ') ∈ B.vals ∧ B.absId ∈ C.waitsOn := by
        split at hEq <;> subst hEq <;> exact hwf_pp.loan_borrow C₀ hC₀ ℓ' τ' R' hp
      obtain ⟨B, hB, hbm, hBw⟩ := hres
      exact ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> exact hbm, by split <;> exact hBw⟩
    borrow_ty := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
      split at hEq <;> subst hEq <;> exact hwf_pp.borrow_ty C₀ hC₀ ℓ' τ' R' hp
    borrow_loan := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
      have hres : (∃ id v, Ω_l id = some v ∧ v.containsLoanMut ℓ' = Bool.true) ∨
          (∃ B ∈ Ω_l.abs, B.containsLoanMut ℓ' = Bool.true) := by
        split at hEq <;> subst hEq <;> exact hwf_pp.borrow_loan C₀ hC₀ ℓ' τ' R' hp
      rcases hres with ⟨id, v, hid, hv⟩ | ⟨B, hB, hb⟩
      · exact .inl ⟨id, v, hid, hv⟩
      · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> exact hb⟩
  }
  have hupd_absId : ∀ B, (upd B).absId = B.absId := fun B => by dsimp only [upd]; split <;> rfl
  have hupd_vals : ∀ B, (upd B).vals = B.vals := fun B => by dsimp only [upd]; split <;> rfl
  have hupd_projs : ∀ B, (upd B).projs = B.projs := fun B => by dsimp only [upd]; split <;> rfl
  have hupd_waits : ∀ B, (upd B).waitsOn = B.waitsOn := fun B => by dsimp only [upd]; split <;> rfl
  have hupd_cons : ∀ B, (upd B).consumers = B.consumers := fun B => by
    dsimp only [upd]; split <;> rfl
  have hupd_eotf : ∀ B cid, (upd B).edgeOutTysFor cid = B.edgeOutTysFor cid := fun B cid => by
    dsimp only [upd]; split <;> rfl
  have hupd_cls : ∀ B ℓ, (upd B).containsLoanShr ℓ = B.containsLoanShr ℓ := fun B ℓ => by
    dsimp only [upd]; split <;> rfl
  have hupd_cbr : ∀ B ℓ, (upd B).containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun B ℓ => by
    dsimp only [upd]; split <;> rfl
  have hupd_clm : ∀ B ℓ, (upd B).containsLoanMut ℓ = B.containsLoanMut ℓ := fun B ℓ => by
    dsimp only [upd]; split <;> rfl
  have hfind_upd : ∀ ℓ, (Ω_l.updateAbsNoPureShr A.absId Bool.true).findSharedLoanVal? ℓ =
      Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ
    simp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.updateAbsNoPureShr]
    congr 1; funext _
    generalize Ω_l.abs = xs
    induction xs with
    | nil => rfl
    | cons B rest ih =>
      simp only [List.map_cons, List.findSome?_cons]
      rw [show (if (B.absId == A.absId) = true then { B with noPureShr := Bool.true } else B).vals =
          B.vals from by cases (B.absId == A.absId) <;> rfl, ih]
  have hfold_out : foldAbsFrac (Ω_l.updateAbsNoPureShr A.absId Bool.true).abs fracsAbsOut =
      foldAbsFrac Ω_l.abs fracsAbsOut := by
    dsimp only [LLBCSharp.State.updateAbsNoPureShr, foldAbsFrac]
    generalize Ω_l.abs = xs
    induction xs with
    | nil => rfl
    | cons B rest ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons,
        show (if (B.absId == A.absId) = true then { B with noPureShr := Bool.true } else B).absId =
          B.absId from by cases (B.absId == A.absId) <;> rfl, ih]
  have hsb_eq : stateValSymBs (Ω_l.updateAbsNoPureShr A.absId Bool.true) = stateValSymBs Ω_l := by
    simp only [stateValSymBs, LLBCSharp.State.updateAbsNoPureShr]
    congr 1
    generalize Ω_l.abs = xs
    induction xs with
    | nil => rfl
    | cons B rest ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
        show (if (B.absId == A.absId) = true then { B with noPureShr := Bool.true } else B).vals =
          B.vals from by cases (B.absId == A.absId) <;> rfl, ih]
  have hnd_eq : (Ω_l.updateAbsNoPureShr A.absId Bool.true).abs.map RegionAbs.absId =
      Ω_l.abs.map RegionAbs.absId := State.abs_map_absId_updateAbsNoPureShr Ω_l A.absId Bool.true
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsNoPureShr A.absId Bool.true).containsLoanShr ℓ ↔
      Ω_l.containsLoanShr ℓ := fun ℓ => by
    simp only [LLBCSharp.State.containsLoanShr, LLBCSharp.State.updateAbsNoPureShr, List.mem_map]
    constructor
    · rintro (h | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
      · exact .inl h
      · exact .inr ⟨B, hB, hupd_cls B ℓ ▸ hc⟩
    · rintro (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · exact .inr ⟨upd B, ⟨B, hB, rfl⟩, (hupd_cls B ℓ).symm ▸ hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsNoPureShr A.absId Bool.true).containsBorrowShrRes ℓ ↔
      Ω_l.containsBorrowShrRes ℓ := fun ℓ => by
    simp only [LLBCSharp.State.containsBorrowShrRes, LLBCSharp.State.updateAbsNoPureShr, List.mem_map]
    constructor
    · rintro (h | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
      · exact .inl h
      · exact .inr ⟨B, hB, hupd_cbr B ℓ ▸ hc⟩
    · rintro (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · exact .inr ⟨upd B, ⟨B, hB, rfl⟩, (hupd_cbr B ℓ).symm ▸ hc⟩
  have hcl_eq : ∀ ℓ, (Ω_l.updateAbsNoPureShr A.absId Bool.true).containsLoan ℓ ↔
      Ω_l.containsLoan ℓ := State.containsLoan_updateAbsNoPureShr Ω_l A.absId Bool.true
  have hclm_eq : ∀ ℓ, (Ω_l.updateAbsNoPureShr A.absId Bool.true).containsLoanMut ℓ ↔
      Ω_l.containsLoanMut ℓ := fun ℓ => by
    simp only [LLBCSharp.State.containsLoanMut, LLBCSharp.State.updateAbsNoPureShr, List.mem_map]
    constructor
    · rintro (h | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
      · exact .inl h
      · exact .inr ⟨B, hB, hupd_clm B ℓ ▸ hc⟩
    · rintro (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · exact .inr ⟨upd B, ⟨B, hB, rfl⟩, (hupd_clm B ℓ).symm ▸ hc⟩
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hedges' : HandoffEdgesWF (Ω_l.updateAbsNoPureShr A.absId Bool.true) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    exact ⟨⟨upd P, List.mem_map.mpr ⟨P, hP, rfl⟩, (hupd_absId P).trans hPid⟩,
      ⟨upd C, List.mem_map.mpr ⟨C, hC, rfl⟩, (hupd_absId C).trans hCid, (hupd_waits C).symm ▸ hPw⟩⟩
  isplitl []; · ipureintro; exact ⟨hwf_wo', hwf_pp'⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd_eq ▸ hnd, hsb_eq ▸ hsb_nd,
      fun σ hm => hsb_some σ (hsb_eq ▸ hm),
      fun B hB p hp hnp => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact hproj_some B₀ hB₀ p (hupd_projs B₀ ▸ hp) hnp,
      hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      fun ℓ hmem => by
        rw [hfold_out]; exact hshr_e ℓ hmem,
      fun ℓ B hB hc => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        rw [hfold_out]
        change optQpLe (fracsAbsReq (upd B₀).absId ℓ) _
        rw [hupd_absId B₀]
        exact hshr_a ℓ B₀ hB₀ (hupd_cls B₀ ℓ ▸ hc),
      fun ℓ q hq => by
        obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
        rw [hfold_out]
        exact ⟨(hcbor_eq ℓ).mpr hb, fun hc => hn ((hclshr_eq ℓ).mp hc), hf⟩,
      fun ℓ hs => by
        rw [hfold_out] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind_upd ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind_upd ℓ) (fun ℓ _ => hfind_upd ℓ),
      fun ℓ ℓ_pl hLe => by
        obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨(hcl_eq ℓ).mpr hcl, fun hc => hnshr ((hclshr_eq ℓ).mp hc),
          fun hc => hnmut ((hclm_eq ℓ).mp hc), heqL⟩,
      hS_ext,
      fun P hP => by
        obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
        obtain ⟨hnd_c, hiff, hect, hcons⟩ := hdag P₀ hP₀
        refine ⟨by rw [hupd_absId]; exact hnd_c, fun cid => ?_,
          fun cid => by rw [hupd_absId, hupd_eotf]; exact hect cid,
          by rw [hupd_absId, hupd_cons]; exact hcons⟩
        rw [hupd_absId]
        constructor
        · intro hmem
          obtain ⟨C, hC, hCid, hPw⟩ := (hiff cid).mp hmem
          exact ⟨upd C, List.mem_map.mpr ⟨C, hC, rfl⟩, (hupd_absId C).trans hCid,
            (hupd_waits C).symm ▸ hPw⟩
        · rintro ⟨C', hC', hCid, hPw⟩
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
          exact (hiff cid).mpr ⟨C, hC, (hupd_absId C).symm.trans hCid,
            (hupd_waits C) ▸ hPw⟩⟩, hedges'⟩
  isplitl [Henv]; · dsimp only [LLBCSharp.State.updateAbsNoPureShr]; iexact Henv
  isplitl [Habs]
  · dsimp only [LLBCSharp.State.updateAbsNoPureShr, OwnAbsListNested]
    rw [BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono fun {_ B} hget => ?_)
    · cases hB : B.absId == A.absId
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
      · simp only [↓reduceIte]
        have hBA := eq_of_find?_of_countP_le_one hA huniq (List.mem_of_getElem? hget) hB
        subst hBA
        exact OwnAbsEntryNested.taintNoPureShr hnotStatic
    · iexact Habs
  · rw [hsb_eq]; iframe Hpool Hsb

/-! ## Section 3: `mergeAbsWaits` Core Helpers (`remapWaitingBacks` & Stage 1b `MergeAbs`) -/

/-- Stage 1b `remapMergedChildOutBack` using both `origSlots` and post-merge `newSlots`. -/
def remapMergedChildOutBackCore {E : LeanDev.ITree.Effect} (a_new a₀ a₁ : AbsId)
    (origSlots newSlots : List (LLBCSharp.SlotKey × DataTy))
    (backC : BackClosure E) : BackClosure E :=
  fun newVals =>
    let remapKey : LLBCSharp.SlotKey → LLBCSharp.SlotKey
      | .childOut pid cid idx =>
        if pid == a₀ || pid == a₁ then .childOut a_new cid idx
        else .childOut pid cid idx
      | k => k
    let newTable := newSlots.zip newVals
    backC (origSlots.map (fun (k, τ) => lookupSlotDataVal newTable (remapKey k, τ)))

/-- Stage 1b `remapWaitingBacks` passing `C.allInSlotData` and `C_after.allInSlotData`. -/
def remapWaitingBacksCore {E : LeanDev.ITree.Effect} (a_new a₀ a₁ : AbsId)
    (edgeTys : AbsId → AbsId → List DataTy) : List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | C :: rest, ρ =>
    let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
      if pid == a_new then edgeTys a₀ cid ++ edgeTys a₁ cid
      else if cid == a_new then edgeTys pid a₀ ++ edgeTys pid a₁
      else edgeTys pid cid
    let C_after := (C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
    let ρ' :=
      if C.absId != a₀ && C.absId != a₁ && (C.waitsOn.contains a₀ || C.waitsOn.contains a₁) then
        match ρ.getBack C.absId with
        | some backC =>
          ρ.setBack C.absId (remapMergedChildOutBackCore a_new a₀ a₁
            (C.allInSlotData edgeTys) (C_after.allInSlotData edgeTys') backC)
        | none => ρ
      else ρ
    remapWaitingBacksCore a_new a₀ a₁ edgeTys rest ρ'

/-- Stage 1b `synthesizeMergeAbsWaitsITree` operating on `allInSlotData`, `allOutSlotData`,
    and `childVals₀ ++ childVals₁` with per-edge `childOut` slot remapping. -/
def synthesizeMergeAbsWaitsCoreITree {E : LeanDev.ITree.Effect} {R : Type}
    (Ω_l : State) (A₀ A₁ A : RegionAbs)
    (edgeTys : AbsId → AbsId → List DataTy) (k : ContITree E R) : ContITree E R :=
  let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
    if pid == A.absId then edgeTys A₀.absId cid ++ edgeTys A₁.absId cid
    else if cid == A.absId then edgeTys pid A₀.absId ++ edgeTys pid A₁.absId
    else edgeTys pid cid
  let remapCons (c_old : AbsId) : LLBCSharp.SlotKey → LLBCSharp.SlotKey
    | .childOut p c idx => if c == c_old then .childOut p A.absId idx else .childOut p c idx
    | k => k
  fun ρ =>
    match ρ.getBack A₁.absId, ρ.getBack A₀.absId with
    | some back₁, some back₀ =>
      let back : BackClosure E := fun allIns =>
        let inTable := (A.allInSlotData edgeTys').zip allIns
        let argsFor₁ := (A₁.allInSlotData edgeTys).map
          (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
        LeanDev.ITree.ITree.bind (back₁ argsFor₁) fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
          let argsFor₀ := (A₀.allInSlotData edgeTys).map
            (fun (k, τ) =>
              lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
                (remapCons A₀.absId k, τ))
          LeanDev.ITree.ITree.bind (back₀ argsFor₀) fun allOuts₀ =>
            let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
            let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
            let outTable₀ := A₀.allOutSlotData.zip outVals₀
            let mergedOutVals := A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
            .ret (mergedOutVals ++ childVals₀ ++ childVals₁)
      k (remapWaitingBacksCore A.absId A₀.absId A₁.absId
        edgeTys Ω_l.abs (ρ.setBack A.absId back))
    | _, _ => LeanDev.ITree.ITree.ub

def remapMergeSlotKey (a_new a₀ a₁ : AbsId) :
    LLBCSharp.SlotKey → LLBCSharp.SlotKey
  | .childOut pid cid idx =>
    let pid' := if pid == a₀ || pid == a₁ then a_new else pid
    let cid' := if cid == a₀ || cid == a₁ then a_new else cid
    .childOut pid' cid' idx
  | k => k

private theorem remapMergeSlotKey_not_childOut (a_new a₀ a₁ : AbsId)
    {k : LLBCSharp.SlotKey} (hn : ∀ pid cid idx, k ≠ .childOut pid cid idx) :
    remapMergeSlotKey a_new a₀ a₁ k = k := by
  cases k with
  | childOut pid cid idx => exact absurd rfl (hn pid cid idx)
  | loan _ | symProj _ _ | pending _ _ => rfl

private def rwMergeId (a_new a₀ a₁ id : AbsId) : AbsId :=
  if (if id == a₀ then a_new else id) == a₁ then a_new
  else if id == a₀ then a_new else id

private theorem rwMergeId_left (a_new a₀ a₁ : AbsId) :
    rwMergeId a_new a₀ a₁ a₀ = a_new := by
  dsimp only [rwMergeId]; simp only [beq_self_eq_true, ↓reduceIte]; split <;> rfl

private theorem rwMergeId_right {a_new a₀ a₁ : AbsId} (hne : a₀ ≠ a₁) :
    rwMergeId a_new a₀ a₁ a₁ = a_new := by
  dsimp only [rwMergeId]; simp [beq_false_of_ne hne.symm]

private theorem rwMergeId_other {a_new a₀ a₁ x : AbsId} (h0 : x ≠ a₀) (h1 : x ≠ a₁) :
    rwMergeId a_new a₀ a₁ x = x := by
  dsimp only [rwMergeId]; simp [beq_false_of_ne h0, beq_false_of_ne h1]

private theorem flatMap_congr_mem {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Context extension for `mergeAbsWaits` replacing `A₀, A₁` residuals with `A`. -/
def mergeWaitsCtx (ctx : NestedResCtx GF) (A₀ A₁ A : RegionAbs) : NestedResCtx GF :=
  { ctx with
    consumers := fun id =>
      if id == A.absId then ctx.consumers A₀.absId ++ ctx.consumers A₁.absId
      else (ctx.consumers id).map (rwMergeId A.absId A₀.absId A₁.absId)
    edgeChildTys := fun pid cid =>
      if pid == A.absId then ctx.edgeChildTys A₀.absId cid ++ ctx.edgeChildTys A₁.absId cid
      else if cid == A.absId then ctx.edgeChildTys pid A₀.absId ++ ctx.edgeChildTys pid A₁.absId
      else if cid == A₀.absId || cid == A₁.absId then []
      else ctx.edgeChildTys pid cid
    remAbs := fun pid cid outs =>
      if pid == A.absId then
        if cid ∈ ctx.consumers A₀.absId then ctx.remAbs A₀.absId cid outs
        else ctx.remAbs A₁.absId cid outs
      else if cid == A.absId then
        if A₀.absId ∈ ctx.consumers pid then ctx.remAbs pid A₀.absId outs
        else ctx.remAbs pid A₁.absId outs
      else ctx.remAbs pid cid outs
    remAbsShr := fun pid cid =>
      if pid == A.absId then
        if cid ∈ ctx.consumers A₀.absId then ctx.remAbsShr A₀.absId cid
        else ctx.remAbsShr A₁.absId cid
      else if cid == A.absId then
        if A₀.absId ∈ ctx.consumers pid then ctx.remAbsShr pid A₀.absId
        else ctx.remAbsShr pid A₁.absId
      else ctx.remAbsShr pid cid
    loanChildSlot? := fun ℓ =>
      (ctx.loanChildSlot? ℓ).map (remapMergeSlotKey A.absId A₀.absId A₁.absId) }

private theorem allInSlotData_split (edgeChildTys : AbsId → AbsId → List DataTy) (A : RegionAbs) :
    A.allInSlotData edgeChildTys =
      (A.inSlotData ++ A.pendingProjLoansData) ++ A.childOutSlotData edgeChildTys := by
  simp [LLBCSharp.RegionAbs.allInSlotData, List.append_assoc]

private theorem childOutSlotData_cons (edgeChildTys : AbsId → AbsId → List DataTy)
    (consId : AbsId) (w : AbsId) (ws : List AbsId) :
    ((w :: ws).flatMap fun pid => (edgeChildTys pid consId).mapIdx fun idx dty =>
        (LLBCSharp.SlotKey.childOut pid consId idx, dty)) =
      ((edgeChildTys w consId).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut w consId idx, dty)) ++
      (ws.flatMap fun pid => (edgeChildTys pid consId).mapIdx fun idx dty =>
        (LLBCSharp.SlotKey.childOut pid consId idx, dty)) := by
  simp [List.flatMap_cons]

private theorem map_lookupSlotDataVal_childOut_block
    (table : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (hnd : (table.map Prod.fst).Nodup)
    (a_new a₀ a₁ : AbsId)
    (p_orig p_new c_orig c_new : AbsId) (ts : List DataTy) (vs : List DataVal)
    (hremap : ∀ idx, remapMergeSlotKey a_new a₀ a₁ (.childOut p_orig c_orig idx) =
      .childOut p_new c_new idx)
    (hlen : vs.length = ts.length)
    (hmem : ∀ idx (hi : idx < ts.length),
      ((LLBCSharp.SlotKey.childOut p_new c_new idx, ts[idx]), vs[idx]'(hlen ▸ hi)) ∈ table) :
    ((ts.mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut p_orig c_orig idx, dty)).map
      (fun p => lookupSlotDataVal table (remapMergeSlotKey a_new a₀ a₁ p.1, p.2))) = vs := by
  apply List.ext_getElem
  · simp [hlen]
  · intro idx hi₁ hi₂
    simp only [List.getElem_map, List.getElem_mapIdx]
    rw [hremap idx]
    exact lookupSlotDataVal_of_mem_nodup hnd (hmem idx (by simpa [hlen] using hi₂))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_rewriteWaits {ctx : NestedResCtx GF}
    {A₀ A₁ A C : RegionAbs} (hne : A₀.absId ≠ A₁.absId) (hCA : C.absId ≠ A.absId)
    (hcons0 : A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId)
    (hcons1 : A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId) :
    ∀ {ws : List AbsId},
      (∀ w ∈ ws, w ∈ C.waitsOn) →
      (∀ w ∈ ws, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId) →
      absChildOutShrInputs (mergeWaitsCtx ctx A₀ A₁ A) C.absId
        ((ws.map fun id => if id == A₀.absId then A.absId else id).map
          fun id => if id == A₁.absId then A.absId else id) ⊢
      absChildOutShrInputs ctx C.absId ws
  | [], _, _ => .rfl
  | w :: ws, hwC, hno => by
    dsimp only [List.map_cons, absChildOutShrInputs]
    refine BI.sep_mono ?_ (absChildOutShrInputs_rewriteWaits hne hCA hcons0 hcons1
      (fun x hx => hwC x (List.mem_cons_of_mem _ hx))
      (fun x hx => hno x (List.mem_cons_of_mem _ hx)))
    change (mergeWaitsCtx ctx A₀ A₁ A).remAbsShr (rwMergeId A.absId A₀.absId A₁.absId w) C.absId ⊢
      ctx.remAbsShr w C.absId
    have hw := hwC w List.mem_cons_self
    by_cases hw0 : w = A₀.absId
    · subst hw0
      have hmem := hcons0 hw
      rw [rwMergeId_left]
      dsimp only [mergeWaitsCtx]
      simp only [beq_self_eq_true, ↓reduceIte, hmem]
      exact .rfl
    · by_cases hw1 : w = A₁.absId
      · subst hw1
        have hnmem := hcons1 hw
        rw [rwMergeId_right hne]
        dsimp only [mergeWaitsCtx]
        simp only [beq_self_eq_true, ↓reduceIte, hnmem]
        exact .rfl
      · have hwA : w ≠ A.absId := hno w List.mem_cons_self hw0 hw1
        rw [rwMergeId_other hw0 hw1]
        dsimp only [mergeWaitsCtx]
        simp only [beq_false_of_ne hwA, beq_false_of_ne hCA, Bool.false_eq_true, ↓reduceIte]
        exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_rewriteWaits {ctx : NestedResCtx GF}
    {A₀ A₁ A C : RegionAbs} (hne : A₀.absId ≠ A₁.absId)
    (hCA : C.absId ≠ A.absId) (hC0 : C.absId ≠ A₀.absId) (hC1 : C.absId ≠ A₁.absId)
    {table : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hnd : (table.map Prod.fst).Nodup)
    (hcons0 : A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₁.absId C.absId = [])
    (hcons1 : A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₀.absId C.absId = []) :
    ∀ {ws : List AbsId} {remCh : List DataVal},
      (∀ w ∈ ws, w ∈ C.waitsOn) →
      (∀ w ∈ ws, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId) →
      (∀ pid dty idx dv,
        ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈
          (((ws.map fun id => if id == A₀.absId then A.absId else id).map
            fun id => if id == A₁.absId then A.absId else id).flatMap
              (fun id => ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys id C.absId).mapIdx
                fun j t => (LLBCSharp.SlotKey.childOut id C.absId j, t))).zip remCh →
        ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈ table) →
      absChildOutInputs (mergeWaitsCtx ctx A₀ A₁ A) C.absId
        ((ws.map fun id => if id == A₀.absId then A.absId else id).map
          fun id => if id == A₁.absId then A.absId else id) remCh ⊢
      absChildOutInputs ctx C.absId ws
        ((ws.flatMap fun pid => (ctx.edgeChildTys pid C.absId).mapIdx fun idx dty =>
            (LLBCSharp.SlotKey.childOut pid C.absId idx, dty)).map
          (fun p => lookupSlotDataVal table
            (remapMergeSlotKey A.absId A₀.absId A₁.absId p.1, p.2))) := by
  intro ws
  induction ws with
  | nil =>
    intro remCh _ _ _
    cases remCh with
    | nil => exact .rfl
    | cons _ _ => exact BI.false_elim
  | cons w ws ih =>
    intro remCh hwC hno hsub
    have hwC' : ∀ x ∈ ws, x ∈ C.waitsOn := fun x hx => hwC x (List.mem_cons_of_mem _ hx)
    have hno' : ∀ x ∈ ws, x ≠ A₀.absId → x ≠ A₁.absId → x ≠ A.absId := fun x hx =>
      hno x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons]
    let w' := rwMergeId A.absId A₀.absId A₁.absId w
    change absChildOutInputs (mergeWaitsCtx ctx A₀ A₁ A) C.absId (w' :: _) remCh ⊢ _
    by_cases hle : ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length ≤ remCh.length
    · have hlen_hd : (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length).length =
          ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length :=
        List.length_take_of_le hle
      have hzip_split :
          (((w' :: ((ws.map fun id => if id == A₀.absId then A.absId else id).map
            fun id => if id == A₁.absId then A.absId else id)).flatMap
            fun id => ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys id C.absId).mapIdx
              fun j t => (LLBCSharp.SlotKey.childOut id C.absId j, t)).zip remCh) =
          (((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).mapIdx
            fun j t => (LLBCSharp.SlotKey.childOut w' C.absId j, t)).zip
              (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length) ++
          (((ws.map fun id => if id == A₀.absId then A.absId else id).map
            fun id => if id == A₁.absId then A.absId else id).flatMap
            fun id => ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys id C.absId).mapIdx
              fun j t => (LLBCSharp.SlotKey.childOut id C.absId j, t)).zip
              (remCh.drop ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length) := by
        rw [childOutSlotData_cons]
        conv => lhs; rhs; rw [← List.take_append_drop
          ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length remCh]
        exact List.zip_append (by simp [hlen_hd])
      have hsub_tl : ∀ pid dty idx dv,
          ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈
            (((ws.map fun id => if id == A₀.absId then A.absId else id).map
              fun id => if id == A₁.absId then A.absId else id).flatMap
                (fun id => ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys id C.absId).mapIdx
                  fun j t => (LLBCSharp.SlotKey.childOut id C.absId j, t))).zip
                  (remCh.drop ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length) →
          ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈ table := fun pid dty idx dv hm =>
        hsub pid dty idx dv (hzip_split ▸ List.mem_append_right _ hm)
      have hsub_hd : ∀ pid dty idx dv,
          ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈
            (((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).mapIdx
              fun j t => (LLBCSharp.SlotKey.childOut w' C.absId j, t)).zip
                (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length) →
          ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈ table := fun pid dty idx dv hm =>
        hsub pid dty idx dv (hzip_split ▸ List.mem_append_left _ hm)
      have hw := hwC w List.mem_cons_self
      have hct_eq : (mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId = ctx.edgeChildTys w C.absId := by
        dsimp only [w']
        by_cases hw0 : w = A₀.absId
        · subst hw0
          have ⟨_, he1⟩ := hcons0 hw
          rw [rwMergeId_left]
          dsimp only [mergeWaitsCtx]
          simp only [beq_self_eq_true, ↓reduceIte, he1, List.append_nil]
        · by_cases hw1 : w = A₁.absId
          · subst hw1
            have ⟨_, he0⟩ := hcons1 hw
            rw [rwMergeId_right hne]
            dsimp only [mergeWaitsCtx]
            simp only [beq_self_eq_true, ↓reduceIte, he0, List.nil_append]
          · have hwA : w ≠ A.absId := hno w List.mem_cons_self hw0 hw1
            rw [rwMergeId_other hw0 hw1]
            dsimp only [mergeWaitsCtx]
            simp only [beq_false_of_ne hwA, beq_false_of_ne hCA, beq_false_of_ne hC0,
              beq_false_of_ne hC1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hrem_mono : (mergeWaitsCtx ctx A₀ A₁ A).remAbs w' C.absId
            (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length) ⊢
          ctx.remAbs w C.absId
            (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length) := by
        dsimp only [w']
        by_cases hw0 : w = A₀.absId
        · subst hw0
          have ⟨hmem0, _⟩ := hcons0 hw
          rw [rwMergeId_left]
          dsimp only [mergeWaitsCtx]
          simp only [beq_self_eq_true, ↓reduceIte, hmem0]; exact .rfl
        · by_cases hw1 : w = A₁.absId
          · subst hw1
            have ⟨hnmem0, _⟩ := hcons1 hw
            rw [rwMergeId_right hne]
            dsimp only [mergeWaitsCtx]
            simp only [beq_self_eq_true, ↓reduceIte, hnmem0]; exact .rfl
          · have hwA : w ≠ A.absId := hno w List.mem_cons_self hw0 hw1
            rw [rwMergeId_other hw0 hw1]
            dsimp only [mergeWaitsCtx]
            simp only [beq_false_of_ne hwA, beq_false_of_ne hCA, Bool.false_eq_true, ↓reduceIte]; exact .rfl
      have hhd_eq :
          ((ctx.edgeChildTys w C.absId).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut w C.absId idx, dty)).map
            (fun p => lookupSlotDataVal table (remapMergeSlotKey A.absId A₀.absId A₁.absId p.1, p.2)) =
          remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length := by
        refine map_lookupSlotDataVal_childOut_block table hnd A.absId A₀.absId A₁.absId
          w w' C.absId C.absId (ctx.edgeChildTys w C.absId)
          (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length)
          (fun idx => by
            dsimp only [remapMergeSlotKey, w']
            have hcf : (C.absId == A₀.absId || C.absId == A₁.absId) = Bool.false := by
              simp [beq_false_of_ne hC0, beq_false_of_ne hC1]
            rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hw0 : w = A₀.absId
            · subst hw0; rw [rwMergeId_left]; simp
            · by_cases hw1 : w = A₁.absId
              · subst hw1; rw [rwMergeId_right hne]; simp
              · rw [rwMergeId_other hw0 hw1]; simp [beq_false_of_ne hw0, beq_false_of_ne hw1])
          (by rw [hlen_hd, hct_eq])
          (fun idx hi => by
            have hi_n' : idx < (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length).length := by
              rw [hlen_hd, hct_eq]; exact hi
            have hj : idx < ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length := hlen_hd ▸ hi_n'
            have hmem_z := List.getElem_mem (l := (((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).mapIdx
              fun j t => (LLBCSharp.SlotKey.childOut w' C.absId j, t)).zip
                (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length))
              (n := idx) (by simp only [List.length_zip, List.length_mapIdx, hlen_hd, Nat.min_self]; exact hj)
            rw [List.getElem_zip, List.getElem_mapIdx] at hmem_z
            have hmem_t := hsub_hd w' ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId)[idx] idx _ hmem_z
            simpa [hct_eq] using hmem_t)
      have hdrop_len : (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length).length =
          (ctx.edgeChildTys w C.absId).length := by rw [hlen_hd, hct_eq]
      dsimp only [absChildOutInputs]; simp only [hle, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      ihave Htl' := ih hwC' hno' hsub_tl $$ Htl
      rw [childOutSlotData_cons, List.map_append, hhd_eq]
      have hlew : (ctx.edgeChildTys w C.absId).length ≤
          (remCh.take ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys w' C.absId).length ++
            ((ws.flatMap fun pid => (ctx.edgeChildTys pid C.absId).mapIdx fun idx dty =>
              (LLBCSharp.SlotKey.childOut pid C.absId idx, dty)).map
              (fun p => lookupSlotDataVal table
                (remapMergeSlotKey A.absId A₀.absId A₁.absId p.1, p.2)))).length := by
        rw [List.length_append, hdrop_len]; exact Nat.le_add_right _ _
      simp only [hlew, ↓reduceIte, List.take_left' hdrop_len, List.drop_left' hdrop_len]
      isplitl [Hhd]
      · istop; exact hrem_mono
      · iexact Htl'
    · dsimp only [absChildOutInputs]; simp only [hle, ↓reduceIte]
      exact BI.false_elim

theorem remapWaitingBacksCore_getBack_eq {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (edgeTys : AbsId → AbsId → List DataTy) :
    ∀ (absList : List RegionAbs) (ρ : SemEnv E) (id : AbsId),
      id ∉ absList.map RegionAbs.absId →
      (remapWaitingBacksCore a_new a₀ a₁ edgeTys absList ρ).getBack id = ρ.getBack id
  | [], ρ, _, _ => rfl
  | C :: rest, ρ, id, hnot => by
    have hne : id ≠ C.absId := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : id ∉ rest.map RegionAbs.absId := fun h => hnot (List.mem_cons_of_mem _ h)
    dsimp only [remapWaitingBacksCore]
    rw [remapWaitingBacksCore_getBack_eq a_new a₀ a₁ edgeTys rest _ id hnot']
    split
    · cases hgb : ρ.getBack C.absId with
      | none => rfl
      | some _ => simp [SemEnv.getBack_setBack, hne]
    · rfl

theorem remapWaitingBacksCore_getBack_mem {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (edgeTys : AbsId → AbsId → List DataTy) :
    ∀ {absList : List RegionAbs} {ρ : SemEnv E} {C : RegionAbs},
      (absList.map RegionAbs.absId).Nodup →
      C ∈ absList → C.absId ≠ a₀ → C.absId ≠ a₁ →
      (remapWaitingBacksCore a_new a₀ a₁ edgeTys absList ρ).getBack C.absId =
        if C.waitsOn.contains a₀ || C.waitsOn.contains a₁ then
          let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
            if pid == a_new then edgeTys a₀ cid ++ edgeTys a₁ cid
            else if cid == a_new then edgeTys pid a₀ ++ edgeTys pid a₁
            else edgeTys pid cid
          let C_after := (C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁
          (ρ.getBack C.absId).map (remapMergedChildOutBackCore a_new a₀ a₁
            (C.allInSlotData edgeTys) (C_after.allInSlotData edgeTys'))
        else ρ.getBack C.absId
  | B :: rest, ρ, C, hnd, hmem, h0, h1 => by
    obtain ⟨hB_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    dsimp only [remapWaitingBacksCore]
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · rw [remapWaitingBacksCore_getBack_eq a_new a₀ a₁ edgeTys rest _ C.absId hB_not]
      have hcond : (C.absId != a₀ && C.absId != a₁ && (C.waitsOn.contains a₀ || C.waitsOn.contains a₁)) =
          (C.waitsOn.contains a₀ || C.waitsOn.contains a₁) := by
        simp [bne_iff_ne, h0, h1]
      rw [hcond]
      cases hcw : (C.waitsOn.contains a₀ || C.waitsOn.contains a₁)
      · simp
      · simp only [↓reduceIte]
        cases hgb : ρ.getBack C.absId with
        | none => dsimp only; rw [hgb]; rfl
        | some backC => dsimp only; simp [SemEnv.getBack_setBack]
    · have hne : C.absId ≠ B.absId := fun h => hB_not (h ▸ List.mem_map.mpr ⟨C, hmem_rest, rfl⟩)
      rw [remapWaitingBacksCore_getBack_mem a_new a₀ a₁ edgeTys hnd_rest hmem_rest h0 h1]
      have hstep :
          (if (B.absId != a₀ && B.absId != a₁ && (B.waitsOn.contains a₀ || B.waitsOn.contains a₁)) = true then
              match ρ.getBack B.absId with
              | some backC =>
                ρ.setBack B.absId
                  (remapMergedChildOutBackCore a_new a₀ a₁ (B.allInSlotData edgeTys)
                    (((B.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData
                      (fun pid cid =>
                        if pid == a_new then edgeTys a₀ cid ++ edgeTys a₁ cid
                        else if cid == a_new then edgeTys pid a₀ ++ edgeTys pid a₁
                        else edgeTys pid cid))
                    backC)
              | none => ρ
            else ρ).getBack C.absId = ρ.getBack C.absId := by
        split
        · cases ρ.getBack B.absId with
          | none => rfl
          | some _ => simp [SemEnv.getBack_setBack, hne]
        · rfl
      rw [hstep]

private theorem inSlotData_not_childOut (A : RegionAbs) :
    ∀ {p : LLBCSharp.SlotKey × DataTy}, p ∈ A.inSlotData ++ A.pendingProjLoansData →
      ∀ pid cid idx, p.1 ≠ .childOut pid cid idx := by
  intro p hp pid cid idx
  dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.loansMutData,
    LLBCSharp.RegionAbs.projLoansData, LLBCSharp.RegionAbs.pendingProjLoansData] at hp
  simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hp
  rcases hp with (⟨⟨ℓ, τ⟩, _, rfl⟩ | ⟨q, _, hq⟩) | ⟨q, _, hq⟩
  · simp
  · cases q with
    | projLoans σ τ R => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hq; rcases hq with ⟨_, _, rfl⟩; simp
    | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hq
  · cases q with
    | pendingProjLoans ℓ τ R => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hq; rcases hq with ⟨_, _, rfl⟩; simp
    | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hq

private theorem rewriteWaitsOn_inSlot_eq (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).inSlotData ++ (A.rewriteWaitsOn a_new a_old).pendingProjLoansData =
      A.inSlotData ++ A.pendingProjLoansData := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_congr_universal {γt : LLBC.ThreadId} {M : CoPset}
    {c₀ c₁ : NestedResCtx GF} {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hres : ∀ ℓ v shr hv, c₁.resLoan ℓ v shr hv ⊢ c₀.resLoan ℓ v shr hv) :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ ps →
        lookupPendingLoanInVal c₁ t₁ ℓ τ = lookupPendingLoanInVal c₀ t₀ ℓ τ) →
      absPendingProjOutputs (GF := GF) γt M c₀ t₀ ps hvs ⊢
        absPendingProjOutputs γt M c₁ t₁ ps hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => .rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs, hlk => by
    dsimp only [absPendingProjOutputs]
    have htl : ∀ hs, absPendingProjOutputs (GF := GF) γt M c₀ t₀ ps hs ⊢
        absPendingProjOutputs γt M c₁ t₁ ps hs :=
      fun hs => absPendingProjOutputs_congr_universal hres
        (fun ℓ' τ' R' hm => hlk ℓ' τ' R' (List.mem_cons_of_mem _ hm))
    cases giveBackDataTy? R τ with
    | none =>
      dsimp only [pendingProjBorrowShrAtom]
      refine BI.sep_mono ?_ (htl hvs)
      iintro Hw %v_gb %shr_gb %hv_gb Hres
      iapply Hw
      iapply (hres ℓ v_gb shr_gb hv_gb); iexact Hres
    | some _ =>
      dsimp only [pendingProjBorrowAtom]
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        dsimp only
        rw [hlk ℓ τ R List.mem_cons_self]
        refine BI.sep_mono ?_ (htl hvs')
        iintro Hw %v_gb %shr_gb Hres
        iapply Hw
        iapply (hres ℓ v_gb shr_gb _); iexact Hres
  | .projLoans _ _ _ :: ps, hvs, hlk => by
    dsimp only [absPendingProjOutputs]
    exact absPendingProjOutputs_congr_universal hres
      (fun ℓ' τ' R' hm => hlk ℓ' τ' R' (List.mem_cons_of_mem _ hm))
  | .projBorrows _ _ _ :: ps, hvs, hlk => by
    dsimp only [absPendingProjOutputs]
    exact absPendingProjOutputs_congr_universal hres
      (fun ℓ' τ' R' hm => hlk ℓ' τ' R' (List.mem_cons_of_mem _ hm))
  | .pendingProjLoans _ _ _ :: ps, hvs, hlk => by
    dsimp only [absPendingProjOutputs]
    exact absPendingProjOutputs_congr_universal hres
      (fun ℓ' τ' R' hm => hlk ℓ' τ' R' (List.mem_cons_of_mem _ hm))

theorem pendingProjLoansData_not_inSlotData (A : RegionAbs) :
    ∀ {p : LLBCSharp.SlotKey × DataTy}, p ∈ A.pendingProjLoansData →
      p ∉ A.inSlotData := by
  intro p hp hin
  dsimp only [LLBCSharp.RegionAbs.pendingProjLoansData, LLBCSharp.RegionAbs.inSlotData,
    LLBCSharp.RegionAbs.loansMutData, LLBCSharp.RegionAbs.projLoansData] at hp hin
  simp only [List.mem_filterMap, List.mem_append, List.mem_map] at hp hin
  obtain ⟨q, _, hq⟩ := hp
  cases q with
  | pendingProjLoans ℓ τ R =>
    simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hq
    rcases hq with ⟨_, _, rfl⟩
    rcases hin with ⟨⟨_, _⟩, _, h⟩ | ⟨r, _, hr⟩
    · cases h
    · cases r with
      | projLoans σ τ' R' => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr
      | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr
  | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hq

theorem childOutSlotData_not_pre (edgeChildTys : AbsId → AbsId → List DataTy) (A : RegionAbs) :
    ∀ {p : LLBCSharp.SlotKey × DataTy}, p ∈ A.childOutSlotData edgeChildTys →
      p ∉ A.inSlotData ++ A.pendingProjLoansData := by
  intro p hp hpre
  simp only [LLBCSharp.RegionAbs.childOutSlotData, List.mem_flatMap, List.mem_mapIdx] at hp
  obtain ⟨cid, _, idx, _, rfl⟩ := hp
  exact inSlotData_not_childOut A hpre cid A.absId idx rfl

private theorem nodup_map_on {α β : Type _} {f : α → β} {xs : List α}
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨hna, hnr⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨b, hb, hba⟩ => hna (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba ▸ hb),
      ih (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hnr⟩

private theorem mapIdx_childOut_eq (prodId consId : AbsId) (ts : List DataTy) :
    ts.mapIdx (fun idx dty => (LLBCSharp.SlotKey.childOut prodId consId idx, dty)) =
      (List.finRange ts.length).map (fun i => (LLBCSharp.SlotKey.childOut prodId consId i.1, ts[i])) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp [List.getElem_mapIdx]

theorem nodup_childOutSlotData (edgeChildTys : AbsId → AbsId → List DataTy) (consId : AbsId) :
    ∀ {ws : List AbsId}, ws.Nodup →
      (ws.flatMap fun pid => (edgeChildTys pid consId).mapIdx fun idx dty =>
        (LLBCSharp.SlotKey.childOut pid consId idx, dty)).Nodup
  | [], _ => List.nodup_nil
  | w :: ws, hnd => by
    obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    rw [childOutSlotData_cons]
    refine List.nodup_append.mpr ⟨?_, nodup_childOutSlotData edgeChildTys consId hnd_tl, ?_⟩
    · rw [mapIdx_childOut_eq]
      exact nodup_map_on (fun i _ j _ h => by
          injection h with h1 _; exact Fin.ext (LLBCSharp.SlotKey.childOut.inj h1).2.2)
        (List.nodup_finRange _)
    · intro p hp1 q hq heq
      subst heq
      simp only [List.mem_mapIdx] at hp1
      simp only [List.mem_flatMap, List.mem_mapIdx] at hq
      obtain ⟨i, _, rfl⟩ := hp1
      obtain ⟨cid, hcid, j, _, h2⟩ := hq
      cases h2; exact hnot hcid

private theorem nodup_rewriteWaitsOn_merge (a_new a₀ a₁ : AbsId)
    {ws : List AbsId} (hnd : ws.Nodup) (hnoBoth : ¬ (a₀ ∈ ws ∧ a₁ ∈ ws))
    (hnotA : ∀ w ∈ ws, w ≠ a₀ → w ≠ a₁ → w ≠ a_new) :
    ((ws.map fun id => if id == a₀ then a_new else id).map
      fun id => if id == a₁ then a_new else id).Nodup := by
  let f : AbsId → AbsId := fun id =>
    if (if id == a₀ then a_new else id) == a₁ then a_new else (if id == a₀ then a_new else id)
  rw [List.map_map]
  refine nodup_map_on (f := f) ?_ hnd
  intro x hx y hy heq
  by_cases hfx : f x = a_new
  · have hx01 : x = a₀ ∨ x = a₁ := by
      dsimp only [f] at hfx
      by_cases hx0 : x = a₀
      · exact .inl hx0
      · by_cases hx1 : x = a₁
        · exact .inr hx1
        · exfalso; simp [hx0, hx1] at hfx; exact hnotA x hx hx0 hx1 hfx
    have hfy : f y = a_new := heq.symm.trans hfx
    have hy01 : y = a₀ ∨ y = a₁ := by
      dsimp only [f] at hfy
      by_cases hy0 : y = a₀
      · exact .inl hy0
      · by_cases hy1 : y = a₁
        · exact .inr hy1
        · exfalso; simp [hy0, hy1] at hfy; exact hnotA y hy hy0 hy1 hfy
    rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
    · rfl
    · exact False.elim (hnoBoth ⟨hx, hy⟩)
    · exact False.elim (hnoBoth ⟨hy, hx⟩)
    · rfl
  · have hfy : f y ≠ a_new := fun h => hfx (heq.trans h)
    have hfx_eq : f x = x := by
      dsimp only [f] at hfx ⊢
      by_cases hx0 : x = a₀
      · subst hx0; exfalso; apply hfx; simp only [beq_self_eq_true, ↓reduceIte]; split <;> rfl
      · by_cases hx1 : x = a₁
        · subst hx1; exfalso; apply hfx; simp [hx0]
        · simp [hx0, hx1]
    have hfy_eq : f y = y := by
      dsimp only [f] at hfy ⊢
      by_cases hy0 : y = a₀
      · subst hy0; exfalso; apply hfy; simp only [beq_self_eq_true, ↓reduceIte]; split <;> rfl
      · by_cases hy1 : y = a₁
        · subst hy1; exfalso; apply hfy; simp [hy0]
        · simp [hy0, hy1]
    exact hfx_eq.symm.trans (heq.trans hfy_eq)

/-- Remap `extraIn` producer IDs under `mergeAbsWaits` (per-edge payloads unchanged). -/
def remapMergeExtraIn (a_new a₀ a₁ : AbsId)
    (p : AbsId × (List DataVal → IProp GF)) : AbsId × (List DataVal → IProp GF) :=
  if p.1 == a₀ || p.1 == a₁ then (a_new, p.2) else p

/-- Remap `extraOuts` consumer IDs under `mergeAbsWaits` (per-edge payloads unchanged). -/
def remapMergeExtraOut (a_new a₀ a₁ : AbsId)
    (p : AbsId × (List DataVal → IProp GF)) : AbsId × (List DataVal → IProp GF) :=
  if p.1 == a₀ || p.1 == a₁ then (a_new, p.2) else p

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraShrEval_map_fst {xs : List (AbsId × IProp GF)} {f : AbsId → AbsId} :
    extraShrEval (GF := GF) (xs.map fun p => (f p.1, p.2)) = extraShrEval xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [List.map_cons, extraShrEval, List.foldr_cons]
    change iprop(p.2 ∗ extraShrEval (ps.map fun p => (f p.1, p.2))) = iprop(p.2 ∗ extraShrEval ps)
    rw [ih]

private theorem lookupSlotDataVal_not_childOut_mem_applied
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {rest : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {pid cid : AbsId} {i : Nat} {t : DataTy}
    (hdisj : ∀ e ∈ appliedTable, ∀ j, e.1.1 ≠ LLBCSharp.SlotKey.childOut pid cid j) :
    lookupSlotDataVal (appliedTable ++ rest) (LLBCSharp.SlotKey.childOut pid cid i, t) =
      lookupSlotDataVal rest (LLBCSharp.SlotKey.childOut pid cid i, t) :=
  lookupSlotDataVal_append_of_forall_ne appliedTable rest _ fun q hq heq => by
    have h1 := congrArg Prod.fst heq
    exact hdisj q hq i h1

private theorem lookupSlotDataVal_zip_map_early {ks : List (LLBCSharp.SlotKey × DataTy)}
    {f : (LLBCSharp.SlotKey × DataTy) → DataVal} (hnd : ks.Nodup)
    {k : LLBCSharp.SlotKey × DataTy} (hk : k ∈ ks) :
    lookupSlotDataVal (ks.zip (ks.map f)) k = f k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hmem : (ks[i], f ks[i]) ∈ ks.zip (ks.map f) := by
    have hz := List.getElem_mem (l := ks.zip (ks.map f)) (n := i) (by simp [hi])
    simpa [List.getElem_zip, List.getElem_map] using hz
  exact lookupSlotDataVal_of_mem_nodup
    (by simpa [List.map_fst_zip (Nat.le_of_eq (List.length_map _).symm)] using hnd) hmem

private theorem extraInsEval_remapMergeExtraIn
    {ctx : NestedResCtx GF} {A₀ A₁ A C : RegionAbs}
    (hne : A₀.absId ≠ A₁.absId)
    (hCA : C.absId ≠ A.absId) (hC0 : C.absId ≠ A₀.absId) (hC1 : C.absId ≠ A₁.absId)
    (hnotA : ∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId)
    (hcons0 : A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₁.absId C.absId = [])
    (hcons1 : A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₀.absId C.absId = [])
    {appliedTable remTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {origIns : List DataVal}
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hin_w : ∀ p ∈ extraIn, p.1 ∈ C.waitsOn)
    (hdisj_tbl : ∀ e ∈ appliedTable, ∀ aid ∈ C.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid C.absId i)
    (horig_eq : origIns = (C.allInSlotData ctx.edgeChildTys).map (fun (k, τ) =>
      lookupSlotDataVal remTable
        (remapMergeSlotKey A.absId A₀.absId A₁.absId k, τ)))
    (hnd_orig : (C.allInSlotData ctx.edgeChildTys).Nodup) :
    extraInsEval (GF := GF) (mergeWaitsCtx ctx A₀ A₁ A) C.absId
        (extraIn.map (remapMergeExtraIn A.absId A₀.absId A₁.absId))
        ([] ++ remTable) =
      extraInsEval ctx C.absId extraIn (appliedTable ++ (C.allInSlotData ctx.edgeChildTys).zip origIns) := by
  let ctx' := mergeWaitsCtx ctx A₀ A₁ A
  have hlk_orig : ∀ pid i t, pid ∈ C.waitsOn → (i, t) ∈ (ctx.edgeChildTys pid C.absId).mapIdx Prod.mk →
      lookupSlotDataVal (appliedTable ++ (C.allInSlotData ctx.edgeChildTys).zip origIns)
        (LLBCSharp.SlotKey.childOut pid C.absId i, t) =
      lookupSlotDataVal remTable
        (remapMergeSlotKey A.absId A₀.absId A₁.absId
          (LLBCSharp.SlotKey.childOut pid C.absId i), t) := by
    intro pid i t hpid hit
    rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj_tbl e he pid hpid j)]
    have hmem_slot : (LLBCSharp.SlotKey.childOut pid C.absId i, t) ∈ C.allInSlotData ctx.edgeChildTys := by
      simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
        List.mem_append, List.mem_flatMap, List.mem_mapIdx]
      refine .inr ⟨pid, hpid, i, ?_, ?_⟩
      · obtain ⟨k, hk, hpair⟩ := List.mem_mapIdx.mp hit; cases hpair; exact hk
      · obtain ⟨k, hk, hpair⟩ := List.mem_mapIdx.mp hit; cases hpair; rfl
    subst horig_eq
    exact lookupSlotDataVal_zip_map_early hnd_orig hmem_slot
  induction extraIn with
  | nil => rfl
  | cons p ps ih =>
    have hp_w := hin_w p List.mem_cons_self
    have ih' := ih (fun q hq => hin_w q (List.mem_cons_of_mem _ hq))
    dsimp only [List.map_cons, extraInsEval, List.foldr_cons]
    change iprop(_ ∗ extraInsEval ctx' C.absId _ _) = iprop(_ ∗ extraInsEval ctx C.absId _ _)
    rw [ih']
    congr 1
    dsimp only [remapMergeExtraIn]
    have hcf : (C.absId == A₀.absId || C.absId == A₁.absId) = Bool.false := by
      simp [beq_false_of_ne hC0, beq_false_of_ne hC1]
    by_cases hp0 : p.1 = A₀.absId
    · have hp_w0 : A₀.absId ∈ C.waitsOn := hp0 ▸ hp_w
      have ⟨_, he1⟩ := hcons0 hp_w0
      have hct : ctx'.edgeChildTys A.absId C.absId = ctx.edgeChildTys A₀.absId C.absId := by
        simp [ctx', mergeWaitsCtx, he1]
      simp only [hp0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      dsimp only [extractChildVals]
      rw [hct, List.nil_append]
      refine congrArg p.2 (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
      have hi0 : i < (ctx.edgeChildTys A₀.absId C.absId).length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_mapIdx]
      have hit : (i, (ctx.edgeChildTys A₀.absId C.absId)[i]) ∈
          (ctx.edgeChildTys A₀.absId C.absId).mapIdx Prod.mk :=
        List.mem_mapIdx.mpr ⟨i, hi0, rfl⟩
      rw [hlk_orig A₀.absId i _ hp_w0 hit]
      simp [remapMergeSlotKey, hcf]
    · by_cases hp1 : p.1 = A₁.absId
      · have hp_w1 : A₁.absId ∈ C.waitsOn := hp1 ▸ hp_w
        have ⟨_, he0⟩ := hcons1 hp_w1
        have hct : ctx'.edgeChildTys A.absId C.absId = ctx.edgeChildTys A₁.absId C.absId := by
          simp [ctx', mergeWaitsCtx, he0]
        simp only [hp1, beq_self_eq_true, Bool.or_true, ↓reduceIte]
        dsimp only [extractChildVals]
        rw [hct, List.nil_append]
        refine congrArg p.2 (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
        have hi_lt : i < (ctx.edgeChildTys A₁.absId C.absId).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_mapIdx]
        have hit : (i, (ctx.edgeChildTys A₁.absId C.absId)[i]) ∈
            (ctx.edgeChildTys A₁.absId C.absId).mapIdx Prod.mk :=
          List.mem_mapIdx.mpr ⟨i, hi_lt, rfl⟩
        rw [hlk_orig A₁.absId i _ hp_w1 hit]
        simp [remapMergeSlotKey, hcf, beq_false_of_ne hne.symm]
      · have hneA : p.1 ≠ A.absId := hnotA p.1 hp_w hp0 hp1
        have hct : ctx'.edgeChildTys p.1 C.absId = ctx.edgeChildTys p.1 C.absId := by
          simp [ctx', mergeWaitsCtx, hneA, hCA, hC0, hC1]
        simp only [beq_false_of_ne hp0, beq_false_of_ne hp1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        dsimp only [extractChildVals]
        rw [hct, List.nil_append]
        refine congrArg p.2 (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
        have hi_lt : i < (ctx.edgeChildTys p.1 C.absId).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_mapIdx]
        have hit : (i, (ctx.edgeChildTys p.1 C.absId)[i]) ∈
            (ctx.edgeChildTys p.1 C.absId).mapIdx Prod.mk :=
          List.mem_mapIdx.mpr ⟨i, hi_lt, rfl⟩
        rw [hlk_orig p.1 i _ hp_w hit]
        simp [remapMergeSlotKey, hp0, hp1, hcf]

private theorem lookupSlotDataVal_zip_eq_default_of_not_mem
    {ks : List (LLBCSharp.SlotKey × DataTy)} {vs : List DataVal} {k : LLBCSharp.SlotKey × DataTy}
    (hnotin : k ∉ ks) :
    lookupSlotDataVal (ks.zip vs) k = defaultValOfDataTy k.2 := by
  dsimp only [lookupSlotDataVal]
  have hnone : (ks.zip vs).findSome? (fun p => if p.1 = k then some p.2 else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro ⟨k', v⟩ hm
    have hk' := (List.of_mem_zip hm).1
    have hne : k' ≠ k := fun he => hnotin (he ▸ hk')
    simp [hne]
  simp [hnone]

private theorem childTys_mergeWaitsCtx_other {ctx : NestedResCtx GF} {A₀ A₁ A C : RegionAbs}
    (hne : A₀.absId ≠ A₁.absId) (hCA : C.absId ≠ A.absId)
    (hnotA_cons : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId)
    (hprod0 : A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = [])
    (hprod1 : A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = []) :
    (mergeWaitsCtx ctx A₀ A₁ A).childTys C.absId = ctx.childTys C.absId := by
  dsimp only [NestedResCtx.childTys, mergeWaitsCtx]
  rw [beq_false_of_ne hCA]
  simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_map]
  refine flatMap_congr_mem fun cid hcid => ?_
  by_cases hc0 : cid = A₀.absId
  · subst hc0
    have h1 := hprod0 hcid
    rw [rwMergeId_left]
    simp only [beq_self_eq_true, ↓reduceIte, h1, List.append_nil]
  · by_cases hc1 : cid = A₁.absId
    · subst hc1
      have h0 := hprod1 hcid
      rw [rwMergeId_right hne]
      simp only [beq_self_eq_true, ↓reduceIte, h0, List.nil_append]
    · have hcA : cid ≠ A.absId := hnotA_cons cid hcid hc0 hc1
      rw [rwMergeId_other hc0 hc1]
      simp only [beq_false_of_ne hcA, beq_false_of_ne hc0, beq_false_of_ne hc1,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_remapMerge {ctx : NestedResCtx GF}
    {A₀ A₁ A C : RegionAbs} (hne : A₀.absId ≠ A₁.absId) (hCA : C.absId ≠ A.absId)
    (hnotA_cons : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId)
    (hnoBoth_cons : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId)) :
    ∀ {cs : List AbsId},
      (∀ c ∈ cs, c ∈ ctx.consumers C.absId) →
      absChildOutShrOutputs ctx C.absId cs ⊢
        absChildOutShrOutputs (mergeWaitsCtx ctx A₀ A₁ A) C.absId
          (cs.map (rwMergeId A.absId A₀.absId A₁.absId))
  | [], _ => .rfl
  | c :: cs, hc => by
    dsimp only [List.map_cons, absChildOutShrOutputs]
    refine BI.sep_mono ?_ (absChildOutShrOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons
      (fun d hd => hc d (List.mem_cons_of_mem _ hd)))
    have hcm := hc c List.mem_cons_self
    dsimp only [mergeWaitsCtx]
    rw [beq_false_of_ne hCA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : c = A₀.absId
    · subst hc0; rw [rwMergeId_left]
      simp only [beq_self_eq_true, ↓reduceIte, hcm]; exact .rfl
    · by_cases hc1 : c = A₁.absId
      · subst hc1
        have hn0 : A₀.absId ∉ ctx.consumers C.absId := fun h => hnoBoth_cons ⟨h, hcm⟩
        rw [rwMergeId_right hne]
        simp only [beq_self_eq_true, ↓reduceIte, hn0]; exact .rfl
      · have hcA := hnotA_cons c hcm hc0 hc1
        rw [rwMergeId_other hc0 hc1]
        simp only [beq_false_of_ne hcA, Bool.false_eq_true, ↓reduceIte]; exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_remapMerge {ctx : NestedResCtx GF}
    {A₀ A₁ A C : RegionAbs} (hne : A₀.absId ≠ A₁.absId) (hCA : C.absId ≠ A.absId)
    (hnotA_cons : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId)
    (hnoBoth_cons : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId))
    (hprod0 : A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = [])
    (hprod1 : A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = []) :
    ∀ {cs : List AbsId} {cvs : List DataVal},
      (∀ c ∈ cs, c ∈ ctx.consumers C.absId) →
      absChildOutOutputs ctx C.absId cs cvs ⊢
        absChildOutOutputs (mergeWaitsCtx ctx A₀ A₁ A) C.absId
          (cs.map (rwMergeId A.absId A₀.absId A₁.absId)) cvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | c :: cs, cvs, hc => by
    have hcm := hc c List.mem_cons_self
    let rwId := rwMergeId A.absId A₀.absId A₁.absId
    have het : (mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys C.absId (rwId c) =
        ctx.edgeChildTys C.absId c := by
      dsimp only [mergeWaitsCtx, rwId]
      rw [beq_false_of_ne hCA]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc0 : c = A₀.absId
      · subst hc0; have h1 := hprod0 hcm
        rw [rwMergeId_left]; simp only [beq_self_eq_true, ↓reduceIte, h1, List.append_nil]
      · by_cases hc1 : c = A₁.absId
        · subst hc1; have h0 := hprod1 hcm
          rw [rwMergeId_right hne]; simp only [beq_self_eq_true, ↓reduceIte, h0, List.nil_append]
        · have hcA := hnotA_cons c hcm hc0 hc1
          rw [rwMergeId_other hc0 hc1]
          simp only [beq_false_of_ne hcA, beq_false_of_ne hc0, beq_false_of_ne hc1,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hrem : ∀ outs, ctx.remAbs C.absId c outs ⊢
        (mergeWaitsCtx ctx A₀ A₁ A).remAbs C.absId (rwId c) outs := fun outs => by
      dsimp only [mergeWaitsCtx, rwId]
      rw [beq_false_of_ne hCA]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc0 : c = A₀.absId
      · subst hc0; rw [rwMergeId_left]; simp only [beq_self_eq_true, ↓reduceIte, hcm]; exact .rfl
      · by_cases hc1 : c = A₁.absId
        · subst hc1
          have hn0 : A₀.absId ∉ ctx.consumers C.absId := fun h => hnoBoth_cons ⟨h, hcm⟩
          rw [rwMergeId_right hne]; simp only [beq_self_eq_true, ↓reduceIte, hn0]; exact .rfl
        · have hcA := hnotA_cons c hcm hc0 hc1
          rw [rwMergeId_other hc0 hc1]
          simp only [beq_false_of_ne hcA, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    dsimp only [List.map_cons, absChildOutOutputs]
    change (if (ctx.edgeChildTys C.absId c).length ≤ cvs.length then _ else _) ⊢
      (if ((mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys C.absId (rwId c)).length ≤ cvs.length then _ else _)
    rw [het]
    split
    · exact BI.sep_mono (hrem _) (absChildOutOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons
        hprod0 hprod1 (fun d hd => hc d (List.mem_cons_of_mem _ hd)))
    · exact .rfl

private theorem edgeSliceAux_map_rw {et₀ et₁ : AbsId → AbsId → List DataTy}
    {prodId : AbsId} {rwId : AbsId → AbsId} {tgt : AbsId} :
    ∀ {cs : List AbsId} {vs : List DataVal},
      (∀ c ∈ cs, et₁ prodId (rwId c) = et₀ prodId c) →
      (∀ c ∈ cs, rwId c = rwId tgt ↔ c = tgt) →
      edgeSliceAux et₁ prodId (rwId tgt) (cs.map rwId) vs =
        edgeSliceAux et₀ prodId tgt cs vs
  | [], _, _, _ => rfl
  | c :: cs, vs, het, hinj => by
    dsimp only [List.map_cons, edgeSliceAux]
    have het0 := het c List.mem_cons_self
    have hbeq : (rwId c == rwId tgt) = (c == tgt) :=
      Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hinj c List.mem_cons_self)
    change (if (rwId c == rwId tgt) = true then vs.take (et₁ prodId (rwId c)).length
        else edgeSliceAux et₁ prodId (rwId tgt) (cs.map rwId) (vs.drop (et₁ prodId (rwId c)).length)) =
      (if (c == tgt) = true then vs.take (et₀ prodId c).length
        else edgeSliceAux et₀ prodId tgt cs (vs.drop (et₀ prodId c).length))
    rw [het0, hbeq]
    split
    · rfl
    · exact edgeSliceAux_map_rw (fun d hd => het d (List.mem_cons_of_mem _ hd))
        (fun d hd => hinj d (List.mem_cons_of_mem _ hd))

private theorem extraOutsEval_remapMergeExtraOut {ctx : NestedResCtx GF}
    {A₀ A₁ A C : RegionAbs} (hne : A₀.absId ≠ A₁.absId) (hCA : C.absId ≠ A.absId)
    (hnotA_cons : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId)
    (hnoBoth_cons : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId))
    (hprod0 : A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = [])
    (hprod1 : A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = []) :
    ∀ {extraOuts : List (AbsId × (List DataVal → IProp GF))} {childVals : List DataVal},
      (∀ p ∈ extraOuts, p.1 ∈ ctx.consumers C.absId) →
      extraOutsEval (GF := GF) (mergeWaitsCtx ctx A₀ A₁ A) C.absId
        (extraOuts.map (remapMergeExtraOut A.absId A₀.absId A₁.absId)) childVals =
      extraOutsEval ctx C.absId extraOuts childVals
  | [], _, _ => rfl
  | p :: ps, childVals, hp => by
    let rwId := rwMergeId A.absId A₀.absId A₁.absId
    have hp_mem := hp p List.mem_cons_self
    have ih := extraOutsEval_remapMergeExtraOut (extraOuts := ps) (childVals := childVals)
      hne hCA hnotA_cons hnoBoth_cons hprod0 hprod1 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hslice : edgeSliceOf (mergeWaitsCtx ctx A₀ A₁ A) C.absId
        (remapMergeExtraOut A.absId A₀.absId A₁.absId p).1 childVals =
        edgeSliceOf ctx C.absId p.1 childVals := by
      have hrw_fst : (remapMergeExtraOut A.absId A₀.absId A₁.absId p).1 = rwId p.1 := by
        dsimp only [remapMergeExtraOut, rwId]
        by_cases h0 : p.1 = A₀.absId
        · rw [h0, rwMergeId_left]; simp
        · by_cases h1 : p.1 = A₁.absId
          · rw [h1, rwMergeId_right hne]; simp [beq_false_of_ne hne.symm]
          · rw [rwMergeId_other h0 h1]; simp [beq_false_of_ne h0, beq_false_of_ne h1]
      have hcons_eq : (mergeWaitsCtx ctx A₀ A₁ A).consumers C.absId = (ctx.consumers C.absId).map rwId := by
        dsimp only [mergeWaitsCtx]; rw [beq_false_of_ne hCA]; rfl
      dsimp only [edgeSliceOf]
      rw [hrw_fst, hcons_eq]
      refine edgeSliceAux_map_rw (fun c hc => ?_) (fun c hc => ?_)
      · dsimp only [mergeWaitsCtx, rwId]
        rw [beq_false_of_ne hCA]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc0 : c = A₀.absId
        · subst hc0; have h1 := hprod0 hc
          rw [rwMergeId_left]; simp only [beq_self_eq_true, ↓reduceIte, h1, List.append_nil]
        · by_cases hc1 : c = A₁.absId
          · subst hc1; have h0 := hprod1 hc
            rw [rwMergeId_right hne]; simp only [beq_self_eq_true, ↓reduceIte, h0, List.nil_append]
          · have hcA := hnotA_cons c hc hc0 hc1
            rw [rwMergeId_other hc0 hc1]
            simp only [beq_false_of_ne hcA, beq_false_of_ne hc0, beq_false_of_ne hc1,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [rwId]
        constructor
        · intro heq
          by_cases hc0 : c = A₀.absId
          · subst hc0; rw [rwMergeId_left] at heq
            by_cases hp0 : p.1 = A₀.absId
            · exact hp0.symm
            · by_cases hp1 : p.1 = A₁.absId
              · exact False.elim (hnoBoth_cons ⟨hc, hp1 ▸ hp_mem⟩)
              · rw [rwMergeId_other hp0 hp1] at heq
                exact False.elim (hnotA_cons p.1 hp_mem hp0 hp1 heq.symm)
          · by_cases hc1 : c = A₁.absId
            · subst hc1; rw [rwMergeId_right hne] at heq
              by_cases hp0 : p.1 = A₀.absId
              · exact False.elim (hnoBoth_cons ⟨hp0 ▸ hp_mem, hc⟩)
              · by_cases hp1 : p.1 = A₁.absId
                · exact hp1.symm
                · rw [rwMergeId_other hp0 hp1] at heq
                  exact False.elim (hnotA_cons p.1 hp_mem hp0 hp1 heq.symm)
            · rw [rwMergeId_other hc0 hc1] at heq
              by_cases hp0 : p.1 = A₀.absId
              · rw [hp0, rwMergeId_left] at heq
                exact False.elim (hnotA_cons c hc hc0 hc1 heq)
              · by_cases hp1 : p.1 = A₁.absId
                · rw [hp1, rwMergeId_right hne] at heq
                  exact False.elim (hnotA_cons c hc hc0 hc1 heq)
                · rw [rwMergeId_other hp0 hp1] at heq; exact heq
        · rintro rfl; rfl
    have hp_snd : (remapMergeExtraOut A.absId A₀.absId A₁.absId p).2 = p.2 := by
      dsimp only [remapMergeExtraOut]; split <;> rfl
    dsimp only [List.map_cons, extraOutsEval, List.foldr_cons]
    change iprop((remapMergeExtraOut A.absId A₀.absId A₁.absId p).2
        (edgeSliceOf (mergeWaitsCtx ctx A₀ A₁ A) C.absId
          (remapMergeExtraOut A.absId A₀.absId A₁.absId p).1 childVals) ∗
        extraOutsEval (mergeWaitsCtx ctx A₀ A₁ A) C.absId
          (ps.map (remapMergeExtraOut A.absId A₀.absId A₁.absId)) childVals) =
      iprop(p.2 (edgeSliceOf ctx C.absId p.1 childVals) ∗ extraOutsEval ctx C.absId ps childVals)
    rw [hslice, hp_snd, ih]

theorem OwnAbsEntryNested.remapMergedChildOut {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A₀ A₁ A C : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hne : A₀.absId ≠ A₁.absId)
    (hCA : C.absId ≠ A.absId) (hC0 : C.absId ≠ A₀.absId) (hC1 : C.absId ≠ A₁.absId)
    (hnotA : ∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId)
    (hnotA_cons : ∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId)
    (hnd_in : C.inSlotData.Nodup) (hnd_ppl : C.pendingProjLoansData.Nodup)
    (hnd_w : C.waitsOn.Nodup) (hnoBoth : ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hnoBoth_cons : ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId))
    (hcons0 : A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₁.absId C.absId = [])
    (hcons1 : A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₀.absId C.absId = [])
    (hprod0 : A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = [])
    (hprod1 : A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = [])
    (hout_cons : ∀ p ∈ extraOuts, p.1 ∈ ctx.consumers C.absId)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    (hback_rel : ∀ v_back, ρ.getBack C.absId = some v_back →
      if C.waitsOn.contains A₀.absId || C.waitsOn.contains A₁.absId then
        let C_after := (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId
        ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₁.absId
          (C.allInSlotData ctx.edgeChildTys)
          (C_after.allInSlotData (mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys) v_back)
      else ρ'.getBack C.absId = some v_back) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out C
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' (mergeWaitsCtx ctx A₀ A₁ A) q_req f_out
        ((C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId)
        (extraOuts.map (remapMergeExtraOut A.absId A₀.absId A₁.absId))
        (extraIn.map (remapMergeExtraIn A.absId A₀.absId A₁.absId))
        extraShrOuts extraShrIn := by
  let ctx' := mergeWaitsCtx ctx A₀ A₁ A
  obtain ⟨C_after, hC_eq⟩ :
      ∃ C_after, C_after = (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId := ⟨_, rfl⟩
  rw [← hC_eq]
  have hC_numIn : C_after.numInSlots = C.numInSlots := by rw [hC_eq]; rfl
  have hC_ppl : C_after.pendingProjLoansData = C.pendingProjLoansData := by rw [hC_eq]; rfl
  have hC_lm : C_after.numLoansMut = C.numLoansMut := by rw [hC_eq]; rfl
  have hC_pl : C_after.projLoansData = C.projLoansData := by rw [hC_eq]; rfl
  have hC_vals : C_after.vals = C.vals := by rw [hC_eq]; rfl
  have hC_projs : C_after.projs = C.projs := by rw [hC_eq]; rfl
  have hC_id : C_after.absId = C.absId := by rw [hC_eq]; rfl
  have hC_aos : C_after.allOutSlotData = C.allOutSlotData := by rw [hC_eq]; rfl
  have hC_nos : C_after.numOutSlots = C.numOutSlots := by rw [hC_eq]; rfl
  have hC_nbm : C_after.numBorrowsMut = C.numBorrowsMut := by rw [hC_eq]; rfl
  have hC_nps : C_after.noPureShr = C.noPureShr := by rw [hC_eq]; rfl
  have hC_ctbr : ∀ ℓ, C_after.containsTopBorrowShrRes ℓ = C.containsTopBorrowShrRes ℓ := fun _ => by rw [hC_eq]; rfl
  have hC_lshr : ∀ ℓ, C_after.containsLoanShr ℓ = C.containsLoanShr ℓ := fun _ => by rw [hC_eq]; rfl
  have hC_in : C_after.inSlotData = C.inSlotData := by rw [hC_eq]; rfl
  have hC_rlm : regionAbsLoanMutTys C_after = regionAbsLoanMutTys C := by simp [regionAbsLoanMutTys, hC_vals]
  have hC_rbm : regionAbsBorrowMutTys C_after = regionAbsBorrowMutTys C := by simp [regionAbsBorrowMutTys, hC_vals]
  have hcons_C : ctx'.consumers C.absId =
      (ctx.consumers C.absId).map (rwMergeId A.absId A₀.absId A₁.absId) := by
    dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hCA]; rfl
  have hct_C : ctx'.childTys C.absId = ctx.childTys C.absId :=
    childTys_mergeWaitsCtx_other hne hCA hnotA_cons hprod0 hprod1
  have hmem_waits_after : ∀ {w : AbsId}, w ∈ C.waitsOn →
      (if (if w == A₀.absId then A.absId else w) == A₁.absId then A.absId
        else if w == A₀.absId then A.absId else w) ∈ C_after.waitsOn := fun {w} hw => by
    simp only [hC_eq, LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
    exact ⟨if w == A₀.absId then A.absId else w, ⟨w, hw, rfl⟩, rfl⟩
  have hC_isStatic : C_after.isStatic = C.isStatic := by rw [hC_eq]; rfl
  cases hsC : C.isStatic
  rotate_left
  · dsimp only [OwnAbsEntryNested]
    rw [hC_isStatic, hsC]
    simp only [↓reduceIte]
    iintro ⟨#Hag, %v_back, %hback, %hq, %hf, %hwfC, %heo, %hei, %heso, %hesi⟩
    obtain ⟨_, hCw, hCe, _, _⟩ := (LLBCSharp.RegionAbs.staticWF_iff C).mp hwfC
    have hC_self : C_after = C := by
      rw [hC_eq]; cases C; dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn] at hCw hCe ⊢
      subst hCw hCe; rfl
    have hback' := hback_rel v_back hback
    simp only [hCw, List.contains_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hback'
    rw [hC_self, heo, hei]
    isplitl []; · iexact Hag
    iexists v_back; ipureintro; exact ⟨hback', hq, hf, hwfC, rfl, rfl, heso, hesi⟩
  by_cases hwait : (C.waitsOn.contains A₀.absId || C.waitsOn.contains A₁.absId) = true
  · dsimp only [OwnAbsEntryNested]
    rw [hC_isStatic, hsC]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hqreq, %hdisj_tbl, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    have hback' := hback_rel v_back hback
    simp only [hwait, ↓reduceIte] at hback'
    rw [← hC_eq] at hback'
    isplitl []; · rw [hC_vals]; iexact Hag
    iexists (remapMergedChildOutBackCore A.absId A₀.absId A₁.absId
      (C.allInSlotData ctx.edgeChildTys) (C_after.allInSlotData ctx'.edgeChildTys) v_back),
      rawHeld, [], projShrHeld, projMutHeld, resHeld
    isplitl []
    · ipureintro
      rw [hC_id]
      refine ⟨hback', fun ℓ h => hC_lshr ℓ ▸ hqreq ℓ h,
        fun _ h => False.elim (List.not_mem_nil h), fun p' hp' => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      have hpw := hin_w p hp
      dsimp only [remapMergeExtraIn]
      by_cases h0 : p.1 = A₀.absId
      · simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
        have hm := hmem_waits_after hpw
        simp only [h0, beq_self_eq_true, ↓reduceIte] at hm
        by_cases ha1 : (A.absId == A₁.absId) = true <;> simp only [ha1, ↓reduceIte, Bool.false_eq_true] at hm <;> exact hm
      · by_cases h1 : p.1 = A₁.absId
        · simp only [h1, beq_false_of_ne hne.symm, beq_self_eq_true, Bool.false_or, ↓reduceIte]
          have hm := hmem_waits_after hpw
          simp only [h1, beq_false_of_ne hne.symm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hm
          exact hm
        · simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          have hm := hmem_waits_after hpw
          simpa [h0, h1] using hm
    iframe Hraw Hpsh Hpmut Hres
    irevert Hinter
    dsimp only [InterpAbsNested]
    iintro ⟨%hfout, Hboth⟩
    isplitl []; · ipureintro; intro ℓ; rw [hC_ctbr]; exact hfout ℓ
    isplit
    · icases BI.and_elim_l $$ Hboth with Hrel
      iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
      rw [hC_nps] at hp
      ihave Hpsi0 : absProjShrInputs γt S_sym C.projs $$ [Hpsi]
      · rw [hC_projs]; iexact Hpsi
      ihave Hpend0 : absPendingProjShrInputs γt ctx C.projs $$ [Hpend_s]
      · rw [hC_projs]
        iapply (absPendingProjShrInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ Hpend_s
      ihave Hch0 : absChildOutShrInputs ctx C.absId C.waitsOn $$ [Hch_s]
      · have hch_eq : C_after.waitsOn =
            ((C.waitsOn.map fun id => if id == A₀.absId then A.absId else id).map
              fun id => if id == A₁.absId then A.absId else id) := by
          rw [hC_eq]; rfl
        irevert Hch_s; rw [hC_id, hch_eq]; iintro Hch_s
        iapply (absChildOutShrInputs_rewriteWaits hne hCA
          (fun h => (hcons0 h).1) (fun h => (hcons1 h).1)
          (fun w hw => hw) hnotA)
        iexact Hch_s
      imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 Hpend0 Hch0 HexShrIn with
        ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
      imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
      rw [hC_projs, hC_id]
      iframe Hshr_out Hpso HexShrOut
      isplitl [Hpend_so]
      · iapply (absPendingProjShrOutputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ _ => .rfl) $$ Hpend_so
      · rw [hcons_C]
        iapply (absChildOutShrOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons fun _ h => h) $$ Hch_so
    · icases BI.and_elim_r $$ Hboth with Hfun
      iintro %remIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd, %hcov⟩
        Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
      let newSlots := C_after.allInSlotData ctx'.edgeChildTys
      let origSlots := C.allInSlotData ctx.edgeChildTys
      let newTable := newSlots.zip remIns
      let origIns := origSlots.map (fun (k, τ) =>
        lookupSlotDataVal newTable (remapMergeSlotKey A.absId A₀.absId A₁.absId k, τ))
      have hlen_new : remIns.length = newSlots.length := hlen_rem
      have hlen_orig : origIns.length = origSlots.length := List.length_map _
      have hnew_split : newSlots = (C.inSlotData ++ C.pendingProjLoansData) ++ C_after.childOutSlotData ctx'.edgeChildTys := by
        dsimp only [newSlots]; rw [allInSlotData_split, hC_in, hC_ppl]
      have horig_split : origSlots = (C.inSlotData ++ C.pendingProjLoansData) ++ C.childOutSlotData ctx.edgeChildTys :=
        allInSlotData_split ctx.edgeChildTys C
      have hnd_orig : origSlots.Nodup := by
        rw [horig_split]
        exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_in, hnd_ppl, fun p hp1 q hp2 heq =>
            pendingProjLoansData_not_inSlotData C (heq ▸ hp2) hp1⟩,
          nodup_childOutSlotData ctx.edgeChildTys C.absId hnd_w,
          fun p hp1 q hp2 heq => childOutSlotData_not_pre ctx.edgeChildTys C (heq ▸ hp2) hp1⟩
      have hnd_new : (newTable.map Prod.fst).Nodup := by
        rw [List.map_fst_zip (Nat.le_of_eq hlen_new.symm), hnew_split]
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_in, hnd_ppl, fun p hp1 q hp2 heq =>
            pendingProjLoansData_not_inSlotData C (heq ▸ hp2) hp1⟩,
          nodup_childOutSlotData ctx'.edgeChildTys C_after.absId (by
            rw [hC_eq]; exact nodup_rewriteWaitsOn_merge A.absId A₀.absId A₁.absId hnd_w hnoBoth hnotA),
          fun p hp1 q hp2 heq => childOutSlotData_not_pre ctx'.edgeChildTys C_after (heq ▸ hp2) (by
            rw [hC_in, hC_ppl]; exact hp1)⟩
      have hpre_len : (C.inSlotData ++ C.pendingProjLoansData).length = C.numInSlots + C.pendingProjLoansData.length := by
        dsimp only [LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.numLoansMut]
        rw [List.length_append, LLBCSharp.RegionAbs.inSlotData_length]
      have htake_pre : origIns.take (C.numInSlots + C.pendingProjLoansData.length) =
          remIns.take (C.numInSlots + C.pendingProjLoansData.length) := by
        have hp_le : (C.inSlotData ++ C.pendingProjLoansData).length ≤ newSlots.length := by
          rw [hnew_split]; conv => rhs; rw [List.length_append]
          exact Nat.le_add_right _ _
        have hlen_tk : (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length).length =
            (C.inSlotData ++ C.pendingProjLoansData).length := List.length_take_of_le (hlen_new.symm ▸ hp_le)
        dsimp only [origIns]; rw [horig_split, List.map_append, ← hpre_len,
          List.take_left' (by rw [List.length_map])]
        have hsub_pre : newTable = (C.inSlotData ++ C.pendingProjLoansData).zip
              (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length) ++
            (C_after.childOutSlotData ctx'.edgeChildTys).zip
              (remIns.drop (C.inSlotData ++ C.pendingProjLoansData).length) := by
          dsimp only [newTable]; rw [hnew_split]
          conv => lhs; rhs; rw [← List.take_append_drop (C.inSlotData ++ C.pendingProjLoansData).length remIns]
          exact List.zip_append hlen_tk.symm
        apply List.ext_getElem
        · rw [List.length_map, List.length_take_of_le (hlen_new.symm ▸ hp_le)]
        · intro idx hi₁ hi₂
          simp only [List.getElem_map]
          have hni : idx < (C.inSlotData ++ C.pendingProjLoansData).length := by simpa using hi₁
          have hmem_p := List.getElem_mem hni
          rw [remapMergeSlotKey_not_childOut _ _ _ (inSlotData_not_childOut C hmem_p)]
          have hmem_z := List.getElem_mem (l := (C.inSlotData ++ C.pendingProjLoansData).zip
            (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length)) (n := idx)
            (by rw [List.length_zip, hlen_tk, Nat.min_self]; exact hni)
          rw [List.getElem_zip] at hmem_z
          exact (lookupSlotDataVal_of_mem_nodup hnd_new (hsub_pre ▸ List.mem_append_left _ hmem_z)).trans (by simp)
      have hnin_eq : C.numInSlots = C.numLoansMut + C.projLoansData.length := by
        dsimp only [LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.numLoansMut]
        rw [LLBCSharp.RegionAbs.inSlotData_length]
      have htk_lm : origIns.take C.numLoansMut = remIns.take C.numLoansMut := by
        have hle : C.numLoansMut ≤ C.numInSlots + C.pendingProjLoansData.length := by omega
        rw [← Nat.min_eq_left hle, ← List.take_take, htake_pre, List.take_take, Nat.min_eq_left hle]
      have htk_pl : (origIns.drop C.numLoansMut).take C.projLoansData.length =
          (remIns.drop C.numLoansMut).take C.projLoansData.length := by
        have hle : C.numLoansMut + C.projLoansData.length ≤ C.numInSlots + C.pendingProjLoansData.length := by omega
        rw [List.take_drop, ← Nat.min_eq_left hle, ← List.take_take, htake_pre, List.take_take,
          Nat.min_eq_left hle, ← List.take_drop]
      have htk_ppl : (origIns.drop C.numInSlots).take C.pendingProjLoansData.length =
          (remIns.drop C.numInSlots).take C.pendingProjLoansData.length := by
        rw [List.take_drop, htake_pre, ← List.take_drop]
      have hdrop_ch : origIns.drop (C.numInSlots + C.pendingProjLoansData.length) =
          (C.childOutSlotData ctx.edgeChildTys).map (fun p =>
            lookupSlotDataVal newTable (remapMergeSlotKey A.absId A₀.absId A₁.absId p.1, p.2)) := by
        dsimp only [origIns]; rw [horig_split, List.map_append, List.drop_left' (by rw [List.length_map, hpre_len])]
      have hsub_ch : ∀ pid dty idx dv,
          ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈
            (C_after.childOutSlotData ctx'.edgeChildTys).zip (remIns.drop (C.numInSlots + C.pendingProjLoansData.length)) →
          ((LLBCSharp.SlotKey.childOut pid C.absId idx, dty), dv) ∈ newTable := fun pid dty idx dv hm => by
        have hp_le : (C.inSlotData ++ C.pendingProjLoansData).length ≤ remIns.length :=
          hlen_new.symm ▸ (by
            rw [hnew_split]
            conv => rhs; rw [List.length_append]
            exact Nat.le_add_right _ _)
        have hlen_tk : (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length).length =
            (C.inSlotData ++ C.pendingProjLoansData).length := List.length_take_of_le hp_le
        have hsub_pre : newTable = (C.inSlotData ++ C.pendingProjLoansData).zip
              (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length) ++
            (C_after.childOutSlotData ctx'.edgeChildTys).zip
              (remIns.drop (C.inSlotData ++ C.pendingProjLoansData).length) := by
          dsimp only [newTable]; rw [hnew_split]
          conv => lhs; rhs; rw [← List.take_append_drop (C.inSlotData ++ C.pendingProjLoansData).length remIns]
          exact List.zip_append hlen_tk.symm
        rw [hsub_pre]; apply List.mem_append_right; rw [hpre_len]; exact hm
      ihave Hch_orig : absChildOutInputs ctx C.absId C.waitsOn
          (origIns.drop (C.numInSlots + C.pendingProjLoansData.length)) $$ [Hch]
      · rw [hdrop_ch]; dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
        have hch_eq : C_after.waitsOn =
            ((C.waitsOn.map fun id => if id == A₀.absId then A.absId else id).map
              fun id => if id == A₁.absId then A.absId else id) := by
          rw [hC_eq]; rfl
        irevert Hch
        rw [hC_numIn, hC_ppl, hC_id, hch_eq]
        iintro Hch
        iapply (absChildOutInputs_rewriteWaits hne hCA hC0 hC1 hnd_new hcons0 hcons1 (fun w hw => hw) hnotA)
        · intro pid dty idx dv hm
          apply hsub_ch pid dty idx dv
          dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
          rw [hC_id, hch_eq]
          exact hm
        · iexact Hch
      ihave Hch_s_orig : absChildOutShrInputs ctx C.absId C.waitsOn $$ [Hch_s]
      · have hch_eq : C_after.waitsOn =
            ((C.waitsOn.map fun id => if id == A₀.absId then A.absId else id).map
              fun id => if id == A₁.absId then A.absId else id) := by
          rw [hC_eq]; rfl
        irevert Hch_s; rw [hC_id, hch_eq]; iintro Hch_s
        iapply (absChildOutShrInputs_rewriteWaits hne hCA
          (fun h => (hcons0 h).1) (fun h => (hcons1 h).1)
          (fun w hw => hw) hnotA)
        iexact Hch_s
      have hexIn_eq : extraInsEval (GF := GF) ctx' C.absId
          (extraIn.map (remapMergeExtraIn A.absId A₀.absId A₁.absId))
          ([] ++ newTable) =
          extraInsEval ctx C.absId extraIn (appliedTable ++ (C.allInSlotData ctx.edgeChildTys).zip origIns) :=
        extraInsEval_remapMergeExtraIn hne hCA hC0 hC1 hnotA hcons0 hcons1 hin_w hdisj_tbl rfl hnd_orig
      irevert Hwp Hmut Hpmut Hpend HexIn Hpsi
      rw [hC_lm, hC_pl, hC_numIn, hC_ppl, hC_rlm, hC_projs, hC_id,
        ← htk_lm, ← htk_pl, ← htk_ppl, hexIn_eq]
      iintro Hwp Hmut Hpmut Hpend HexIn Hpsi
      ihave Hpend0 := (absPendingProjInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ Hpend
      have hwp_eq : (remapMergedChildOutBackCore A.absId A₀.absId A₁.absId
          origSlots newSlots v_back remIns) = v_back origIns := by
        dsimp only [remapMergedChildOutBackCore, origSlots, newSlots, newTable, origIns]
        refine congrArg v_back (List.map_congr_left fun ⟨k, τ⟩ hk => ?_)
        congr 1; congr 1
        cases k with
        | loan _ | symProj _ _ | pending _ _ => rfl
        | childOut pid cid idx =>
          have hcid : cid = C.absId := by
            rw [allInSlotData_split, List.mem_append] at hk
            rcases hk with hpre | hch
            · exact absurd rfl (inSlotData_not_childOut C hpre pid cid idx)
            · simp only [LLBCSharp.RegionAbs.childOutSlotData, List.mem_flatMap, List.mem_mapIdx] at hch
              obtain ⟨_, _, _, _, hpair⟩ := hch; cases hpair; rfl
          subst hcid
          dsimp only [remapMergeSlotKey]
          have hf : (C.absId == A₀.absId || C.absId == A₁.absId) = false := by
            simp [beq_false_of_ne hC0, beq_false_of_ne hC1]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          by_cases h0 : pid = A₀.absId <;> by_cases h1 : pid = A₁.absId <;>
            simp [h0, h1, beq_false_of_ne hne.symm]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imod Hfun $$ %origIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_orig, hnd, hcov⟩
        Hwp Hmut Hpmut Hpend0 Hch_orig Hch_s_orig Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
        ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr,
          Hshr_out, Hpso, Hextra, HexShrOut⟩
      imodintro
      iexists allOuts, ls_out
      isplitl []
      · ipureintro; rw [hC_aos, hct_C]; exact hout
      rw [hC_aos, hC_nbm, hC_rbm, hC_nos]
      iframe HΨ Hpout Hshr_out Hpso HexShrOut
      isplitl [Hbm]; · iapply (absMutBorrowOutputsNested_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ => .rfl) $$ Hbm
      isplitl [Hpend_out]
      · iapply (absPendingProjOutputs_congr_ctx_of_indep (ctx₀ := ctx) (ctx₁ := mergeWaitsCtx ctx A₀ A₁ A)
          fun ℓ v shr hv₁ hv₂ => by
            dsimp only [mergeWaitsCtx]; exact hresLoan_indep ℓ v shr hv₁ hv₂)
        iexact Hpend_out
      isplitl [HresLoan]; · iapply (absNestedLoanResiduals_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ HresLoan
      isplitl [Hrem]
      · rw [hcons_C]
        iapply (absChildOutOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons hprod0 hprod1 fun _ h => h) $$ Hrem
      isplitl [HremShr]
      · rw [hcons_C]
        iapply (absChildOutShrOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons fun _ h => h) $$ HremShr
      · rw [extraOutsEval_remapMergeExtraOut hne hCA hnotA_cons hnoBoth_cons hprod0 hprod1 hout_cons]
        iexact Hextra
  · have hno₀ : A₀.absId ∉ C.waitsOn := fun h => hwait (Bool.or_eq_true _ _ |>.mpr (.inl (List.contains_iff_mem.mpr h)))
    have hno₁ : A₁.absId ∉ C.waitsOn := fun h => hwait (Bool.or_eq_true _ _ |>.mpr (.inr (List.contains_iff_mem.mpr h)))
    have hC_waits : C_after.waitsOn = C.waitsOn := by
      dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn] at hC_eq
      rw [hC_eq]
      have hw0 : (C.waitsOn.map fun id => if id == A₀.absId then A.absId else id) = C.waitsOn :=
        (List.map_congr_left fun w hw => by
          have hne0 : w ≠ A₀.absId := fun he => hno₀ (he ▸ hw)
          simp [beq_false_of_ne hne0]).trans (List.map_id _)
      rw [hw0]
      exact (List.map_congr_left fun w hw => by
        have hne1 : w ≠ A₁.absId := fun he => hno₁ (he ▸ hw)
        simp [beq_false_of_ne hne1]).trans (List.map_id _)
    dsimp only [OwnAbsEntryNested]
    rw [hC_isStatic, hsC]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hqreq, %hdisj_tbl, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    have hexIn_id : extraIn.map (remapMergeExtraIn A.absId A₀.absId A₁.absId) = extraIn :=
      (List.map_congr_left fun p hp => by
        have hpw := hin_w p hp
        have hp0 : p.1 ≠ A₀.absId := fun h => hno₀ (h ▸ hpw)
        have hp1 : p.1 ≠ A₁.absId := fun h => hno₁ (h ▸ hpw)
        simp [remapMergeExtraIn, hp0, hp1]).trans (List.map_id _)
    rw [hexIn_id]
    have hback' := hback_rel v_back hback
    simp only [hwait, Bool.false_eq_true, ↓reduceIte] at hback'
    isplitl []; · rw [hC_vals]; iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []
    · ipureintro; rw [hC_id, hC_waits]; exact ⟨hback', fun ℓ h => hC_lshr ℓ ▸ hqreq ℓ h, hdisj_tbl, hin_w⟩
    iframe Hraw Hpsh Hpmut Hres
    have hall_in_C : C_after.allInSlotData ctx'.edgeChildTys = C.allInSlotData ctx.edgeChildTys := by
      rw [allInSlotData_split, allInSlotData_split, hC_in, hC_ppl]
      congr 1
      dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
      rw [hC_waits, hC_id]
      refine flatMap_congr_mem fun pid hpid => ?_
      have hp0 : pid ≠ A₀.absId := fun h => hno₀ (h ▸ hpid)
      have hp1 : pid ≠ A₁.absId := fun h => hno₁ (h ▸ hpid)
      have hpA : pid ≠ A.absId := hnotA pid hpid hp0 hp1
      dsimp only [ctx', mergeWaitsCtx]
      rw [beq_false_of_ne hpA, beq_false_of_ne hCA, beq_false_of_ne hC0, beq_false_of_ne hC1]
      rfl
    have hct_w : ∀ pid ∈ C.waitsOn, ctx'.edgeChildTys pid C.absId = ctx.edgeChildTys pid C.absId ∧
        (∀ outs, ctx'.remAbs pid C.absId outs ⊢ ctx.remAbs pid C.absId outs) ∧
        (ctx'.remAbsShr pid C.absId ⊢ ctx.remAbsShr pid C.absId) := fun pid hpid => by
      have hp0 : pid ≠ A₀.absId := fun h => hno₀ (h ▸ hpid)
      have hp1 : pid ≠ A₁.absId := fun h => hno₁ (h ▸ hpid)
      have hpA : pid ≠ A.absId := hnotA pid hpid hp0 hp1
      exact ⟨by
        dsimp only [ctx', mergeWaitsCtx]
        rw [beq_false_of_ne hpA, beq_false_of_ne hCA, beq_false_of_ne hC0, beq_false_of_ne hC1]; rfl,
        fun _ => by dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hpA, beq_false_of_ne hCA]; exact .rfl,
        by dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hpA, beq_false_of_ne hCA]; exact .rfl⟩
    irevert Hinter
    dsimp only [InterpAbsNested]
    iintro ⟨%hfout, Hboth⟩
    isplitl []; · ipureintro; intro ℓ; rw [hC_ctbr]; exact hfout ℓ
    isplit
    · icases BI.and_elim_l $$ Hboth with Hrel
      iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
      rw [hC_nps] at hp
      ihave Hpsi0 : absProjShrInputs γt S_sym C.projs $$ [Hpsi]
      · rw [hC_projs]; iexact Hpsi
      ihave Hpend0 : absPendingProjShrInputs γt ctx C.projs $$ [Hpend_s]
      · rw [hC_projs]
        iapply (absPendingProjShrInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ Hpend_s
      ihave Hch0 : absChildOutShrInputs ctx C.absId C.waitsOn $$ [Hch_s]
      · rw [hC_id, hC_waits]
        iapply (absChildOutShrInputs_congr_ctx fun pid hpid => (hct_w pid hpid).2.2) $$ Hch_s
      imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 Hpend0 Hch0 HexShrIn with
        ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
      imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
      rw [hC_projs, hC_id]
      iframe Hshr_out Hpso HexShrOut
      isplitl [Hpend_so]
      · iapply (absPendingProjShrOutputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ _ => .rfl) $$ Hpend_so
      · rw [hcons_C]
        iapply (absChildOutShrOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons fun _ h => h) $$ Hch_so
    · icases BI.and_elim_r $$ Hboth with Hfun
      iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩
        Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
      rw [hall_in_C] at hlen
      irevert Hmut Hpmut Hpend Hch Hch_s HexIn Hpsi
      rw [hC_id, hC_lm, hC_pl, hC_numIn, hC_ppl, hC_rlm, hC_projs, hC_waits, hall_in_C]
      iintro Hmut Hpmut Hpend Hch Hch_s HexIn Hpsi
      ihave Hpend0 := (absPendingProjInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ Hpend
      ihave Hch0 := (absChildOutInputs_congr_ctx fun pid hpid =>
        ⟨(hct_w pid hpid).1, (hct_w pid hpid).2.1⟩) $$ Hch
      ihave Hch_s0 := (absChildOutShrInputs_congr_ctx fun pid hpid => (hct_w pid hpid).2.2) $$ Hch_s
      irevert HexIn
      rw [extraInsEval_congr_ctx C.absId (c₀ := ctx') (c₁ := ctx) (fun p hp => (hct_w p.1 (hin_w p hp)).1.symm)]
      iintro HexIn
      imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnd, hcov⟩
        Hwp Hmut Hpmut Hpend0 Hch0 Hch_s0 Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
        ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr,
          Hshr_out, Hpso, Hextra, HexShrOut⟩
      imodintro
      iexists allOuts, ls_out
      isplitl []
      · ipureintro; rw [hC_aos, hct_C]; exact hout
      rw [hC_aos, hC_nbm, hC_rbm, hC_nos]
      iframe HΨ Hpout Hshr_out Hpso HexShrOut
      isplitl [Hbm]; · iapply (absMutBorrowOutputsNested_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ => .rfl) $$ Hbm
      isplitl [Hpend_out]
      · iapply (absPendingProjOutputs_congr_ctx_of_indep (ctx₀ := ctx) (ctx₁ := mergeWaitsCtx ctx A₀ A₁ A)
          fun ℓ v shr hv₁ hv₂ => by
            dsimp only [mergeWaitsCtx]; exact hresLoan_indep ℓ v shr hv₁ hv₂)
        iexact Hpend_out
      isplitl [HresLoan]; · iapply (absNestedLoanResiduals_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ HresLoan
      isplitl [Hrem]
      · rw [hcons_C]
        iapply (absChildOutOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons hprod0 hprod1 fun _ h => h) $$ Hrem
      isplitl [HremShr]
      · rw [hcons_C]
        iapply (absChildOutShrOutputs_remapMerge hne hCA hnotA_cons hnoBoth_cons fun _ h => h) $$ HremShr
      · rw [extraOutsEval_remapMergeExtraOut hne hCA hnotA_cons hnoBoth_cons hprod0 hprod1 hout_cons]
        iexact Hextra

theorem OwnAbsListNested.remapWaitingBacksCore {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {A₀ A₁ A : RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hne : A₀.absId ≠ A₁.absId)
    {absRem : List RegionAbs}
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    (h : ∀ C ∈ absRem, C.absId ≠ A.absId ∧ C.absId ≠ A₀.absId ∧ C.absId ≠ A₁.absId ∧
      (∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A₁.absId → w ≠ A.absId) ∧
      (∀ c ∈ ctx.consumers C.absId, c ≠ A₀.absId → c ≠ A₁.absId → c ≠ A.absId) ∧
      C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup ∧
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn) ∧
      ¬ (A₀.absId ∈ ctx.consumers C.absId ∧ A₁.absId ∈ ctx.consumers C.absId) ∧
      (A₀.absId ∈ C.waitsOn → C.absId ∈ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₁.absId C.absId = []) ∧
      (A₁.absId ∈ C.waitsOn → C.absId ∉ ctx.consumers A₀.absId ∧ ctx.edgeChildTys A₀.absId C.absId = []) ∧
      (A₀.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₁.absId = []) ∧
      (A₁.absId ∈ ctx.consumers C.absId → ctx.edgeChildTys C.absId A₀.absId = []) ∧
      (∀ p ∈ extraOutsOf C.absId, p.1 ∈ ctx.consumers C.absId) ∧
      (∀ v_back, ρ.getBack C.absId = some v_back →
        if C.waitsOn.contains A₀.absId || C.waitsOn.contains A₁.absId then
          let C_after := (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId
          ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₁.absId
            (C.allInSlotData ctx.edgeChildTys)
            (C_after.allInSlotData (mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys) v_back)
        else ρ'.getBack C.absId = some v_back)) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut absRem
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ' (mergeWaitsCtx ctx A₀ A₁ A) fracsReq fracsOut
        ((absRem.map (·.rewriteWaitsOn A.absId A₀.absId)).map (·.rewriteWaitsOn A.absId A₁.absId))
        (fun cid => (extraOutsOf cid).map (remapMergeExtraOut A.absId A₀.absId A₁.absId))
        (fun cid => (extraInOf cid).map (remapMergeExtraIn A.absId A₀.absId A₁.absId))
        extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  rw [BI.BigSepL.bigSepL_map, BI.BigSepL.bigSepL_map]
  refine BI.BigSepL.bigSepL_mono fun {_ C} hk => ?_
  have hCmem := List.mem_of_getElem? hk
  obtain ⟨hCA, hC0, hC1, hnotA, hnotA_cons, hnd_in, hnd_ppl, hnd_w, hnoBoth, hnoBoth_cons,
    hcons0, hcons1, hprod0, hprod1, hout_cons, hback⟩ := h C hCmem
  exact OwnAbsEntryNested.remapMergedChildOut (GF := GF) (Eff := Eff)
    (γt := γt) (M := M) (L := L) (S := S) (S_sym := S_sym)
    (ρ := ρ) (ρ' := ρ') (ctx := ctx) (q_req := fracsReq C.absId) (f_out := fracsOut C.absId)
    (A₀ := A₀) (A₁ := A₁) (A := A) (C := C)
    (extraOuts := extraOutsOf C.absId) (extraIn := extraInOf C.absId)
    (extraShrOuts := extraShrOutsOf C.absId) (extraShrIn := extraShrInOf C.absId)
    hne hCA hC0 hC1 hnotA hnotA_cons hnd_in hnd_ppl hnd_w hnoBoth hnoBoth_cons
    hcons0 hcons1 hprod0 hprod1 hout_cons hresLoan_indep hback

private def listZipSep {α β : Type _} (P : α → β → IProp GF) : List α → List β → IProp GF
  | a :: xs, b :: ys => iprop(P a b ∗ listZipSep P xs ys)
  | _, _ => iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listZipSep_append {α β : Type _} (P : α → β → IProp GF) :
    ∀ {xs₀ xs₁ : List α} {ys₀ ys₁ : List β}, ys₀.length = xs₀.length →
      listZipSep P (xs₀ ++ xs₁) (ys₀ ++ ys₁) ⊣⊢ listZipSep P xs₀ ys₀ ∗ listZipSep P xs₁ ys₁
  | [], xs₁, [], ys₁, _ => BI.emp_sep.symm
  | a :: xs₀, xs₁, b :: ys₀, ys₁, hlen => by
    dsimp only [List.cons_append, listZipSep]
    have ih := listZipSep_append P (xs₀ := xs₀) (xs₁ := xs₁) (ys₀ := ys₀) (ys₁ := ys₁) (by simpa using hlen)
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listZipSep_map_perm {α β : Type _} (P : α → β → IProp GF) (f : α → β) :
    ∀ {xs ys : List α}, xs.Perm ys →
      listZipSep P xs (xs.map f) ⊢ listZipSep P ys (ys.map f)
  | _, _, .nil => .rfl
  | _ :: _, _ :: _, .cons _ h => BI.sep_mono .rfl (listZipSep_map_perm P f h)
  | _ :: _ :: _, _, .swap _ _ _ => BI.sep_left_comm.mp
  | _, _, .trans h₁ h₂ => (listZipSep_map_perm P f h₁).trans (listZipSep_map_perm P f h₂)

private theorem dedupAbsIdsAux_eq_of_nodup :
    ∀ (seen xs : List AbsId), xs.Nodup → (∀ x ∈ xs, x ∉ seen) →
      LLBCSharp.dedupAbsIdsAux seen xs = xs
  | _, [], _, _ => rfl
  | seen, a :: rest, hnd, hdisj => by
    obtain ⟨hna, hnd_r⟩ := List.nodup_cons.mp hnd
    have hns : seen.contains a = false := Bool.eq_false_iff.mpr fun hc => hdisj a List.mem_cons_self (List.contains_iff_mem.mp hc)
    simp only [LLBCSharp.dedupAbsIdsAux, hns, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact dedupAbsIdsAux_eq_of_nodup (a :: seen) rest hnd_r fun x hx hm => by
      rcases List.mem_cons.mp hm with rfl | hms
      · exact hna hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hms

theorem MergeAbs.waitsOn_eq_append {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hnd₀ : A₀.waitsOn.Nodup) (hnd₁ : A₁.waitsOn.Nodup)
    (hdisj : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn)
    (hself₀ : A₀.absId ∉ A₀.waitsOn) (hself₁ : A₁.absId ∉ A₁.waitsOn)
    (hnotA₀ : A.absId ∉ A₀.waitsOn) (hnotA₁ : A.absId ∉ A₁.waitsOn) :
    A.waitsOn = A₀.waitsOn ++ A₁.waitsOn := by
  induction hm with
  | @union A₀' A₁' absId' hwaits =>
    dsimp only
    have hfilt : (A₀'.waitsOn ++ A₁'.waitsOn).filter
        (fun id => id != A₀'.absId && id != A₁'.absId && id != absId') = A₀'.waitsOn ++ A₁'.waitsOn := by
      rw [List.filter_eq_self]
      intro id hid
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      rcases List.mem_append.mp hid with h0 | h1
      · refine ⟨⟨fun h => hself₀ (h ▸ h0), fun h => hwaits.2 (h ▸ h0)⟩, fun h => hnotA₀ (h ▸ h0)⟩
      · refine ⟨⟨fun h => hwaits.1 (h ▸ h1), fun h => hself₁ (h ▸ h1)⟩, fun h => hnotA₁ (h ▸ h1)⟩
    rw [hfilt]
    exact dedupAbsIdsAux_eq_of_nodup [] _
      (List.nodup_append.mpr ⟨hnd₀, hnd₁, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩)
      (fun _ _ h => List.not_mem_nil h)
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih =>
    exact ih hnd₀ hnd₁ hdisj hself₀ hself₁ hnotA₀ hnotA₁

theorem MergeAbs.pendingProj_eq_append {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    A.pendingProjLoansData = A₀.pendingProjLoansData ++ A₁.pendingProjLoansData ∧
    A.pendingProjBorrowsData = A₀.pendingProjBorrowsData ++ A₁.pendingProjBorrowsData := by
  induction hm with
  | union => simp [LLBCSharp.RegionAbs.pendingProjLoansData, LLBCSharp.RegionAbs.pendingProjBorrowsData]
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel A₀' A₁' A' σ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ _ ih =>
    obtain ⟨ihl, ihb⟩ := ih
    simp only [LLBCSharp.RegionAbs.pendingProjLoansData, LLBCSharp.RegionAbs.pendingProjBorrowsData,
      hprojs₀, hprojs₁, List.filterMap_append, List.filterMap_cons,
      LLBCSharp.AbsProj.pendingProjLoansSlotData?, LLBCSharp.AbsProj.pendingProjBorrowsSlotData?,
      List.append_assoc] at ihl ihb ⊢
    exact ⟨ihl, ihb⟩

theorem MergeAbs.slot_decomp {A₀ A₁ A : RegionAbs} (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    ∃ (bm₁_rem lm₀_rem canc_mut : List (LLBCSharp.Loan × LLBCSharp.Ty)),
      (regionAbsBorrowMutTys A₁).Perm (bm₁_rem ++ canc_mut) ∧
      (regionAbsLoanMutTys A₀).Perm (lm₀_rem ++ canc_mut) ∧
      (regionAbsBorrowMutTys A).Perm (regionAbsBorrowMutTys A₀ ++ bm₁_rem) ∧
      (regionAbsLoanMutTys A).Perm (lm₀_rem ++ regionAbsLoanMutTys A₁) := by
  induction hm with
  | @union A₀' A₁' absId' _ =>
    exact ⟨regionAbsBorrowMutTys A₁', regionAbsLoanMutTys A₀', [],
      by simp, by simp, by simp [regionAbsBorrowMutTys], by simp [regionAbsLoanMutTys]⟩
  | @mutCancel A₀' A₁' A' ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    obtain ⟨bm₁_rem, lm₀_rem, canc_mut, hp_b1, hp_l0, hp_bA, hp_lA⟩ := ih
    have h0 : (regionAbsLoanMutTys A₀').Perm ((ℓ, τ) :: regionAbsLoanMutTys { A₀' with vals := pre₀ ++ suf₀ }) := by
      simp only [regionAbsLoanMutTys, hvals₀, List.flatMap_append, List.flatMap_cons,
        activeLoanMutTys, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have h0' : regionAbsBorrowMutTys A₀' = regionAbsBorrowMutTys { A₀' with vals := pre₀ ++ suf₀ } := by
      simp [regionAbsBorrowMutTys, hvals₀, activeBorrowMutTys]
    have h1 : (regionAbsBorrowMutTys A₁').Perm ((ℓ, τ) :: regionAbsBorrowMutTys { A₁' with vals := pre₁ ++ suf₁ }) := by
      simp only [regionAbsBorrowMutTys, hvals₁, List.flatMap_append, List.flatMap_cons,
        activeBorrowMutTys, LLBCSharp.Val.ty, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have h1' : regionAbsLoanMutTys A₁' = regionAbsLoanMutTys { A₁' with vals := pre₁ ++ suf₁ } := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    exact ⟨bm₁_rem, lm₀_rem, (ℓ, τ) :: canc_mut,
      h1.trans ((hp_b1.cons _).trans List.perm_middle.symm),
      h0.trans ((hp_l0.cons _).trans List.perm_middle.symm),
      h0' ▸ hp_bA, h1' ▸ hp_lA⟩
  | @sharedCancel A₀' A₁' A' ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    obtain ⟨bm₁_rem, lm₀_rem, canc_mut, hp_b1, hp_l0, hp_bA, hp_lA⟩ := ih
    have h1 : regionAbsBorrowMutTys A₁' = regionAbsBorrowMutTys { A₁' with vals := pre₁ ++ suf₁ } := by
      simp [regionAbsBorrowMutTys, hvals₁, activeBorrowMutTys]
    have h1' : regionAbsLoanMutTys A₁' = regionAbsLoanMutTys { A₁' with vals := pre₁ ++ suf₁ } := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    exact ⟨bm₁_rem, lm₀_rem, canc_mut, h1 ▸ hp_b1, hp_l0, hp_bA, h1' ▸ hp_lA⟩
  | @projCancel A₀' A₁' A' σ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ _ _ _ _ _ ih =>
    exact ih

private theorem mem_zip_map_eq {α β : Type _} {f : α → β} :
    ∀ {xs : List α} {a : α} {b : β}, (a, b) ∈ xs.zip (xs.map f) → b = f a
  | x :: xs, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; rfl
    · exact mem_zip_map_eq h

private theorem list_map_of_zip_perm {α β : Type _} {f : α → β}
    {xs ys : List α} {hvs : List β} (hlen : hvs.length = ys.length)
    (hp : (xs.zip (xs.map f)).Perm (ys.zip hvs)) : hvs = ys.map f := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  have hmem : (ys[i], hvs[i]) ∈ ys.zip hvs :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hlen]; omega, by simp⟩
  have hmem' := hp.symm.subset hmem
  simpa [List.getElem_map] using mem_zip_map_eq hmem'

private theorem activeLoansMutData_eq_map (v : LLBCSharp.Val) :
    v.activeLoansMutData = (activeLoanMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeLoansMutData, activeLoanMutTys, *]

private theorem activeBorrowsMutData_eq_map (v : LLBCSharp.Val) :
    v.activeBorrowsMutData = (activeBorrowMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeBorrowsMutData, activeBorrowMutTys, *]

private theorem loansMutData_eq_map (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  simp [LLBCSharp.RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih => simp [activeLoansMutData_eq_map, ih]

private theorem borrowsMutData_eq_map (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  simp [LLBCSharp.RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih => simp [activeBorrowsMutData_eq_map, ih]

private def mutBorrowAtom (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (ctx : NestedResCtx GF) (p : LLBCSharp.Loan × LLBCSharp.Ty) (hv : DataVal) : IProp GF :=
  if isNestedMutSlot p.2 then
    iprop(∃ (v_new : LLBC.Val) (shr_new : ShrList),
      (L p.1 ↦mut[γt] v_new) ∗ symRawShrTokBag γt shr_new ∗ ctx.resBor p.1 v_new shr_new ∗
      ⌜SymTyMatchesOwn p.2 v_new hv ∧ SymShrTokMatch shr_new (symShrLeaves p.2 v_new hv)⌝)
  else
    iprop(∃ (v_out_llbc : LLBC.Val),
      (L p.1 ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_eq_listZipSep {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs =
        listZipSep (mutBorrowAtom γt L ctx) slots hvs
  | [], [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, hlen => by
    dsimp only [absMutBorrowOutputsNested, listZipSep, mutBorrowAtom]
    rw [absMutBorrowOutputsNested_eq_listZipSep (by simpa using hlen)]
    by_cases hn : isNestedMutSlot τ = Bool.true <;> simp [hn]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listZipSep_congr_elem {α β : Type _} (P Q : α → β → IProp GF) :
    ∀ {xs : List α} {ys : List β},
      (∀ a ∈ xs, ∀ b, P a b = Q a b) →
      listZipSep P xs ys = listZipSep Q xs ys
  | [], _, _ | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    dsimp only [listZipSep]
    rw [h x List.mem_cons_self y, listZipSep_congr_elem P Q (fun a ha b => h a (List.mem_cons_of_mem _ ha) b)]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mutBorrow_canc_to_loanInputs {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      listZipSep (mutBorrowAtom (GF := GF) γt L ctx) slots hvs ⊢
        ∃ nestedIns, absMutLoanInputsNested γt L slots hvs nestedIns
  | [], [], _ => by
    dsimp only [listZipSep]; iintro _
    iexists []; dsimp only [absMutLoanInputsNested]; ipureintro; trivial
  | (ℓ, τ) :: rest, hv :: hvs, hlen => by
    dsimp only [listZipSep, mutBorrowAtom]
    iintro ⟨Hhd, Htl⟩
    icases (mutBorrow_canc_to_loanInputs (by simpa using hlen)) $$ Htl with ⟨%ns', Hns'⟩
    by_cases hn : isNestedMutSlot τ = Bool.true
    · irevert Hhd; simp only [hn, ↓reduceIte]; iintro Hhd
      icases Hhd with ⟨%v_new, %shr_new, Hpt, Hbag, _, %Hp⟩
      iexists (v_new, shr_new) :: ns'
      dsimp only [absMutLoanInputsNested]; simp only [hn, ↓reduceIte]
      isplitl [Hpt Hbag]
      · iframe Hpt Hbag; ipureintro; exact Hp
      · iexact Hns'
    · irevert Hhd; simp only [hn, Bool.false_eq_true, ↓reduceIte]; iintro Hhd
      iexists ns'
      dsimp only [absMutLoanInputsNested]; simp only [hn, Bool.false_eq_true, ↓reduceIte]
      isplitl [Hhd]; · iexact Hhd
      · iexact Hns'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_append_intro {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₀ hvs₁ : List DataVal}
      {ns₀ ns₁ : List (LLBC.Val × ShrList)},
      hvs₀.length = slots₀.length →
      absMutLoanInputsNested (GF := GF) γt L slots₀ hvs₀ ns₀ ∗
        absMutLoanInputsNested γt L slots₁ hvs₁ ns₁ ⊢
        absMutLoanInputsNested γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ns₀ ++ ns₁) ∗
        (absNestedLoanResiduals ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ns₀ ++ ns₁) -∗
          absNestedLoanResiduals ctx slots₀ hvs₀ ns₀ ∗
          absNestedLoanResiduals ctx slots₁ hvs₁ ns₁)
  | [], slots₁, [], hvs₁, ns₀, ns₁, _ => by
    cases ns₀ with
    | nil =>
      simp only [List.nil_append]
      iintro ⟨_, H1⟩; isplitl [H1]; · iexact H1
      · iintro Hres; isplitr [Hres]; · (dsimp only [absNestedLoanResiduals]; ipureintro; trivial)
        · iexact Hres
    | cons _ _ =>
      dsimp only [absMutLoanInputsNested]
      iintro ⟨Hbot, _⟩; icases Hbot with %hf; exact False.elim hf
  | (ℓ, τ) :: s₀, s₁, hv :: hvs₀, hvs₁, ns₀, ns₁, hlen => by
    have ih := fun n0 => absMutLoanInputsNested_append_intro (γt := γt) (L := L) (ctx := ctx)
      (slots₀ := s₀) (slots₁ := s₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) (ns₀ := n0) (ns₁ := ns₁) (by simpa using hlen)
    by_cases hn : isNestedMutSlot τ = Bool.true
    · cases ns₀ with
      | nil =>
        simp only [absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨Hbot, _⟩; icases Hbot with %hf; exact False.elim hf
      | cons p ns₀' =>
        rcases p with ⟨v_gb, shr_gb⟩
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨⟨Hp, H0⟩, H1⟩
        ihave Hrec := (ih ns₀') $$ [H0 H1]; · iframe H0 H1
        icases Hrec with ⟨Hrest, Hwand⟩
        isplitl [Hp Hrest]; · iframe Hp Hrest
        iintro Hres
        irevert Hres; simp only [absNestedLoanResiduals, hn, ↓reduceIte]; iintro ⟨Hr0, Hrt⟩
        ihave Hw := Hwand $$ Hrt
        icases Hw with ⟨Hr0', Hr1⟩
        isplitl [Hr0 Hr0']; · iframe Hr0 Hr0'
        · iexact Hr1
    · simp only [List.cons_append, absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hp, H0⟩, H1⟩
      ihave Hrec := (ih ns₀) $$ [H0 H1]; · iframe H0 H1
      icases Hrec with ⟨Hrest, Hwand⟩
      isplitl [Hp Hrest]; · iframe Hp Hrest
      iintro Hres
      irevert Hres; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]; iintro Hres
      iapply Hwand $$ Hres

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_append_elim {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₀ hvs₁ : List DataVal}
      {ns : List (LLBC.Val × ShrList)},
      hvs₀.length = slots₀.length →
      absMutLoanInputsNested (GF := GF) γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ns ⊢
        ∃ ns₀ ns₁,
          absMutLoanInputsNested γt L slots₀ hvs₀ ns₀ ∗
          absMutLoanInputsNested γt L slots₁ hvs₁ ns₁ ∗
          (absNestedLoanResiduals ctx slots₀ hvs₀ ns₀ -∗
            absNestedLoanResiduals ctx slots₁ hvs₁ ns₁ -∗
            absNestedLoanResiduals ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ns)
  | [], slots₁, [], hvs₁, ns, _ => by
    simp only [List.nil_append]
    iintro H1; iexists [], ns
    isplitl []; · (dsimp only [absMutLoanInputsNested]; ipureintro; trivial)
    isplitl [H1]; · iexact H1
    · iintro _ Hres; iexact Hres
  | (ℓ, τ) :: s₀, s₁, hv :: hvs₀, hvs₁, ns, hlen => by
    by_cases hn : isNestedMutSlot τ = Bool.true
    · cases ns with
      | nil =>
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro Hbot; icases Hbot with %hf; exact False.elim hf
      | cons p ns' =>
        rcases p with ⟨v_gb, shr_gb⟩
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨Hp, Hrest⟩
        icases (absMutLoanInputsNested_append_elim (ctx := ctx) (by simpa using hlen)) $$ Hrest with
          ⟨%ns₀, %ns₁, H0, H1, Hw⟩
        iexists (v_gb, shr_gb) :: ns₀, ns₁
        isplitl [Hp H0]; · dsimp only; iframe Hp H0
        isplitl [H1]; · iexact H1
        · iintro Hr0 Hr1
          irevert Hr0; simp only [absNestedLoanResiduals, hn, ↓reduceIte]
          iintro ⟨Hr0_hd, Hr0_tl⟩
          isplitl [Hr0_hd]; · iexact Hr0_hd
          · iapply Hw $$ Hr0_tl Hr1
    · simp only [List.cons_append, absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hp, Hrest⟩
      icases (absMutLoanInputsNested_append_elim (ctx := ctx) (by simpa using hlen)) $$ Hrest with
        ⟨%ns₀, %ns₁, H0, H1, Hw⟩
      iexists ns₀, ns₁
      isplitl [Hp H0]; · iframe Hp H0
      isplitl [H1]; · iexact H1
      · iintro Hr0 Hr1
        irevert Hr0; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]
        iintro Hr0
        iapply Hw $$ Hr0 Hr1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_perm {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {slots slots' : List (LLBCSharp.Loan × LLBCSharp.Ty)}
    (hp : slots.Perm slots') :
    ∀ {hvs : List DataVal} {ns : List (LLBC.Val × ShrList)},
      hvs.length = slots.length →
      absMutLoanInputsNested (GF := GF) γt L slots hvs ns ⊢
        ∃ (hvs' : List DataVal) (ns' : List (LLBC.Val × ShrList)),
          ⌜hvs'.length = slots'.length ∧ (slots.zip hvs).Perm (slots'.zip hvs')⌝ ∗
          absMutLoanInputsNested γt L slots' hvs' ns' ∗
          (absNestedLoanResiduals ctx slots' hvs' ns' -∗
            absNestedLoanResiduals ctx slots hvs ns) := by
  induction hp with
  | nil =>
    intro hvs ns hlen
    cases hvs with
    | cons _ _ => cases hlen
    | nil =>
      cases ns with
      | cons _ _ =>
        dsimp only [absMutLoanInputsNested]
        iintro Hbot; icases Hbot with %hf; exact False.elim hf
      | nil =>
        iintro _
        iexists [], []
        isplitl []; · ipureintro; exact ⟨rfl, .nil⟩
        isplitl []; · (dsimp only [absMutLoanInputsNested]; ipureintro; trivial)
        · iintro _; dsimp only [absNestedLoanResiduals]; ipureintro; trivial
  | @cons x s s' _ ih =>
    intro hvs ns hlen
    rcases x with ⟨ℓ, τ⟩
    cases hvs with
    | nil => cases hlen
    | cons hv hvs_t =>
      by_cases hn : isNestedMutSlot τ = Bool.true
      · cases ns with
        | nil =>
          simp only [absMutLoanInputsNested, hn, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        | cons p ns_t =>
          rcases p with ⟨v_gb, shr_gb⟩
          simp only [absMutLoanInputsNested, hn, ↓reduceIte]
          iintro ⟨Hp, Hrest⟩
          icases (ih (by simpa using hlen)) $$ Hrest with ⟨%hvs', %ns', ⟨%hl', %hpz⟩, Htl, Hw⟩
          iexists hv :: hvs', (v_gb, shr_gb) :: ns'
          isplitl []; · ipureintro; exact ⟨by simp [hl'], (hpz.cons _)⟩
          isplitl [Hp Htl]; · simp only [absMutLoanInputsNested, hn, ↓reduceIte]; iframe Hp Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hn, ↓reduceIte]; iintro ⟨Hr0, Hrt⟩
            isplitl [Hr0]; · iexact Hr0
            · iapply Hw $$ Hrt
      · simp only [absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hp, Hrest⟩
        icases (ih (by simpa using hlen)) $$ Hrest with ⟨%hvs', %ns', ⟨%hl', %hpz⟩, Htl, Hw⟩
        iexists hv :: hvs', ns'
        isplitl []; · ipureintro; exact ⟨by simp [hl'], (hpz.cons _)⟩
        isplitl [Hp Htl]; · simp only [absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]; iframe Hp Htl
        · iintro Hres
          irevert Hres; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]; iintro Hres
          iapply Hw $$ Hres
  | @swap x y s =>
    intro hvs ns hlen
    rcases x with ⟨ℓx, τx⟩; rcases y with ⟨ℓy, τy⟩
    rcases hvs with _ | ⟨hvy, _ | ⟨hvx, hvs_t⟩⟩ <;> simp only [List.length_cons] at hlen
    · cases hlen
    · cases hlen
    · by_cases hny : isNestedMutSlot τy = Bool.true <;> by_cases hnx : isNestedMutSlot τx = Bool.true
      · rcases ns with _ | ⟨⟨vy, sy⟩, _ | ⟨⟨vx, sx⟩, ns_t⟩⟩
        · simp only [absMutLoanInputsNested, hny, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, ↓reduceIte]
          iintro ⟨_, Hbot⟩; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vx, sx) :: (vy, sy) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, ↓reduceIte]; iintro ⟨Rx, Ry, Rtl⟩; iframe Ry Rx Rtl
      · rcases ns with _ | ⟨⟨vy, sy⟩, ns_t⟩
        · simp only [absMutLoanInputsNested, hny, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vy, sy) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
      · rcases ns with _ | ⟨⟨vx, sx⟩, ns_t⟩
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨_, Hbot⟩; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vx, sx) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
      · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hy, Hx, Htl⟩
        iexists hvx :: hvy :: hvs_t, ns
        isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
        isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
        · iintro Hres
          irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
  | @trans s₁ s₂ s₃ _ _ ih₁ ih₂ =>
    intro hvs ns hlen
    iintro H1
    icases (ih₁ hlen) $$ H1 with ⟨%hvs₂, %ns₂, ⟨%hl₂, %hp₁₂⟩, H2, Hw₁₂⟩
    icases (ih₂ hl₂) $$ H2 with ⟨%hvs₃, %ns₃, ⟨%hl₃, %hp₂₃⟩, H3, Hw₂₃⟩
    iexists hvs₃, ns₃
    isplitl []; · ipureintro; exact ⟨hl₃, hp₁₂.trans hp₂₃⟩
    isplitl [H3]; · iexact H3
    · iintro Hr3; iapply Hw₁₂; iapply Hw₂₃ $$ Hr3

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShr_merge_step_core {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {A₀ A₁ A : RegionAbs}, LLBCSharp.MergeAbs A₀ A₁ A →
    ∃ U_in₀ U_out₁ : IProp GF,
      (absProjShrInputs (GF := GF) γt S_sym A.projs ⊢ U_in₀ ∗ absProjShrInputs γt S_sym A₁.projs) ∧
      (U_in₀ ∗ absProjShrOutputs γt S_sym A₁.projs ⊢ absProjShrInputs γt S_sym A₀.projs ∗ U_out₁) ∧
      (absProjShrOutputs γt S_sym A₀.projs ∗ U_out₁ ⊢ absProjShrOutputs γt S_sym A.projs)
  | _, _, _, .union A₀ A₁ _ _ _ =>
    ⟨_, _, (absProjShrInputs_append (γt := γt) (S_sym := S_sym) A₀.projs A₁.projs).mp, .rfl,
      (absProjShrOutputs_append (γt := γt) (S_sym := S_sym) A₀.projs A₁.projs).mpr⟩
  | _, _, _, .mutCancel _ _ hm | _, _, _, .sharedCancel _ _ hm => by
    simpa using absProjShr_merge_step_core (γt := γt) (S_sym := S_sym) hm
  | _, _, _, @LLBCSharp.MergeAbs.projCancel _ _ _ σ τ₀ τ' R₀ R' pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ hmatch _ hm => by
    obtain ⟨U_in₀, U_out₁, h1, h2, h3⟩ := absProjShr_merge_step_core (γt := γt) (S_sym := S_sym) hm
    refine ⟨U_in₀, U_out₁, ?_, ?_, ?_⟩
    · refine h1.trans (BI.sep_mono .rfl ?_)
      rw [hprojs₁, List.append_assoc]
      exact (absProjShrInputs_append (γt := γt) (S_sym := S_sym) _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (absProjShrInputs_append (γt := γt) (S_sym := S_sym) _ _).mpr)
    · rw [hprojs₁, hprojs₀]
      have hsplit : absProjShrOutputs (GF := GF) γt S_sym (pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁) ⊢
          absProjShrOutputs γt S_sym [.projBorrows σ τ' R'] ∗ absProjShrOutputs γt S_sym (pre₁ ++ suf₁) := by
        rw [List.append_assoc]
        refine (absProjShrOutputs_append (γt := γt) (S_sym := S_sym) _ _).mp.trans ?_
        refine (BI.sep_mono .rfl (absProjShrOutputs_append (γt := γt) (S_sym := S_sym) [_] _).mp).trans ?_
        exact BI.sep_left_comm.mp.trans (BI.sep_mono .rfl (absProjShrOutputs_append (γt := γt) (S_sym := S_sym) _ _).mpr)
      iintro ⟨Hu, H1⟩
      icases hsplit $$ H1 with ⟨Hb, H1'⟩
      ihave Hw := h2 $$ [Hu H1']; · iframe Hu H1'
      icases Hw with ⟨H0, Ho⟩
      isplitr [Ho]
      · ihave Hc := (absProjShrCancel (σ := σ) (pre₀ := pre₀) (suf₀ := suf₀) (pre₁ := []) (suf₁ := []) hmatch) $$ [H0 Hb]
        · iframe H0; irevert Hb; simp only [List.nil_append, List.append_nil]; iintro Hb; iexact Hb
        · icases Hc with ⟨H0', _⟩; iexact H0'
      · iexact Ho
    · refine (BI.sep_mono ?_ .rfl).trans h3
      rw [hprojs₀, List.append_assoc]
      exact (absProjShrOutputs_append (γt := γt) (S_sym := S_sym) _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
          (absProjShrOutputs_append (γt := γt) (S_sym := S_sym) _ _).mpr)

private theorem mergeAbs_proj_partition_core {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    ∃ (canc : List (LLBCSharp.AbsProj × LLBCSharp.AbsProj)) (uncanc₀ uncanc₁ : List LLBCSharp.AbsProj),
      A₀.projs.Perm (canc.map Prod.fst ++ uncanc₀) ∧
      A₁.projs.Perm (canc.map Prod.snd ++ uncanc₁) ∧
      A.projs.Perm (uncanc₀ ++ uncanc₁) ∧
      (∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
        c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
        LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) := by
  induction hm with
  | union A₀' A₁' _ _ => exact ⟨[], A₀'.projs, A₁'.projs, .refl _, .refl _, .refl _, fun _ h => (nomatch h)⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel A₀' A₁' A' σ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ hp₀ hp₁ hmatch hnr _ ih =>
    obtain ⟨canc, u₀, u₁, h0, h1, hA, hspec⟩ := ih
    refine ⟨(.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) :: canc, u₀, u₁, ?_, ?_, hA, ?_⟩
    · rw [hp₀]; simp only [List.append_assoc, List.singleton_append]; exact List.perm_middle.trans (h0.cons _)
    · rw [hp₁]; simp only [List.append_assoc, List.singleton_append]; exact List.perm_middle.trans (h1.cons _)
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨σ, τ₀, R₀, τ₁, R₁, rfl, hmatch, hnr⟩
      · exact hspec c hc

private def projLoansTyped? : LLBCSharp.AbsProj → Option ((LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy)
  | .projLoans σ τ R => (giveBackDataTy? R τ).map fun d => ((σ, τ, R), d)
  | _ => none

private def projBorrowsTyped? : LLBCSharp.AbsProj → Option ((LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy)
  | .projBorrows σ τ R => (giveBackDataTy? R τ).map fun d => ((σ, τ, R), d)
  | _ => none

private def projTypedSlot (x : (LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy) :
    LLBCSharp.SlotKey × DataTy := (.symProj x.1.1 x.1.2.2, x.2)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutInputs_eq_listZipSep {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ ps hvs, hvs.length = (ps.filterMap projLoansTyped?).length →
      absProjMutInputs (GF := GF) γt S_sym ps hvs =
        listZipSep (fun x hv => projMutAtom γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv) (ps.filterMap projLoansTyped?) hvs
  | [], [], _ => rfl
  | [], _ :: _, hlen => by cases hlen
  | .projLoans σ τ R :: ps, hvs, hlen => by
    simp only [absProjMutInputs, List.filterMap_cons, projLoansTyped?] at hlen ⊢
    cases h : giveBackDataTy? R τ <;> simp only [h, Option.map_none, Option.map_some] at hlen ⊢
    · exact absProjMutInputs_eq_listZipSep ps hvs hlen
    · cases hvs with
      | nil => cases hlen
      | cons hv hvs' =>
        simp only [listZipSep]
        rw [absProjMutInputs_eq_listZipSep ps hvs' (by simpa using hlen)]
  | .projBorrows _ _ _ :: ps, hvs, hlen | .pendingProjLoans _ _ _ :: ps, hvs, hlen
  | .pendingProjBorrows _ _ _ :: ps, hvs, hlen =>
    absProjMutInputs_eq_listZipSep ps hvs hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_eq_listZipSep {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ ps hvs, hvs.length = (ps.filterMap projBorrowsTyped?).length →
      absProjMutOutputs (GF := GF) γt S_sym ps hvs =
        listZipSep (fun x hv => projMutAtom γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv) (ps.filterMap projBorrowsTyped?) hvs
  | [], [], _ => rfl
  | [], _ :: _, hlen => by cases hlen
  | .projBorrows σ τ R :: ps, hvs, hlen => by
    simp only [absProjMutOutputs, List.filterMap_cons, projBorrowsTyped?] at hlen ⊢
    cases h : giveBackDataTy? R τ <;> simp only [h, Option.map_none, Option.map_some] at hlen ⊢
    · exact absProjMutOutputs_eq_listZipSep ps hvs hlen
    · cases hvs with
      | nil => cases hlen
      | cons hv hvs' =>
        simp only [listZipSep]
        rw [absProjMutOutputs_eq_listZipSep ps hvs' (by simpa using hlen)]
  | .projLoans _ _ _ :: ps, hvs, hlen | .pendingProjLoans _ _ _ :: ps, hvs, hlen
  | .pendingProjBorrows _ _ _ :: ps, hvs, hlen =>
    absProjMutOutputs_eq_listZipSep ps hvs hlen

private theorem filterMap_projLoansTyped?_map (ps : List LLBCSharp.AbsProj) :
    (ps.filterMap projLoansTyped?).map projTypedSlot = ps.filterMap LLBCSharp.AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, projLoansTyped?, LLBCSharp.AbsProj.projLoansSlotData?, ih] <;>
      first | rfl | (cases giveBackDataTy? _ _ <;> simp [projTypedSlot, ih])

private theorem filterMap_projBorrowsTyped?_map (ps : List LLBCSharp.AbsProj) :
    (ps.filterMap projBorrowsTyped?).map projTypedSlot = ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, projBorrowsTyped?, LLBCSharp.AbsProj.projBorrowsSlotData?, ih] <;>
      first | rfl | (cases giveBackDataTy? _ _ <;> simp [projTypedSlot, ih])

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_append (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    ∀ ps₀ ps₁,
      absPendingProjShrInputs (GF := GF) γt ctx (ps₀ ++ ps₁) ⊣⊢
        absPendingProjShrInputs γt ctx ps₀ ∗ absPendingProjShrInputs γt ctx ps₁
  | [], _ => BI.emp_sep.symm
  | p :: ps₀, ps₁ => by
    have ih := absPendingProjShrInputs_append γt ctx ps₀ ps₁
    cases p <;> simp only [List.cons_append, absPendingProjShrInputs]
    case pendingProjLoans => exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    all_goals exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_append (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF) :
    ∀ ps₀ ps₁,
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps₀ ++ ps₁) ⊣⊢
        absPendingProjShrOutputs γt M ctx ps₀ ∗ absPendingProjShrOutputs γt M ctx ps₁
  | [], _ => BI.emp_sep.symm
  | p :: ps₀, ps₁ => by
    have ih := absPendingProjShrOutputs_append γt M ctx ps₀ ps₁
    cases p <;> simp only [List.cons_append, absPendingProjShrOutputs]
    case pendingProjBorrows => exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    all_goals exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShr_merge_step (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF) :
    ∀ {A₀ A₁ A : RegionAbs}, LLBCSharp.MergeAbs A₀ A₁ A →
      (absPendingProjShrInputs (GF := GF) γt ctx A.projs ⊢
        absPendingProjShrInputs γt ctx A₀.projs ∗ absPendingProjShrInputs γt ctx A₁.projs) ∧
      (absPendingProjShrOutputs γt M ctx A₀.projs ∗ absPendingProjShrOutputs γt M ctx A₁.projs ⊢
        absPendingProjShrOutputs γt M ctx A.projs)
  | _, _, _, .union A₀ A₁ _ _ _ =>
    ⟨(absPendingProjShrInputs_append γt ctx A₀.projs A₁.projs).mp,
     (absPendingProjShrOutputs_append γt M ctx A₀.projs A₁.projs).mpr⟩
  | _, _, _, .mutCancel _ _ hm | _, _, _, .sharedCancel _ _ hm => by
    simpa using absPendingProjShr_merge_step γt M ctx hm
  | _, _, _, .projCancel hprojs₀ hprojs₁ _ _ hm => by
    obtain ⟨h1, h2⟩ := absPendingProjShr_merge_step γt M ctx hm
    refine ⟨h1.trans (BI.sep_mono ?_ ?_), (BI.sep_mono ?_ ?_).trans h2⟩
    · rw [hprojs₀, List.append_assoc]
      exact (absPendingProjShrInputs_append γt ctx _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absPendingProjShrInputs]; exact .rfl)).trans
          (absPendingProjShrInputs_append γt ctx _ _).mpr)
    · rw [hprojs₁, List.append_assoc]
      exact (absPendingProjShrInputs_append γt ctx _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absPendingProjShrInputs]; exact .rfl)).trans
          (absPendingProjShrInputs_append γt ctx _ _).mpr)
    · rw [hprojs₀, List.append_assoc]
      exact (absPendingProjShrOutputs_append γt M ctx _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absPendingProjShrOutputs]; exact .rfl)).trans
          (absPendingProjShrOutputs_append γt M ctx _ _).mpr)
    · rw [hprojs₁, List.append_assoc]
      exact (absPendingProjShrOutputs_append γt M ctx _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absPendingProjShrOutputs]; exact .rfl)).trans
          (absPendingProjShrOutputs_append γt M ctx _ _).mpr)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_append (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    ∀ ps₀ ps₁ hvs₀ hvs₁,
      hvs₀.length = (ps₀.filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData?).length →
      absPendingProjInputs (GF := GF) γt ctx (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absPendingProjInputs γt ctx ps₀ hvs₀ ∗ absPendingProjInputs γt ctx ps₁ hvs₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | [], _, _ :: _, _, h => by cases h
  | p :: ps₀, ps₁, hvs₀, hvs₁, h => by
    cases p <;> simp only [List.cons_append, absPendingProjInputs, List.filterMap_cons,
      LLBCSharp.AbsProj.pendingProjLoansSlotData?] at h ⊢
    case pendingProjLoans ℓ τ R =>
      cases hg : giveBackDataTy? R τ <;> simp only [hg, Option.map_none, Option.map_some] at h ⊢
      · exact (BI.sep_congr_right (absPendingProjInputs_append γt ctx ps₀ ps₁ hvs₀ hvs₁ h)).trans BI.sep_assoc.symm
      · cases hvs₀ with
        | nil => cases h
        | cons hv hvs₀' =>
          exact (BI.sep_congr_right (absPendingProjInputs_append γt ctx ps₀ ps₁ hvs₀' hvs₁ (by simpa using h))).trans BI.sep_assoc.symm
    all_goals exact absPendingProjInputs_append γt ctx ps₀ ps₁ hvs₀ hvs₁ h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_skip_proj (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    (pre suf : List LLBCSharp.AbsProj) {p : LLBCSharp.AbsProj}
    (hp : LLBCSharp.AbsProj.pendingProjLoansSlotData? p = none ∧
      absPendingProjInputs (GF := GF) γt ctx [p] [] = iprop(emp))
    {hvs : List DataVal} (hlen : hvs.length = ((pre ++ suf).filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData?).length) :
    absPendingProjInputs (GF := GF) γt ctx (pre ++ [p] ++ suf) hvs ⊣⊢
      absPendingProjInputs γt ctx (pre ++ suf) hvs := by
  let n := (pre.filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData?).length
  have hn : (hvs.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left]; rw [List.filterMap_append, List.length_append] at hlen; omega
  have ha := absPendingProjInputs_append γt ctx pre ([p] ++ suf) (hvs.take n) (hvs.drop n) hn
  have hb := absPendingProjInputs_append γt ctx pre suf (hvs.take n) (hvs.drop n) hn
  have hc : absPendingProjInputs (GF := GF) γt ctx ([p] ++ suf) (hvs.drop n) ⊣⊢
      absPendingProjInputs γt ctx suf (hvs.drop n) := by
    have h0 : ([] : List DataVal).length = ([p].filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData?).length := by
      simp [hp.1]
    exact (absPendingProjInputs_append γt ctx [p] suf [] (hvs.drop n) h0).trans
      (by rw [hp.2]; exact BI.emp_sep)
  rw [List.append_assoc, ← List.take_append_drop n hvs] at ⊢
  exact (ha.trans (BI.sep_congr_right hc)).trans hb.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_merge_step (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    ∀ {A₀ A₁ A : RegionAbs} {hvs₀ hvs₁ : List DataVal},
      LLBCSharp.MergeAbs A₀ A₁ A →
      hvs₀.length = A₀.pendingProjLoansData.length →
      hvs₁.length = A₁.pendingProjLoansData.length →
      absPendingProjInputs (GF := GF) γt ctx A.projs (hvs₀ ++ hvs₁) ⊢
        absPendingProjInputs γt ctx A₀.projs hvs₀ ∗ absPendingProjInputs γt ctx A₁.projs hvs₁
  | _, _, _, hvs₀, hvs₁, .union A₀ A₁ _ _ _, h0, _ =>
    (absPendingProjInputs_append γt ctx A₀.projs A₁.projs hvs₀ hvs₁ h0).mp
  | _, _, _, _, _, .mutCancel _ _ hm, h0, h1 | _, _, _, _, _, .sharedCancel _ _ hm, h0, h1 => by
    simpa using absPendingProjInputs_merge_step γt ctx hm h0 h1
  | _, _, _, hvs₀, hvs₁, @LLBCSharp.MergeAbs.projCancel _ _ _ σ τ R σ' τ' pre₀ suf₀ pre₁ suf₁ hp₀ hp₁ _ _ hm, h0, h1 => by
    have h0' : hvs₀.length = ((pre₀ ++ suf₀).filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData?).length := by
      simpa only [LLBCSharp.RegionAbs.pendingProjLoansData, hp₀, List.append_assoc, List.singleton_append,
        List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?,
        List.length_append] using h0
    have h1' : hvs₁.length = ((pre₁ ++ suf₁).filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData?).length := by
      simpa only [LLBCSharp.RegionAbs.pendingProjLoansData, hp₁, List.append_assoc, List.singleton_append,
        List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?,
        List.length_append] using h1
    refine (absPendingProjInputs_merge_step γt ctx hm h0' h1').trans (BI.sep_mono ?_ ?_)
    · rw [hp₀]; exact (absPendingProjInputs_skip_proj γt ctx pre₀ suf₀ ⟨rfl, rfl⟩ h0').mpr
    · rw [hp₁]; exact (absPendingProjInputs_skip_proj γt ctx pre₁ suf₁ ⟨rfl, rfl⟩ h1').mpr

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_append (γt : LLBC.ThreadId) (M : CoPset)
    (ctx : NestedResCtx GF) (tbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    ∀ ps₀ ps₁ hvs₀ hvs₁,
      hvs₀.length = (ps₀.filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).length →
      absPendingProjOutputs (GF := GF) γt M ctx tbl (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absPendingProjOutputs γt M ctx tbl ps₀ hvs₀ ∗ absPendingProjOutputs γt M ctx tbl ps₁ hvs₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | [], _, _ :: _, _, h => by cases h
  | p :: ps₀, ps₁, hvs₀, hvs₁, h => by
    cases p <;> simp only [List.cons_append, absPendingProjOutputs, List.filterMap_cons,
      LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at h ⊢
    case pendingProjBorrows ℓ τ R =>
      cases hg : giveBackDataTy? R τ <;> simp only [hg, Option.map_none, Option.map_some] at h ⊢
      · exact (BI.sep_congr_right (absPendingProjOutputs_append γt M ctx tbl ps₀ ps₁ hvs₀ hvs₁ h)).trans BI.sep_assoc.symm
      · cases hvs₀ with
        | nil => cases h
        | cons hv hvs₀' =>
          exact (BI.sep_congr_right (absPendingProjOutputs_append γt M ctx tbl ps₀ ps₁ hvs₀' hvs₁ (by simpa using h))).trans BI.sep_assoc.symm
    all_goals exact absPendingProjOutputs_append γt M ctx tbl ps₀ ps₁ hvs₀ hvs₁ h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_skip_proj (γt : LLBC.ThreadId) (M : CoPset)
    (ctx : NestedResCtx GF) (tbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (pre suf : List LLBCSharp.AbsProj) {p : LLBCSharp.AbsProj}
    (hp : LLBCSharp.AbsProj.pendingProjBorrowsSlotData? p = none ∧
      absPendingProjOutputs (GF := GF) γt M ctx tbl [p] [] = iprop(emp))
    {hvs : List DataVal} (hlen : hvs.length = ((pre ++ suf).filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).length) :
    absPendingProjOutputs (GF := GF) γt M ctx tbl (pre ++ [p] ++ suf) hvs ⊣⊢
      absPendingProjOutputs γt M ctx tbl (pre ++ suf) hvs := by
  let n := (pre.filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).length
  have hn : (hvs.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left]; rw [List.filterMap_append, List.length_append] at hlen; omega
  have ha := absPendingProjOutputs_append γt M ctx tbl pre ([p] ++ suf) (hvs.take n) (hvs.drop n) hn
  have hb := absPendingProjOutputs_append γt M ctx tbl pre suf (hvs.take n) (hvs.drop n) hn
  have hc : absPendingProjOutputs (GF := GF) γt M ctx tbl ([p] ++ suf) (hvs.drop n) ⊣⊢
      absPendingProjOutputs γt M ctx tbl suf (hvs.drop n) := by
    have h0 : ([] : List DataVal).length = ([p].filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).length := by
      simp [hp.1]
    exact (absPendingProjOutputs_append γt M ctx tbl [p] suf [] (hvs.drop n) h0).trans
      (by rw [hp.2]; exact BI.emp_sep)
  rw [List.append_assoc, ← List.take_append_drop n hvs] at ⊢
  exact (ha.trans (BI.sep_congr_right hc)).trans hb.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_merge_step (γt : LLBC.ThreadId) (M : CoPset)
    (ctx : NestedResCtx GF) (tbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    ∀ {A₀ A₁ A : RegionAbs} {hvs₀ hvs₁ : List DataVal},
      LLBCSharp.MergeAbs A₀ A₁ A →
      hvs₀.length = A₀.pendingProjBorrowsData.length →
      hvs₁.length = A₁.pendingProjBorrowsData.length →
      absPendingProjOutputs (GF := GF) γt M ctx tbl A₀.projs hvs₀ ∗
        absPendingProjOutputs γt M ctx tbl A₁.projs hvs₁ ⊢
        absPendingProjOutputs γt M ctx tbl A.projs (hvs₀ ++ hvs₁)
  | _, _, _, hvs₀, hvs₁, .union A₀ A₁ _ _ _, h0, _ =>
    (absPendingProjOutputs_append γt M ctx tbl A₀.projs A₁.projs hvs₀ hvs₁ h0).mpr
  | _, _, _, _, _, .mutCancel _ _ hm, h0, h1 | _, _, _, _, _, .sharedCancel _ _ hm, h0, h1 => by
    simpa using absPendingProjOutputs_merge_step γt M ctx tbl hm h0 h1
  | _, _, _, hvs₀, hvs₁, @LLBCSharp.MergeAbs.projCancel _ _ _ σ τ R σ' τ' pre₀ suf₀ pre₁ suf₁ hp₀ hp₁ _ _ hm, h0, h1 => by
    have h0' : hvs₀.length = ((pre₀ ++ suf₀).filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).length := by
      simpa only [LLBCSharp.RegionAbs.pendingProjBorrowsData, hp₀, List.append_assoc, List.singleton_append,
        List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjBorrowsSlotData?,
        List.length_append] using h0
    have h1' : hvs₁.length = ((pre₁ ++ suf₁).filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).length := by
      simpa only [LLBCSharp.RegionAbs.pendingProjBorrowsData, hp₁, List.append_assoc, List.singleton_append,
        List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjBorrowsSlotData?,
        List.length_append] using h1
    refine (BI.sep_mono ?_ ?_).trans (absPendingProjOutputs_merge_step γt M ctx tbl hm h0' h1')
    · rw [hp₀]; exact (absPendingProjOutputs_skip_proj γt M ctx tbl pre₀ suf₀ ⟨rfl, rfl⟩ h0').mp
    · rw [hp₁]; exact (absPendingProjOutputs_skip_proj γt M ctx tbl pre₁ suf₁ ⟨rfl, rfl⟩ h1').mp

private theorem lookupSlotDataVal_append_of_mem_fst
    (t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) {k : LLBCSharp.SlotKey × DataTy}
    (h : k ∈ t₀.map Prod.fst) :
    lookupSlotDataVal (t₀ ++ t₁) k = lookupSlotDataVal t₀ k := by
  obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp h
  have hfs : t₀.findSome? (fun p => if p.1 == k' then some p.2 else none) ≠ none := by
    induction t₀ with
    | nil => cases hm
    | cons p rest ih =>
      simp only [List.findSome?_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · cases hpk : (if p.1 == k' then some p.2 else none)
        · exact ih htl (List.mem_map.mpr ⟨(k', v), htl, rfl⟩)
        · simp
  dsimp only [lookupSlotDataVal]
  rw [List.findSome?_append]
  cases hval : t₀.findSome? (fun p => if p.1 == k' then some p.2 else none) with
  | none => exact absurd hval hfs
  | some _ => rfl

private theorem lookupSlotDataVal_zip_mid {l pfx mid suf : List (LLBCSharp.SlotKey × DataTy)}
    {vs : List DataVal} (hl : l = pfx ++ mid ++ suf) (hnd : l.Nodup) (hlen : vs.length = l.length) :
    ∀ k ∈ mid,
      lookupSlotDataVal (l.zip vs) k =
        lookupSlotDataVal (mid.zip ((vs.drop pfx.length).take mid.length)) k := by
  intro k hk
  obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hk
  have hl_len : pfx.length + mid.length ≤ l.length := by simp only [hl, List.length_append]; omega
  have hmid_nd : mid.Nodup := by
    rw [hl] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hvs_mid_len : ((vs.drop pfx.length).take mid.length).length = mid.length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  let v := ((vs.drop pfx.length).take mid.length)[i]'(by omega)
  have hv_mem_mid : (k, v) ∈ mid.zip ((vs.drop pfx.length).take mid.length) :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hvs_mid_len, hi], by simp [hik, v]⟩
  have hv_mem_l : (k, v) ∈ l.zip vs := List.mem_iff_getElem.mpr
    ⟨pfx.length + i, by rw [List.length_zip, hlen, Nat.min_self]; omega, by
      simp only [List.getElem_zip, Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · simp [hl, List.getElem_append_right (Nat.le_add_right _ _),
          List.getElem_append_left hi, hik]
      · simp [v, List.getElem_take, List.getElem_drop]⟩
  have heq1 := lookupSlotDataVal_of_mem_nodup (by rw [List.map_fst_zip (by simp [hvs_mid_len])]; exact hmid_nd) hv_mem_mid
  have heq2 := lookupSlotDataVal_of_mem_nodup (by rw [List.map_fst_zip (by omega)]; exact hnd) hv_mem_l
  exact heq2.trans heq1.symm

private theorem findSome?_eq_of_unique {α β : Type _} (f : α → Option β) :
    ∀ {xs : List α} {a : α} {b : β}, a ∈ xs → f a = some b →
      (∀ (i j : Nat) (x y : α), xs[i]? = some x → (f x).isSome → xs[j]? = some y → (f y).isSome → i = j) →
      xs.findSome? f = some b
  | x :: xs, a, b, hmem, hfa, huniq => by
    simp only [List.findSome?_cons]
    cases hfx : f x with
    | some w =>
      obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp hmem
      have hij := huniq 0 j x a rfl (by simp [hfx]) (by rw [← hja]; exact List.getElem?_eq_getElem hj) (by simp [hfa])
      subst hij; simp only [List.getElem_cons_zero] at hja; rw [← hja, hfx] at hfa; exact hfa
    | none =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [hfx] at hfa
      · exact findSome?_eq_of_unique f htl hfa fun i j u v hi hu hj hv =>
          Nat.succ.inj (huniq (i + 1) (j + 1) u v hi hu hj hv)

private theorem cancelProjOutTable_fst_sublist (A₀ A₁ : RegionAbs)
    (outTable₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    ((cancelProjOutTable A₀ A₁ outTable₁).map Prod.fst).Sublist A₀.projLoansData := by
  dsimp only [cancelProjOutTable, LLBCSharp.RegionAbs.projLoansData]
  induction A₀.projs with
  | nil => exact .slnil
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
    case projLoans σ τ R =>
      cases giveBackDataTy? R τ with
      | none => exact ih
      | some d =>
        cases A₁.projs.findSome? _ with
        | none => exact List.Sublist.cons _ ih
        | some hv => exact List.Sublist.cons_cons _ ih
    all_goals exact ih

private theorem cancelProjOutTable_lookup_canc {A₀ A₁ : RegionAbs}
    {outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {σ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty} {R₀ R₁ : List LLBCSharp.RegionVar} {d : DataTy}
    (hc₀ : LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs)
    (hc₁ : LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs)
    (hmatch : LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true)
    (hgb₀ : giveBackDataTy? R₀ τ₀ = some d)
    (hnd_in0 : A₀.projLoansData.Nodup)
    (huniqProjCancel : LLBCSharp.RegionAbs.uniqProjCancel A₀ A₁ = Bool.true) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable) (.symProj σ R₀, d) =
      lookupSlotDataVal outTable₁ (.symProj σ R₁, d) := by
  have hgb₁ : giveBackDataTy? R₁ τ₁ = some d := (giveBackDataTy?_eq_of_projMaskMatch hmatch).symm.trans hgb₀
  let f₁ : LLBCSharp.AbsProj → Option DataVal := fun
    | .projBorrows σ' τ' R' =>
      if (σ' == σ) && LLBCSharp.projMaskMatch τ₀ R₀ τ' R' then
        (giveBackDataTy? R' τ').map (fun dty' => lookupSlotDataVal outTable₁ (.symProj σ' R', dty'))
      else none
    | _ => none
  have hf₁ : f₁ (.projBorrows σ τ₁ R₁) = some (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) := by
    simp [f₁, hmatch, hgb₁]
  have hfind₁ : A₁.projs.findSome? f₁ = some (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) := by
    refine findSome?_eq_of_unique f₁ hc₁ hf₁ fun i j x y hi hx hj hy => ?_
    cases x with
    | projBorrows σx τx Rx =>
      dsimp only [f₁] at hx
      cases y with
      | projBorrows σy τy Ry =>
        dsimp only [f₁] at hy
        by_cases hij : i = j; · exact hij
        exfalso
        have hcx : σx = σ ∧ LLBCSharp.projMaskMatch τ₀ R₀ τx Rx = true := by
          split at hx
          · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
          · simp at hx
        have hcy : σy = σ ∧ LLBCSharp.projMaskMatch τ₀ R₀ τy Ry = true := by
          split at hy
          · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
          · simp at hy
        obtain ⟨rfl, hmx⟩ := hcx; obtain ⟨rfl, hmy⟩ := hcy
        exact (LLBCSharp.RegionAbs.uniqProjCancel_spec huniqProjCancel).2 i j _ _ _ _ _ hij hi hj
          τ₀ R₀ hc₀ ⟨hmx, hmy⟩
      | _ => simp [f₁] at hy
    | _ => simp [f₁] at hx
  have hmem_c : ((.symProj σ R₀, d), lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) ∈
      cancelProjOutTable A₀ A₁ outTable₁ := by
    dsimp only [cancelProjOutTable]
    refine List.mem_filterMap.mpr ⟨.projLoans σ τ₀ R₀, hc₀, ?_⟩
    simp only [hgb₀]
    change (match A₁.projs.findSome? f₁ with | some hv => some ((LLBCSharp.SlotKey.symProj σ R₀, d), hv) | none => none) = _
    rw [hfind₁]
  rw [List.append_assoc, lookupSlotDataVal_append_of_mem_fst _ _ (List.mem_map.mpr ⟨_, hmem_c, rfl⟩)]
  exact lookupSlotDataVal_of_mem_nodup ((cancelProjOutTable_fst_sublist A₀ A₁ outTable₁).nodup hnd_in0) hmem_c

private theorem mem_of_findSome?_eq_some {α β : Type _} {f : α → Option β} {b : β} :
    ∀ {xs : List α}, xs.findSome? f = some b → ∃ a ∈ xs, f a = some b
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some w => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, hfa⟩ := mem_of_findSome?_eq_some h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem cancelProjOutTable_lookup_uncanc {A₀ A₁ : RegionAbs}
    {outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {σ : LLBCSharp.SymId} {R₀ : List LLBCSharp.RegionVar} {d : DataTy}
    (hnoB₁ : ∀ τ₁ R₁, LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A₁.projs)
    (hout₁_sub : ∀ k ∈ outTable₁.map Prod.fst,
      (∃ ℓ d', k = (.loan ℓ, d')) ∨
      (∃ σ' τ' R' d', LLBCSharp.AbsProj.projBorrows σ' τ' R' ∈ A₁.projs ∧ k = (.symProj σ' R', d') ∧
        k ∈ A₁.projBorrowsData) ∨
      (∃ ℓ R' d', k = (.pending ℓ R', d'))) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable) (.symProj σ R₀, d) =
      lookupSlotDataVal inTable (.symProj σ R₀, d) := by
  rw [List.append_assoc, lookupSlotDataVal_append_of_forall_ne, lookupSlotDataVal_append_of_forall_ne]
  · intro p hp heq
    rcases hout₁_sub p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) with ⟨_, _, hk⟩ | ⟨_, τ', R', _, hb, hk, _⟩ | ⟨_, _, _, hk⟩
    · rw [hk] at heq; cases heq
    · rw [hk] at heq; cases heq; exact hnoB₁ _ _ hb
    · rw [hk] at heq; cases heq
  · intro p hp heq
    dsimp only [cancelProjOutTable] at hp
    obtain ⟨q, _, hfq⟩ := List.mem_filterMap.mp hp
    cases q with
    | projLoans σ' τ' R' =>
      dsimp only at hfq
      cases hgb : giveBackDataTy? R' τ' <;> simp only [hgb] at hfq
      · cases hfq
      · split at hfq
        · next dv hfs =>
          cases hfq; dsimp only at heq; cases heq
          obtain ⟨q₁, hq₁, hfq₁⟩ := mem_of_findSome?_eq_some hfs
          cases q₁ with
          | projBorrows σ₁ τ₁ R₁ =>
            dsimp only at hfq₁
            split at hfq₁
            · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hnoB₁ τ₁ R₁ (hc.1 ▸ hq₁)
            · cases hfq₁
          | _ => cases hfq₁
        · cases hfq
    | _ => cases hfq

private theorem map_lookupSlotDataVal_zip_mid {l pfx mid suf : List (LLBCSharp.SlotKey × DataTy)}
    {vs : List DataVal} (hl : l = pfx ++ mid ++ suf) (hnd : l.Nodup) (hlen : vs.length = l.length) :
    mid.map (lookupSlotDataVal (l.zip vs)) = (vs.drop pfx.length).take mid.length := by
  have hl_len : pfx.length + mid.length ≤ l.length := by simp only [hl, List.length_append]; omega
  have hmid_nd : mid.Nodup := by
    rw [hl] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hvs_len : ((vs.drop pfx.length).take mid.length).length = mid.length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  refine List.ext_getElem (by simp [hvs_len]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map]
  rw [lookupSlotDataVal_zip_mid hl hnd hlen _ (List.getElem_mem (by simpa using hi₁))]
  have hmem : (mid[i]'(by simpa using hi₁), ((vs.drop pfx.length).take mid.length)[i]'hi₂) ∈
      mid.zip ((vs.drop pfx.length).take mid.length) :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hvs_len]; simpa using hi₁, by simp [List.getElem_zip]⟩
  exact lookupSlotDataVal_of_mem_nodup (by rw [List.map_fst_zip (by simp [hvs_len])]; exact hmid_nd) hmem

private theorem list_perm_filterMap {α β : Type _} (f : α → Option β) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.filterMap f).Perm (ys.filterMap f)
  | _, _, .nil => .nil
  | x :: xs, _ :: ys, .cons _ h => by
    cases hx : f x <;> simp only [List.filterMap_cons, hx]
    · exact list_perm_filterMap f h
    · exact (list_perm_filterMap f h).cons _
  | x :: y :: xs, _, .swap _ _ _ => by
    cases hx : f x <;> cases hy : f y <;> simp only [List.filterMap_cons, hx, hy]
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | _, _, .trans h₁ h₂ => (list_perm_filterMap f h₁).trans (list_perm_filterMap f h₂)

private theorem filterMap_projLoansTyped?_eq_nil_of_borrows {canc : List (LLBCSharp.AbsProj × LLBCSharp.AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (canc.map Prod.snd).filterMap projLoansTyped? = [] := by
  induction canc with
  | nil => rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]
    simp only [List.filterMap_cons, projLoansTyped?]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem filterMap_projBorrowsTyped?_eq_nil_of_loans {canc : List (LLBCSharp.AbsProj × LLBCSharp.AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (canc.map Prod.fst).filterMap projBorrowsTyped? = [] := by
  induction canc with
  | nil => rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]
    simp only [List.filterMap_cons, projBorrowsTyped?]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem outTable_map_projBorrows {B : RegionAbs} {vs : List DataVal}
    (hnd : B.outSlotData.Nodup) (hlen : vs.length = B.allOutSlotData.length) :
    B.projBorrowsData.map (lookupSlotDataVal (B.allOutSlotData.zip vs)) =
      (vs.take B.numOutSlots).drop B.numBorrowsMut := by
  have hall : B.allOutSlotData = B.outSlotData ++ B.pendingProjBorrowsData := rfl
  have hout : B.outSlotData = B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      B.projBorrowsData := rfl
  have hlen_out : B.outSlotData.length = B.numOutSlots := rfl
  have hlen_bm : (B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numBorrowsMut := by
    dsimp only [LLBCSharp.RegionAbs.numBorrowsMut]; rw [List.length_map, LLBCSharp.RegionAbs.borrowsMutData_length]
  have hle_out : B.numOutSlots ≤ B.allOutSlotData.length := by
    rw [← hlen_out, hall]; simp
  have htake_len : (vs.take B.numOutSlots).length = B.numOutSlots := by
    rw [List.length_take, hlen, Nat.min_eq_left hle_out]
  have htake_eq : B.allOutSlotData.zip vs =
      B.outSlotData.zip (vs.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (vs.drop B.numOutSlots) := by
    calc B.allOutSlotData.zip vs
      _ = (B.outSlotData ++ B.pendingProjBorrowsData).zip (vs.take B.numOutSlots ++ vs.drop B.numOutSlots) := by
        rw [hall, List.take_append_drop]
      _ = B.outSlotData.zip (vs.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (vs.drop B.numOutSlots) :=
        List.zip_append (hlen_out.trans htake_len.symm)
  have hsub : B.projBorrowsData.map (lookupSlotDataVal (B.allOutSlotData.zip vs)) =
      B.projBorrowsData.map (lookupSlotDataVal (B.outSlotData.zip (vs.take B.numOutSlots))) := by
    refine List.map_congr_left fun k hk => ?_
    rw [htake_eq, lookupSlotDataVal_append_of_mem_fst]
    rw [List.map_fst_zip (by rw [hlen_out, htake_len]; exact Nat.le_refl _)]
    exact List.mem_append_right _ hk
  rw [hsub]
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.outSlotData) (pfx := B.borrowsMutData.map (fun (ℓ, τ) => (.loan ℓ, τ)))
    (mid := B.projBorrowsData) (suf := []) (vs := vs.take B.numOutSlots)
    (by simp [hout]) hnd (by rw [hlen_out, htake_len])
  rw [hlen_bm] at hmid
  have hle_m : B.projBorrowsData.length = B.numOutSlots - B.numBorrowsMut := by
    have hlen_c : B.outSlotData.length = B.numBorrowsMut + B.projBorrowsData.length :=
      (congrArg List.length hout).trans
        (List.length_append.trans (congrArg (· + B.projBorrowsData.length) hlen_bm))
    rw [← hlen_out, hlen_c]; omega
  rw [hmid, hle_m, List.take_of_length_le (by rw [List.length_drop, htake_len]; exact Nat.le_refl _)]

private theorem outTable_mem_fst_cases (B : RegionAbs) {vs : List DataVal} (k : LLBCSharp.SlotKey × DataTy)
    (hk : k ∈ (B.allOutSlotData.zip vs).map Prod.fst) :
    (∃ ℓ d', k = (.loan ℓ, d')) ∨
    (∃ σ' τ' R' d', LLBCSharp.AbsProj.projBorrows σ' τ' R' ∈ B.projs ∧ k = (.symProj σ' R', d') ∧
      k ∈ B.projBorrowsData) ∨
    (∃ ℓ R' d', k = (.pending ℓ R', d')) := by
  have hk' : k ∈ B.allOutSlotData := by
    obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp hk; exact (List.of_mem_zip hm).1
  simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append,
    List.mem_map] at hk'
  rcases hk' with (⟨⟨ℓ, d'⟩, _, h⟩ | hk_pb) | hk_ppb
  · exact .inl ⟨ℓ, d', h.symm⟩
  · obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp (show k ∈ B.projBorrowsData from hk_pb)
    cases p with
    | projBorrows σ' τ' R' =>
      dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?] at h
      cases hg : giveBackDataTy? R' τ' <;> simp only [hg, Option.map_none, Option.map_some] at h
      · cases h
      · cases h; exact .inr (.inl ⟨σ', τ', R', _, hp, rfl, hk_pb⟩)
    | _ => cases h
  · obtain ⟨p, _, h⟩ := List.mem_filterMap.mp (show k ∈ B.pendingProjBorrowsData from hk_ppb)
    cases p with
    | pendingProjBorrows ℓ τ' R' =>
      dsimp only [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at h
      cases hg : giveBackDataTy? R' τ' <;> simp only [hg, Option.map_none, Option.map_some] at h
      · cases h
      · cases h; exact .inr (.inr ⟨ℓ, R', _, rfl⟩)
    | _ => cases h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMut_merge_step_core {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} {allIns_A : List DataVal} {edgeChildTys' : AbsId → AbsId → List DataTy}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁,
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : LLBCSharp.RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup)
    (hnd_allIn : (A.allInSlotData edgeChildTys').Nodup)
    (hnd_out0_slots : A₀.outSlotData.Nodup) (hnd_out1_slots : A₁.outSlotData.Nodup)
    (hlen_in : allIns_A.length = (A.allInSlotData edgeChildTys').length) :
    let inTable := (A.allInSlotData edgeChildTys').zip allIns_A
    ∃ U_in₀ : IProp GF,
      (absProjMutInputs (GF := GF) γt S_sym A.projs ((allIns_A.drop A.numLoansMut).take A.projLoansData.length) ⊢
        U_in₀ ∗ absProjMutInputs γt S_sym A₁.projs
          ((A₁.projLoansData.map (lookupSlotDataVal inTable)))) ∧
      ∀ (outVals₁ : List DataVal), outVals₁.length = A₁.allOutSlotData.length →
        let outTable₁ := A₁.allOutSlotData.zip outVals₁
        ∃ U_out₁ : IProp GF,
          (U_in₀ ∗ absProjMutOutputs γt S_sym A₁.projs ((outVals₁.take A₁.numOutSlots).drop A₁.numBorrowsMut) ⊢
            absProjMutInputs γt S_sym A₀.projs
              ((A₀.projLoansData.map (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)))) ∗
            U_out₁) ∧
          ∀ (outVals₀ : List DataVal), outVals₀.length = A₀.allOutSlotData.length →
            let outTable₀ := A₀.allOutSlotData.zip outVals₀
            (absProjMutOutputs γt S_sym A₀.projs ((outVals₀.take A₀.numOutSlots).drop A₀.numBorrowsMut) ∗ U_out₁ ⊢
              absProjMutOutputs γt S_sym A.projs
                ((A.projBorrowsData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))))) := by
  intro inTable
  obtain ⟨canc, uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition_core hm
  let P := fun (x : (LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy) hv =>
    projMutAtom (GF := GF) γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv
  let u₀_in := uncanc₀.filterMap projLoansTyped?
  refine ⟨listZipSep P u₀_in (u₀_in.map fun x => lookupSlotDataVal inTable (projTypedSlot x)), ?_, ?_⟩
  · have hA_in : ((allIns_A.drop A.numLoansMut).take A.projLoansData.length) =
        A.projLoansData.map (lookupSlotDataVal inTable) := by
      have hlm : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = A.numLoansMut := by
        dsimp only [LLBCSharp.RegionAbs.numLoansMut]; rw [List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
      have hall : A.allInSlotData edgeChildTys' =
          (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))) ++ A.projLoansData ++
            (A.pendingProjLoansData ++ A.childOutSlotData edgeChildTys') := by
        simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.append_assoc]
      rw [← hlm, ← map_lookupSlotDataVal_zip_mid hall hnd_allIn hlen_in]
    have hp_inA : (A.projs.filterMap projLoansTyped?).Perm (u₀_in ++ uncanc₁.filterMap projLoansTyped?) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projLoansTyped? hpA
    have hp_in1 : (A₁.projs.filterMap projLoansTyped?).Perm (uncanc₁.filterMap projLoansTyped?) := by
      have h := list_perm_filterMap projLoansTyped? hp₁
      rw [List.filterMap_append, filterMap_projLoansTyped?_eq_nil_of_borrows hspec, List.nil_append] at h
      exact h
    rw [hA_in,
      absProjMutInputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projLoansData, ← filterMap_projLoansTyped?_map]),
      absProjMutInputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projLoansData, ← filterMap_projLoansTyped?_map])]
    dsimp only [LLBCSharp.RegionAbs.projLoansData]
    rw [← filterMap_projLoansTyped?_map A.projs, ← filterMap_projLoansTyped?_map A₁.projs]
    simp only [List.map_map, Function.comp_def]
    refine (listZipSep_map_perm P (fun x => lookupSlotDataVal inTable (projTypedSlot x)) hp_inA).trans ?_
    rw [List.map_append]
    refine (listZipSep_append P (by simp)).mp.trans (BI.sep_mono .rfl ?_)
    exact listZipSep_map_perm P (fun x => lookupSlotDataVal inTable (projTypedSlot x)) hp_in1.symm
  intro outVals₁ hlen_out1 outTable₁
  let u₁_out := uncanc₁.filterMap projBorrowsTyped?
  refine ⟨listZipSep P u₁_out (u₁_out.map fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)), ?_, ?_⟩
  · have hp_out1 : (A₁.projs.filterMap projBorrowsTyped?).Perm
        ((canc.map Prod.snd).filterMap projBorrowsTyped? ++ u₁_out) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projBorrowsTyped? hp₁
    have hp_in0 : (A₀.projs.filterMap projLoansTyped?).Perm
        ((canc.map Prod.fst).filterMap projLoansTyped? ++ u₀_in) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projLoansTyped? hp₀
    have h1_out : ((outVals₁.take A₁.numOutSlots).drop A₁.numBorrowsMut) =
        A₁.projBorrowsData.map (lookupSlotDataVal outTable₁) :=
      (outTable_map_projBorrows hnd_out1_slots hlen_out1).symm
    let fullTbl := cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable
    have htr :
        listZipSep P ((canc.map Prod.snd).filterMap projBorrowsTyped?)
          (((canc.map Prod.snd).filterMap projBorrowsTyped?).map fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)) ⊢
        listZipSep P ((canc.map Prod.fst).filterMap projLoansTyped?)
          (((canc.map Prod.fst).filterMap projLoansTyped?).map fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) := by
      have hsub₀ : ∀ c ∈ canc, c.1 ∈ A₀.projs := fun c hc =>
        hp₀.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      have hsub₁ : ∀ c ∈ canc, c.2 ∈ A₁.projs := fun c hc =>
        hp₁.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      clear hp₀ hp₁ hpA hp_out1 hp_in0
      induction canc with
      | nil => exact .rfl
      | cons c canc ih =>
        obtain ⟨σ, τ₀, R₀, τ₁, R₁, heq, hmatch, hnr⟩ := hspec c List.mem_cons_self
        have hc0 : LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs := by
          have := hsub₀ c List.mem_cons_self; rw [heq] at this; exact this
        have hc1 : LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs := by
          have := hsub₁ c List.mem_cons_self; rw [heq] at this; exact this
        have ih' := ih (fun d hd => hspec d (List.mem_cons_of_mem _ hd))
          (fun d hd => hsub₀ d (List.mem_cons_of_mem _ hd)) (fun d hd => hsub₁ d (List.mem_cons_of_mem _ hd))
        rw [List.map_cons, List.map_cons, heq]
        dsimp only [List.filterMap_cons, projBorrowsTyped?, projLoansTyped?]
        cases hgb₀ : giveBackDataTy? R₀ τ₀ with
        | none =>
          have hgb₁ : giveBackDataTy? R₁ τ₁ = none := by
            rw [← giveBackDataTy?_eq_of_projMaskMatch hmatch, hgb₀]
          rw [hgb₁]; exact ih'
        | some d =>
          have hgb₁ : giveBackDataTy? R₁ τ₁ = some d := by
            rw [← giveBackDataTy?_eq_of_projMaskMatch hmatch, hgb₀]
          rw [hgb₁]
          dsimp only [Option.map_some]
          rw [List.map_cons, List.map_cons]
          dsimp only [listZipSep, P, projTypedSlot]
          rw [cancelProjOutTable_lookup_canc (inTable := inTable) hc0 hc1 hmatch hgb₀ hnd_in0 huniqProjCancel]
          exact BI.sep_mono (absProjMutCancel hmatch hnr) ih'
    rw [h1_out,
      absProjMutOutputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projBorrowsData, ← filterMap_projBorrowsTyped?_map]),
      absProjMutInputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projLoansData, ← filterMap_projLoansTyped?_map])]
    dsimp only [LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.RegionAbs.projLoansData]
    rw [← filterMap_projBorrowsTyped?_map A₁.projs, ← filterMap_projLoansTyped?_map A₀.projs]
    simp only [List.map_map, Function.comp_def]
    have hsplit_out1 :
        listZipSep P (List.filterMap projBorrowsTyped? (List.map Prod.snd canc) ++ u₁_out)
          ((List.filterMap projBorrowsTyped? (List.map Prod.snd canc) ++ u₁_out).map
            (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x))) ⊢
        listZipSep P (List.filterMap projBorrowsTyped? (List.map Prod.snd canc))
          ((List.filterMap projBorrowsTyped? (List.map Prod.snd canc)).map
            (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x))) ∗
        listZipSep P u₁_out (u₁_out.map (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x))) := by
      rw [List.map_append]; exact (listZipSep_append P (by simp)).mp
    refine (BI.sep_mono .rfl ((listZipSep_map_perm P (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)) hp_out1).trans
      hsplit_out1)).trans ?_
    iintro ⟨Hu0, ⟨Hc1, Hu1⟩⟩
    isplitr [Hu1]
    · iapply (listZipSep_map_perm P (fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) hp_in0.symm)
      rw [List.map_append]
      iapply (listZipSep_append P (by simp)).mpr
      isplitl [Hc1]
      · iapply htr $$ Hc1
      · have hu0_congr : u₀_in.map (fun x => lookupSlotDataVal inTable (projTypedSlot x)) =
            u₀_in.map (fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) := by
          refine List.map_congr_left fun z hz => ?_
          obtain ⟨p, hpu, hfp⟩ := List.mem_filterMap.mp hz
          cases p with
          | projLoans σ τ R =>
            dsimp only [projLoansTyped?] at hfp
            cases hg : giveBackDataTy? R τ <;> simp [hg] at hfp
            rcases hfp with ⟨rfl, rfl⟩
            have hpA_mem : LLBCSharp.AbsProj.projLoans σ τ R ∈ A.projs :=
              hpA.symm.subset (List.mem_append_left _ hpu)
            have hp₀_mem : LLBCSharp.AbsProj.projLoans σ τ R ∈ A₀.projs :=
              hp₀.symm.subset (List.mem_append_right _ hpu)
            exact (cancelProjOutTable_lookup_uncanc
              (fun τ₁ R₁ hb₁ => (hnoUncancProj σ τ τ₁ R R₁ hp₀_mem hb₁).1 hpA_mem)
              (outTable_mem_fst_cases A₁)).symm
          | _ => cases hfp
        rw [← hu0_congr]; iexact Hu0
    · iexact Hu1
  intro outVals₀ hlen_out0 outTable₀
  · have hp_out0 : (A₀.projs.filterMap projBorrowsTyped?).Perm (uncanc₀.filterMap projBorrowsTyped?) := by
      have h := list_perm_filterMap projBorrowsTyped? hp₀
      rw [List.filterMap_append, filterMap_projBorrowsTyped?_eq_nil_of_loans hspec, List.nil_append] at h
      exact h
    have hp_outA : (A.projs.filterMap projBorrowsTyped?).Perm
        (uncanc₀.filterMap projBorrowsTyped? ++ u₁_out) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projBorrowsTyped? hpA
    have h0_out : ((outVals₀.take A₀.numOutSlots).drop A₀.numBorrowsMut) =
        A₀.projBorrowsData.map (lookupSlotDataVal outTable₀) :=
      (outTable_map_projBorrows hnd_out0_slots hlen_out0).symm
    let outTbl := outTable₀ ++ outTable₁
    rw [h0_out,
      absProjMutOutputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projBorrowsData, ← filterMap_projBorrowsTyped?_map]),
      absProjMutOutputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projBorrowsData, ← filterMap_projBorrowsTyped?_map])]
    dsimp only [LLBCSharp.RegionAbs.projBorrowsData]
    rw [← filterMap_projBorrowsTyped?_map A₀.projs, ← filterMap_projBorrowsTyped?_map A.projs]
    simp only [List.map_map, Function.comp_def]
    have hcon₀ : (A₀.projs.filterMap projBorrowsTyped?).map (fun x => lookupSlotDataVal outTable₀ (projTypedSlot x)) =
        (A₀.projs.filterMap projBorrowsTyped?).map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
      refine List.map_congr_left fun z hz => (lookupSlotDataVal_append_of_mem_fst _ _ ?_).symm
      have hz_mem : projTypedSlot z ∈ A₀.projBorrowsData := by
        dsimp only [LLBCSharp.RegionAbs.projBorrowsData]; rw [← filterMap_projBorrowsTyped?_map]; exact List.mem_map_of_mem hz
      have hmem_all : projTypedSlot z ∈ A₀.allOutSlotData :=
        List.mem_append_left _ (List.mem_append_right _ hz_mem)
      rw [List.map_fst_zip (by rw [hlen_out0]; exact Nat.le_refl _)]; exact hmem_all
    have hcon₁ : u₁_out.map (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)) =
        u₁_out.map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
      refine List.map_congr_left fun z hz => Eq.symm (lookupSlotDataVal_append_of_forall_ne _ _ _ ?_)
      have hz_mem : projTypedSlot z ∈ A₁.projBorrowsData := by
        dsimp only [LLBCSharp.RegionAbs.projBorrowsData]; rw [← filterMap_projBorrowsTyped?_map]
        have hp' := list_perm_filterMap projBorrowsTyped? hp₁.symm
        rw [List.filterMap_append] at hp'
        exact List.mem_map_of_mem (hp'.subset (List.mem_append_right _ hz))
      intro q hq heq
      rcases outTable_mem_fst_cases A₀ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) with
        ⟨_, _, hk⟩ | ⟨σ', τ', R', d', _, _, hpb₀⟩ | ⟨_, _, _, hk⟩
      · rw [hk] at heq; cases heq
      · exact hdisjProjBorrows q.1 hpb₀ (projTypedSlot z) hz_mem (congrArg Prod.fst heq)
      · rw [hk] at heq; cases heq
    rw [hcon₀, hcon₁]
    refine (BI.sep_mono (listZipSep_map_perm P (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) hp_out0) .rfl).trans ?_
    refine (listZipSep_append P (by simp)).mpr.trans ?_
    rw [← List.map_append]
    exact listZipSep_map_perm P (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) hp_outA.symm

private def valBorrowShrResLoans : LLBCSharp.Val → List LLBCSharp.Loan
  | .borrowShr ℓ _ | .borrowRes ℓ _ => [ℓ]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valBorrowShrResLoans v
  | .pair v₀ v₁ => valBorrowShrResLoans v₀ ++ valBorrowShrResLoans v₁

private theorem mem_valBorrowShrResLoans_iff (ℓ : LLBCSharp.Loan) (v : LLBCSharp.Val) :
    ℓ ∈ valBorrowShrResLoans v ↔ v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp [valBorrowShrResLoans, LLBCSharp.Val.containsBorrowShrRes, beq_iff_eq]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [valBorrowShrResLoans, LLBCSharp.Val.containsBorrowShrRes]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simpa [valBorrowShrResLoans, LLBCSharp.Val.containsBorrowShrRes] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [valBorrowShrResLoans, LLBCSharp.Val.containsBorrowShrRes, Bool.or_eq_true, ih₀, ih₁]

theorem MergeAbs.containsBorrowShrRes_left {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h : A₀.containsBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true] at h ⊢
    exact .inl h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    apply ih
    simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsBorrowShrRes, Bool.or_false] at h ⊢
    exact h
  | @sharedCancel A₀ A₁ A ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    exact ih h
  | projCancel _ _ _ _ _ ih => exact ih h

theorem MergeAbs.containsTopBorrowShrRes_left {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h : A₀.containsTopBorrowShrRes ℓ = Bool.true) :
    A.containsTopBorrowShrRes ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, List.any_append, Bool.or_eq_true] at h ⊢
    exact .inl h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    apply ih
    simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hvals₀, List.any_append, List.any_cons,
      List.any_nil, LLBCSharp.Val.containsTopBorrowShrRes, Bool.or_false] at h ⊢
    exact h
  | @sharedCancel A₀ A₁ A ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    exact ih h
  | projCancel _ _ _ _ _ ih => exact ih h

theorem MergeAbs.containsLoanShr_of_left_or_right {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h : A₀.containsLoanShr ℓ = Bool.true ∨ A₁.containsLoanShr ℓ = Bool.true) :
    A.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true]
    exact h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    apply ih
    rcases h with h0 | h1
    · left; simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using h0
    · right; simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₁, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using h1
  | @sharedCancel A₀ A₁ A ℓ_c τ v pre₁ suf₁ _ hvals₁ _ ih =>
    apply ih
    rcases h with h0 | h1
    · exact Or.inl h0
    · right; simpa only [LLBCSharp.RegionAbs.containsLoanShr, hvals₁, List.any_append, List.any_cons,
        List.any_nil, LLBCSharp.Val.containsLoanShr, Bool.or_false] using h1
  | projCancel _ _ _ _ _ ih => exact ih h

theorem MergeAbs.containsBorrowShrRes_imp {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) :
    A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true := by
  simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true] at h ⊢
  obtain ⟨v, hv, hbv⟩ := h
  rcases hm.vals_subset hv with h₀ | h₁
  · exact .inl ⟨v, h₀, hbv⟩
  · exact .inr ⟨v, h₁, hbv⟩

theorem MergeAbs.containsTopBorrowShrRes_imp {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : LLBCSharp.Loan}
    (h : A.containsTopBorrowShrRes ℓ = Bool.true) :
    A₀.containsTopBorrowShrRes ℓ = Bool.true ∨ A₁.containsTopBorrowShrRes ℓ = Bool.true := by
  simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, List.any_eq_true] at h ⊢
  obtain ⟨v, hv, hbv⟩ := h
  rcases hm.vals_subset hv with h₀ | h₁
  · exact .inl ⟨v, h₀, hbv⟩
  · exact .inr ⟨v, h₁, hbv⟩

private def mergeLoans (ls₀ ls₁ : List LLBCSharp.Loan) : List LLBCSharp.Loan :=
  ls₀ ++ ls₁.filter (fun ℓ => !(ls₀.contains ℓ))

private theorem mergeLoans_nodup {ls₀ ls₁ : List LLBCSharp.Loan}
    (hn₀ : ls₀.Nodup) (hn₁ : ls₁.Nodup) : (mergeLoans ls₀ ls₁).Nodup := by
  refine List.nodup_append.mpr ⟨hn₀, hn₁.filter _, fun a ha b hb heq => ?_⟩
  subst heq
  have hb' := (List.mem_filter.mp hb).2
  simp [ha] at hb'

private theorem mem_mergeLoans {ls₀ ls₁ : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan} :
    ℓ ∈ mergeLoans ls₀ ls₁ ↔ ℓ ∈ ls₀ ∨ ℓ ∈ ls₁ := by
  simp only [mergeLoans, List.mem_append, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · by_cases hm : ℓ ∈ ls₀
      · exact .inl hm
      · exact .inr ⟨h, by simp [hm]⟩

private theorem shrTokBag_merge_local {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {f₀ f₁ : FracMap} {ls₀ ls₁ : List LLBCSharp.Loan}
    (hn₀ : ls₀.Nodup) (hn₁ : ls₁.Nodup)
    (hcov₀ : ∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls₀)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁) :
    (shrTokBag (GF := GF) γt L S f₀ ls₀ ∗ shrTokBag γt L S f₁ ls₁) ⊢
      shrTokBag γt L S (FracMap.add f₀ f₁) (mergeLoans ls₀ ls₁) := by
  have hnd := mergeLoans_nodup hn₀ hn₁
  have hr₀ := (shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f₀) hn₀ hnd hcov₀
    fun ℓ h => mem_mergeLoans.mpr (.inl (hcov₀ ℓ h))).mp
  have hr₁ := (shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f₁) hn₁ hnd hcov₁
    fun ℓ h => mem_mergeLoans.mpr (.inr (hcov₁ ℓ h))).mp
  exact (BI.sep_mono hr₀ hr₁).trans (shrTokBag_add γt L S f₀ f₁ (mergeLoans ls₀ ls₁)).mpr

private theorem allIn_take_loansMut_eq (edgeChildTys : AbsId → AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData edgeChildTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData edgeChildTys).length) :
    allIns.take B.numLoansMut =
      (regionAbsLoanMutTys B).map (fun p => lookupSlotDataVal ((B.allInSlotData edgeChildTys).zip allIns)
        (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
  have hall : B.allInSlotData edgeChildTys = B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      (B.projLoansData ++ B.pendingProjLoansData ++ B.childOutSlotData edgeChildTys) := by
    simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.append_assoc]
  have hlen_lm : (B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numLoansMut := by
    dsimp only [LLBCSharp.RegionAbs.numLoansMut]; rw [List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
  have hmid := map_lookupSlotDataVal_zip_mid (pfx := [])
    (mid := B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)))
    (suf := B.projLoansData ++ B.pendingProjLoansData ++ B.childOutSlotData edgeChildTys)
    (vs := allIns) (by simpa using hall) hnd hlen
  simp only [List.length_nil, List.drop_zero, hlen_lm] at hmid
  rw [← hmid, loansMutData_eq_map, List.map_map, List.map_map]
  rfl

private theorem allOut_take_borrowsMut_eq (B : RegionAbs) {outVals : List DataVal}
    (hnd : B.outSlotData.Nodup) (hlen : outVals.length = B.allOutSlotData.length) :
    outVals.take B.numBorrowsMut =
      (regionAbsBorrowMutTys B).map (fun p => lookupSlotDataVal (B.allOutSlotData.zip outVals)
        (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
  have hall : B.allOutSlotData = B.outSlotData ++ B.pendingProjBorrowsData := rfl
  have hout : B.outSlotData = B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      B.projBorrowsData := rfl
  have hlen_out : B.outSlotData.length = B.numOutSlots := rfl
  have hlen_bm : (B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numBorrowsMut := by
    dsimp only [LLBCSharp.RegionAbs.numBorrowsMut]; rw [List.length_map, LLBCSharp.RegionAbs.borrowsMutData_length]
  have hle_out : B.numOutSlots ≤ B.allOutSlotData.length := by rw [← hlen_out, hall]; simp
  have htake_len : (outVals.take B.numOutSlots).length = B.numOutSlots := by
    rw [List.length_take, hlen, Nat.min_eq_left hle_out]
  have htake_eq : B.allOutSlotData.zip outVals =
      B.outSlotData.zip (outVals.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (outVals.drop B.numOutSlots) := by
    calc B.allOutSlotData.zip outVals
      _ = (B.outSlotData ++ B.pendingProjBorrowsData).zip (outVals.take B.numOutSlots ++ outVals.drop B.numOutSlots) := by
        rw [hall, List.take_append_drop]
      _ = B.outSlotData.zip (outVals.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (outVals.drop B.numOutSlots) :=
        List.zip_append (hlen_out.trans htake_len.symm)
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.outSlotData) (pfx := [])
    (mid := B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)))
    (suf := B.projBorrowsData) (vs := outVals.take B.numOutSlots) (by simp [hout]) hnd
    (by rw [hlen_out, htake_len])
  simp only [List.length_nil, List.drop_zero, hlen_bm] at hmid
  have hle_bm : B.numBorrowsMut ≤ B.numOutSlots := by
    have hlen_c : B.outSlotData.length = B.numBorrowsMut + B.projBorrowsData.length :=
      (congrArg List.length hout).trans (List.length_append.trans (congrArg (· + B.projBorrowsData.length) hlen_bm))
    rw [← hlen_out, hlen_c]; omega
  rw [List.take_take, Nat.min_eq_left hle_bm] at hmid
  rw [← hmid, borrowsMutData_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  dsimp only [Function.comp_def]
  rw [htake_eq, lookupSlotDataVal_append_of_mem_fst]
  rw [List.map_fst_zip (by rw [hlen_out, htake_len]; exact Nat.le_refl _)]
  rw [hout]; exact List.mem_append_left _ (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
    rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)

private theorem allOut_drop_outSlots_eq (B : RegionAbs) {outVals : List DataVal}
    (hnd : B.allOutSlotData.Nodup) (hlen : outVals.length = B.allOutSlotData.length) :
    outVals.drop B.numOutSlots = B.pendingProjBorrowsData.map (lookupSlotDataVal (B.allOutSlotData.zip outVals)) := by
  have hall : B.allOutSlotData = B.outSlotData ++ B.pendingProjBorrowsData := rfl
  have hlen_out : B.outSlotData.length = B.numOutSlots := rfl
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allOutSlotData) (pfx := B.outSlotData)
    (mid := B.pendingProjBorrowsData) (suf := []) (vs := outVals) (by simp [hall]) hnd hlen
  have hlen_p : B.pendingProjBorrowsData.length = outVals.length - B.numOutSlots := by
    rw [hlen, hall, List.length_append, hlen_out]; omega
  rw [hlen_out] at hmid
  rw [hmid, hlen_p, List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]

private theorem regionAbsBorrowMutTys_containsBorrowMut {B : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsBorrowMutTys B) : B.containsBorrowMut p.1 = Bool.true := by
  have hval : ∀ w : LLBCSharp.Val, ∀ q ∈ activeBorrowMutTys w, w.containsBorrowMut q.1 = Bool.true := by
    intro w q hq; induction w <;> simp only [activeBorrowMutTys, List.mem_nil_iff, List.mem_singleton,
      List.mem_append] at hq
    all_goals first | contradiction | subst hq; simp [LLBCSharp.Val.containsBorrowMut] |
      rcases hq with h | h <;> simp [LLBCSharp.Val.containsBorrowMut, *] |
      simp [LLBCSharp.Val.containsBorrowMut, *]
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  obtain ⟨w, hw, hq⟩ := hp
  exact List.any_eq_true.mpr ⟨w, hw, hval w p hq⟩

private theorem allIn_drop_loansMut_take_projLoans (edgeChildTys : AbsId → AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData edgeChildTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData edgeChildTys).length) :
    (allIns.drop B.numLoansMut).take B.projLoansData.length =
      B.projLoansData.map (lookupSlotDataVal ((B.allInSlotData edgeChildTys).zip allIns)) := by
  have hall : B.allInSlotData edgeChildTys = B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      B.projLoansData ++ (B.pendingProjLoansData ++ B.childOutSlotData edgeChildTys) := by
    simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.append_assoc]
  have hlen_lm : (B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numLoansMut := by
    dsimp only [LLBCSharp.RegionAbs.numLoansMut]; rw [List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allInSlotData edgeChildTys)
    (pfx := B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)))
    (mid := B.projLoansData) (suf := B.pendingProjLoansData ++ B.childOutSlotData edgeChildTys)
    (vs := allIns) hall hnd hlen
  rw [hlen_lm] at hmid; exact hmid.symm

private theorem allIn_drop_numInSlots_take_pending (edgeChildTys : AbsId → AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData edgeChildTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData edgeChildTys).length) :
    (allIns.drop B.numInSlots).take B.pendingProjLoansData.length =
      B.pendingProjLoansData.map (lookupSlotDataVal ((B.allInSlotData edgeChildTys).zip allIns)) := by
  have hall : B.allInSlotData edgeChildTys = B.inSlotData ++ B.pendingProjLoansData ++ B.childOutSlotData edgeChildTys := by
    simp [LLBCSharp.RegionAbs.allInSlotData, List.append_assoc]
  have hlen_in : B.inSlotData.length = B.numInSlots := rfl
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allInSlotData edgeChildTys) (pfx := B.inSlotData)
    (mid := B.pendingProjLoansData) (suf := B.childOutSlotData edgeChildTys)
    (vs := allIns) hall hnd hlen
  rw [hlen_in] at hmid; exact hmid.symm

private theorem allIn_drop_childOut (edgeChildTys : AbsId → AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData edgeChildTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData edgeChildTys).length) :
    allIns.drop (B.numInSlots + B.pendingProjLoansData.length) =
      (B.childOutSlotData edgeChildTys).map (lookupSlotDataVal ((B.allInSlotData edgeChildTys).zip allIns)) := by
  have hall : B.allInSlotData edgeChildTys = (B.inSlotData ++ B.pendingProjLoansData) ++ B.childOutSlotData edgeChildTys := by
    simp [LLBCSharp.RegionAbs.allInSlotData]
  have hlen_in : B.inSlotData.length = B.numInSlots := rfl
  have hlen_pre : (B.inSlotData ++ B.pendingProjLoansData).length = B.numInSlots + B.pendingProjLoansData.length := by
    rw [List.length_append, hlen_in]
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allInSlotData edgeChildTys)
    (pfx := B.inSlotData ++ B.pendingProjLoansData) (mid := B.childOutSlotData edgeChildTys)
    (suf := []) (vs := allIns) (by simpa using hall) hnd hlen
  have hlen_c : (B.childOutSlotData edgeChildTys).length = allIns.length - (B.numInSlots + B.pendingProjLoansData.length) := by
    rw [hlen, hall, List.length_append, hlen_pre]; omega
  rw [hlen_pre] at hmid
  rw [hmid, hlen_c, List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]

private theorem absChildOutShrInputs_append (ctx : NestedResCtx GF) (consId : AbsId) (ws₀ ws₁ : List AbsId) :
    absChildOutShrInputs ctx consId (ws₀ ++ ws₁) ⊣⊢
      absChildOutShrInputs ctx consId ws₀ ∗ absChildOutShrInputs ctx consId ws₁ := by
  induction ws₀ with
  | nil => exact BI.emp_sep.symm
  | cons w ws₀ ih =>
    dsimp only [List.cons_append, absChildOutShrInputs]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem absChildOutInputs_append (ctx : NestedResCtx GF) (consId : AbsId) :
    ∀ {ws₀ ws₁ : List AbsId} {v₀ v₁ : List DataVal},
      v₀.length = (ws₀.flatMap (fun pid => (ctx.edgeChildTys pid consId).mapIdx fun i t => (LLBCSharp.SlotKey.childOut pid consId i, t))).length →
      absChildOutInputs ctx consId (ws₀ ++ ws₁) (v₀ ++ v₁) ⊣⊢
        absChildOutInputs ctx consId ws₀ v₀ ∗ absChildOutInputs ctx consId ws₁ v₁
  | [], _, v₀, v₁, h => by
    have hnil : v₀ = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using h)
    subst hnil; exact BI.emp_sep.symm
  | w :: ws₀, ws₁, v₀, v₁, h => by
    have hlen_flat : ((w :: ws₀).flatMap (fun pid => (ctx.edgeChildTys pid consId).mapIdx fun i t => (LLBCSharp.SlotKey.childOut pid consId i, t))).length =
        (ctx.edgeChildTys w consId).length + (ws₀.flatMap (fun pid => (ctx.edgeChildTys pid consId).mapIdx fun i t => (LLBCSharp.SlotKey.childOut pid consId i, t))).length := by
      simp [List.length_append, List.length_mapIdx]
    have hle : (ctx.edgeChildTys w consId).length ≤ v₀.length := by rw [h, hlen_flat]; exact Nat.le_add_right _ _
    have hle' : (ctx.edgeChildTys w consId).length ≤ (v₀ ++ v₁).length := by rw [List.length_append]; omega
    have hlen_drop : (v₀.drop (ctx.edgeChildTys w consId).length).length =
        (ws₀.flatMap (fun pid => (ctx.edgeChildTys pid consId).mapIdx fun i t => (LLBCSharp.SlotKey.childOut pid consId i, t))).length := by
      rw [List.length_drop, h, hlen_flat]; omega
    have ih := absChildOutInputs_append ctx consId (ws₀ := ws₀) (ws₁ := ws₁)
      (v₀ := v₀.drop (ctx.edgeChildTys w consId).length) (v₁ := v₁) hlen_drop
    dsimp only [List.cons_append, absChildOutInputs]
    simp only [hle, hle', ↓reduceIte, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_append (ctx : NestedResCtx GF) (prodId : AbsId) (cs₀ cs₁ : List AbsId) :
    absChildOutShrOutputs ctx prodId (cs₀ ++ cs₁) ⊣⊢
      absChildOutShrOutputs ctx prodId cs₀ ∗ absChildOutShrOutputs ctx prodId cs₁ := by
  induction cs₀ with
  | nil => exact BI.emp_sep.symm
  | cons c cs₀ ih =>
    dsimp only [List.cons_append, absChildOutShrOutputs]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_append (ctx : NestedResCtx GF) (prodId : AbsId) :
    ∀ {cs₀ cs₁ : List AbsId} {v₀ v₁ : List DataVal},
      v₀.length = (cs₀.flatMap (ctx.edgeChildTys prodId)).length →
      absChildOutOutputs ctx prodId (cs₀ ++ cs₁) (v₀ ++ v₁) ⊣⊢
        absChildOutOutputs ctx prodId cs₀ v₀ ∗ absChildOutOutputs ctx prodId cs₁ v₁
  | [], _, v₀, v₁, h => by
    have hnil : v₀ = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using h)
    subst hnil; exact BI.emp_sep.symm
  | c :: cs₀, cs₁, v₀, v₁, h => by
    have hlen_flat : ((c :: cs₀).flatMap (ctx.edgeChildTys prodId)).length =
        (ctx.edgeChildTys prodId c).length + (cs₀.flatMap (ctx.edgeChildTys prodId)).length := by
      simp [List.flatMap_cons, List.length_append]
    have hle : (ctx.edgeChildTys prodId c).length ≤ v₀.length := by rw [h, hlen_flat]; exact Nat.le_add_right _ _
    have hle' : (ctx.edgeChildTys prodId c).length ≤ (v₀ ++ v₁).length := by rw [List.length_append]; omega
    have hlen_drop : (v₀.drop (ctx.edgeChildTys prodId c).length).length =
        (cs₀.flatMap (ctx.edgeChildTys prodId)).length := by
      rw [List.length_drop, h, hlen_flat]; omega
    have ih := absChildOutOutputs_append ctx prodId (cs₀ := cs₀) (cs₁ := cs₁)
      (v₀ := v₀.drop (ctx.edgeChildTys prodId c).length) (v₁ := v₁) hlen_drop
    dsimp only [List.cons_append, absChildOutOutputs]
    simp only [hle, hle', ↓reduceIte, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem map_flatMap_eq {α β γ : Type _} (g : β → γ) (f : α → List β) (l : List α) :
    (l.flatMap f).map g = l.flatMap (fun x => (f x).map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, ih]

private theorem map_mapIdx_eq {α β γ : Type _} (g : β → γ) (f : Nat → α → β) (l : List α) :
    (l.mapIdx f).map g = l.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_congr_edge {c₀ c₁ : NestedResCtx GF} {p₀ p₁ : AbsId}
    {cs : List AbsId}
    (h : ∀ c ∈ cs, c₀.remAbsShr p₀ c ⊢ c₁.remAbsShr p₁ c) :
    absChildOutShrOutputs c₀ p₀ cs ⊢ absChildOutShrOutputs c₁ p₁ cs := by
  induction cs with
  | nil => exact .rfl
  | cons c cs ih =>
    dsimp only [absChildOutShrOutputs]
    exact BI.sep_mono (h c List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_congr_edge {c₀ c₁ : NestedResCtx GF} {p₀ p₁ : AbsId} :
    ∀ {cs : List AbsId} {vs : List DataVal},
      (∀ c ∈ cs, c₀.edgeChildTys p₀ c = c₁.edgeChildTys p₁ c ∧
        (∀ outs, c₀.remAbs p₀ c outs ⊢ c₁.remAbs p₁ c outs)) →
      absChildOutOutputs c₀ p₀ cs vs ⊢ absChildOutOutputs c₁ p₁ cs vs
  | [], [], _ => .rfl
  | [], _ :: _, _ => .rfl
  | c :: cs, vs, h => by
    have ⟨ht, hr⟩ := h c List.mem_cons_self
    dsimp only [absChildOutOutputs]
    rw [ht]
    split
    · exact BI.sep_mono (hr _) (absChildOutOutputs_congr_edge fun d hd => h d (List.mem_cons_of_mem _ hd))
    · exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_congr_edge {c₀ c₁ : NestedResCtx GF} {k₀ k₁ : AbsId}
    {ws : List AbsId}
    (h : ∀ p ∈ ws, c₀.remAbsShr p k₀ ⊢ c₁.remAbsShr p k₁) :
    absChildOutShrInputs c₀ k₀ ws ⊢ absChildOutShrInputs c₁ k₁ ws := by
  induction ws with
  | nil => exact .rfl
  | cons w ws ih =>
    dsimp only [absChildOutShrInputs]
    exact BI.sep_mono (h w List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_congr_edge {c₀ c₁ : NestedResCtx GF} {k₀ k₁ : AbsId} :
    ∀ {ws : List AbsId} {vs : List DataVal},
      (∀ p ∈ ws, c₀.edgeChildTys p k₀ = c₁.edgeChildTys p k₁ ∧
        (∀ outs, c₀.remAbs p k₀ outs ⊢ c₁.remAbs p k₁ outs)) →
      absChildOutInputs c₀ k₀ ws vs ⊢ absChildOutInputs c₁ k₁ ws vs
  | [], [], _ => .rfl
  | [], _ :: _, _ => .rfl
  | w :: ws, vs, h => by
    have ⟨ht, hr⟩ := h w List.mem_cons_self
    dsimp only [absChildOutInputs]
    rw [ht]
    split
    · exact BI.sep_mono (hr _) (absChildOutInputs_congr_edge fun d hd => h d (List.mem_cons_of_mem _ hd))
    · exact .rfl

private theorem edgeSliceAux_congr_edge {e₀ e₁ : AbsId → AbsId → List DataTy} {p₀ p₁ consId : AbsId} :
    ∀ {cs : List AbsId} {vs : List DataVal},
      (∀ c ∈ cs, e₀ p₀ c = e₁ p₁ c) →
      edgeSliceAux e₀ p₀ consId cs vs = edgeSliceAux e₁ p₁ consId cs vs
  | [], _, _ => rfl
  | c :: cs, vs, h => by
    dsimp only [edgeSliceAux]
    rw [h c List.mem_cons_self]
    split
    · rfl
    · exact edgeSliceAux_congr_edge fun d hd => h d (List.mem_cons_of_mem _ hd)

private theorem edgeSliceAux_append_left {e' e : AbsId → AbsId → List DataTy}
    {p' p consId : AbsId} :
    ∀ {cs₀ cs₁ : List AbsId} {v₀ v₁ : List DataVal},
      (∀ c ∈ cs₀, e' p' c = e p c) →
      consId ∈ cs₀ →
      v₀.length = (cs₀.flatMap (e p)).length →
      edgeSliceAux e' p' consId (cs₀ ++ cs₁) (v₀ ++ v₁) = edgeSliceAux e p consId cs₀ v₀
  | [], _, _, _, _, hc, _ => absurd hc (List.not_mem_nil)
  | c :: cs₀, cs₁, v₀, v₁, he, hc, hlen => by
    have hlen_flat : ((c :: cs₀).flatMap (e p)).length = (e p c).length + (cs₀.flatMap (e p)).length := by
      simp [List.flatMap_cons, List.length_append]
    have hle : (e p c).length ≤ v₀.length := by rw [hlen, hlen_flat]; exact Nat.le_add_right _ _
    dsimp only [List.cons_append, edgeSliceAux]
    rw [he c List.mem_cons_self]
    by_cases hcc : c = consId
    · subst hcc; simp only [beq_self_eq_true, ↓reduceIte, List.take_append_of_le_length hle]
    · have hne : (c == consId) = Bool.false := beq_false_of_ne hcc
      have hmem : consId ∈ cs₀ := (List.mem_cons.mp hc).elim (fun h => absurd h.symm hcc) id
      have hlen_drop : (v₀.drop (e p c).length).length = (cs₀.flatMap (e p)).length := by
        rw [List.length_drop, hlen, hlen_flat]; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.drop_append_of_le_length hle]
      exact edgeSliceAux_append_left (fun d hd => he d (List.mem_cons_of_mem _ hd)) hmem hlen_drop

private theorem edgeSliceAux_append_right {e' e : AbsId → AbsId → List DataTy}
    {p' p consId : AbsId} :
    ∀ {cs₀ cs₁ : List AbsId} {v₀ v₁ : List DataVal},
      (∀ c ∈ cs₀, e' p' c = e p c) →
      consId ∉ cs₀ →
      v₀.length = (cs₀.flatMap (e p)).length →
      edgeSliceAux e' p' consId (cs₀ ++ cs₁) (v₀ ++ v₁) = edgeSliceAux e' p' consId cs₁ v₁
  | [], cs₁, v₀, v₁, _, _, hlen => by
    have hnil : v₀ = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hlen)
    subst hnil; rfl
  | c :: cs₀, cs₁, v₀, v₁, he, hnot, hlen => by
    have hcc : c ≠ consId := fun h => hnot (h ▸ List.mem_cons_self)
    have hne : (c == consId) = Bool.false := beq_false_of_ne hcc
    have hlen_flat : ((c :: cs₀).flatMap (e p)).length = (e p c).length + (cs₀.flatMap (e p)).length := by
      simp [List.flatMap_cons, List.length_append]
    have hle : (e p c).length ≤ v₀.length := by rw [hlen, hlen_flat]; exact Nat.le_add_right _ _
    have hlen_drop : (v₀.drop (e p c).length).length = (cs₀.flatMap (e p)).length := by
      rw [List.length_drop, hlen, hlen_flat]; omega
    dsimp only [List.cons_append, edgeSliceAux]
    rw [he c List.mem_cons_self]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.drop_append_of_le_length hle]
    exact edgeSliceAux_append_right (fun d hd => he d (List.mem_cons_of_mem _ hd))
      (fun h => hnot (List.mem_cons_of_mem _ h)) hlen_drop

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraOutsEval_merge_append {ctx : NestedResCtx GF} {A₀ A₁ A : RegionAbs}
    {extraOuts₀ extraOuts₁ : List (AbsId × (List DataVal → IProp GF))}
    {childVals₀ childVals₁ : List DataVal}
    (hnoBoth_cons : ∀ c ∈ ctx.consumers A₀.absId, c ∉ ctx.consumers A₁.absId)
    (he0_nil : ∀ c ∈ ctx.consumers A₁.absId, ctx.edgeChildTys A₀.absId c = [])
    (he1_nil : ∀ c ∈ ctx.consumers A₀.absId, ctx.edgeChildTys A₁.absId c = [])
    (hout₀ : ∀ p ∈ extraOuts₀, p.1 ∈ ctx.consumers A₀.absId)
    (hout₁ : ∀ p ∈ extraOuts₁, p.1 ∈ ctx.consumers A₁.absId)
    (hlen₀ : childVals₀.length = (ctx.childTys A₀.absId).length) :
    extraOutsEval (GF := GF) (mergeWaitsCtx ctx A₀ A₁ A) A.absId (extraOuts₀ ++ extraOuts₁) (childVals₀ ++ childVals₁) ⊣⊢
      extraOutsEval ctx A₀.absId extraOuts₀ childVals₀ ∗
      extraOutsEval ctx A₁.absId extraOuts₁ childVals₁ := by
  let ctx' := mergeWaitsCtx ctx A₀ A₁ A
  have hconsA : ctx'.consumers A.absId = ctx.consumers A₀.absId ++ ctx.consumers A₁.absId := by
    dsimp only [ctx', mergeWaitsCtx]; simp
  have he0_eq : ∀ c ∈ ctx.consumers A₀.absId, ctx'.edgeChildTys A.absId c = ctx.edgeChildTys A₀.absId c := fun c hc => by
    dsimp only [ctx', mergeWaitsCtx]; simp [he1_nil c hc]
  have he1_eq : ∀ c ∈ ctx.consumers A₁.absId, ctx'.edgeChildTys A.absId c = ctx.edgeChildTys A₁.absId c := fun c hc => by
    dsimp only [ctx', mergeWaitsCtx]; simp [he0_nil c hc]
  have hleft : extraOutsEval ctx' A.absId extraOuts₀ (childVals₀ ++ childVals₁) =
      extraOutsEval ctx A₀.absId extraOuts₀ childVals₀ := by
    induction extraOuts₀ with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq => hout₀ q (List.mem_cons_of_mem _ hq))
      dsimp only [extraOutsEval, List.foldr_cons]
      have hslice : edgeSliceOf ctx' A.absId p.1 (childVals₀ ++ childVals₁) =
          edgeSliceOf ctx A₀.absId p.1 childVals₀ := by
        dsimp only [edgeSliceOf]
        rw [hconsA]
        exact edgeSliceAux_append_left he0_eq (hout₀ p List.mem_cons_self) hlen₀
      change iprop(p.2 (edgeSliceOf ctx' A.absId p.1 (childVals₀ ++ childVals₁)) ∗
          extraOutsEval ctx' A.absId ps (childVals₀ ++ childVals₁)) =
        iprop(p.2 (edgeSliceOf ctx A₀.absId p.1 childVals₀) ∗ extraOutsEval ctx A₀.absId ps childVals₀)
      rw [hslice, ih']
  have hright : extraOutsEval ctx' A.absId extraOuts₁ (childVals₀ ++ childVals₁) =
      extraOutsEval ctx A₁.absId extraOuts₁ childVals₁ := by
    induction extraOuts₁ with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih (fun q hq => hout₁ q (List.mem_cons_of_mem _ hq))
      dsimp only [extraOutsEval, List.foldr_cons]
      have hslice : edgeSliceOf ctx' A.absId p.1 (childVals₀ ++ childVals₁) =
          edgeSliceOf ctx A₁.absId p.1 childVals₁ := by
        dsimp only [edgeSliceOf]
        rw [hconsA]
        have hnot₀ : p.1 ∉ ctx.consumers A₀.absId := fun h =>
          hnoBoth_cons p.1 h (hout₁ p List.mem_cons_self)
        rw [edgeSliceAux_append_right he0_eq hnot₀ hlen₀]
        exact edgeSliceAux_congr_edge he1_eq
      change iprop(p.2 (edgeSliceOf ctx' A.absId p.1 (childVals₀ ++ childVals₁)) ∗
          extraOutsEval ctx' A.absId ps (childVals₀ ++ childVals₁)) =
        iprop(p.2 (edgeSliceOf ctx A₁.absId p.1 childVals₁) ∗ extraOutsEval ctx A₁.absId ps childVals₁)
      rw [hslice, ih']
  exact (extraOutsEval_append ctx' A.absId extraOuts₀ extraOuts₁ (childVals₀ ++ childVals₁)).trans (by
    rw [hleft, hright]; exact .rfl)

def mergeAbsBackCore {E : LeanDev.ITree.Effect}
    (A₀ A₁ A : RegionAbs) (edgeTys : AbsId → AbsId → List DataTy)
    (back₀ back₁ : BackClosure E) : BackClosure E := fun allIns => do
  let edgeTys' : AbsId → AbsId → List DataTy := fun pid cid =>
    if pid == A.absId then edgeTys A₀.absId cid ++ edgeTys A₁.absId cid
    else if cid == A.absId then edgeTys pid A₀.absId ++ edgeTys pid A₁.absId
    else edgeTys pid cid
  let remapCons (c_old : AbsId) : LLBCSharp.SlotKey → LLBCSharp.SlotKey
    | .childOut p c idx => if c == c_old then .childOut p A.absId idx else .childOut p c idx
    | k => k
  let inTable := (A.allInSlotData edgeTys').zip allIns
  let allOuts₁ ← back₁ ((A₁.allInSlotData edgeTys).map
    (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ)))
  let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
  let outTable₁ := A₁.allOutSlotData.zip outVals₁
  let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
  let allOuts₀ ← back₀ ((A₀.allInSlotData edgeTys).map
    (fun (k, τ) =>
      lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
        (remapCons A₀.absId k, τ)))
  let outTable := A₀.allOutSlotData.zip (allOuts₀.take A₀.allOutSlotData.length) ++ outTable₁
  return (A.allOutSlotData.map (lookupSlotDataVal outTable)) ++
    allOuts₀.drop A₀.allOutSlotData.length ++ allOuts₁.drop A₁.allOutSlotData.length

private theorem allIn_childTys_eq_mergeWaits {ctx : NestedResCtx GF} {A₀ A₁ A B : RegionAbs}
    (hBA : B.absId ≠ A.absId) (hB0 : B.absId ≠ A₀.absId) (hB1 : B.absId ≠ A₁.absId)
    (hnotA : A.absId ∉ B.waitsOn) :
    B.allInSlotData (mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys = B.allInSlotData ctx.edgeChildTys := by
  simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData]
  congr 1
  exact flatMap_congr_mem fun cid hcid => by
    have hne : cid ≠ A.absId := fun h => hnotA (h ▸ hcid)
    dsimp only [mergeWaitsCtx]
    rw [beq_false_of_ne hne, beq_false_of_ne hBA, beq_false_of_ne hB0, beq_false_of_ne hB1]
    rfl

private theorem regionAbsLoanMutTys_containsLoanMut {B : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsLoanMutTys B) : B.containsLoanMut p.1 = Bool.true := by
  have hval : ∀ w : LLBCSharp.Val, ∀ q ∈ activeLoanMutTys w, w.containsLoanMut q.1 = Bool.true := by
    intro w q hq; induction w <;> simp only [activeLoanMutTys, List.mem_nil_iff, List.mem_singleton,
      List.mem_append] at hq
    all_goals first | contradiction | subst hq; simp [LLBCSharp.Val.containsLoanMut] |
      rcases hq with h | h <;> simp [LLBCSharp.Val.containsLoanMut, *] |
      simp [LLBCSharp.Val.containsLoanMut, *]
  simp only [regionAbsLoanMutTys, List.mem_flatMap] at hp
  obtain ⟨w, hw, hq⟩ := hp
  exact List.any_eq_true.mpr ⟨w, hw, hval w p hq⟩

private theorem lookupSlotDataVal_zip_map {ks : List (LLBCSharp.SlotKey × DataTy)}
    {f : (LLBCSharp.SlotKey × DataTy) → DataVal} (hnd : ks.Nodup)
    {k : LLBCSharp.SlotKey × DataTy} (hk : k ∈ ks) :
    lookupSlotDataVal (ks.zip (ks.map f)) k = f k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hmem : (ks[i], f ks[i]) ∈ ks.zip (ks.map f) := by
    have hz := List.getElem_mem (l := ks.zip (ks.map f)) (n := i) (by simp [hi])
    simpa [List.getElem_zip, List.getElem_map] using hz
  exact lookupSlotDataVal_of_mem_nodup
    (by simpa [List.map_fst_zip (Nat.le_of_eq (List.length_map _).symm)] using hnd) hmem

private theorem optQpLe_add_sub_self_local (a b : Option ShrFrac) :
    optQpLe a (optQpAdd (optQpSub a b) b) := by
  rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_sub]
  intro p
  simp only [NFrac.add_fn, NFrac.sub_fn, Qnn.add_val, Qnn.sub]
  split <;> grind

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mergeAbsWaits_pendingProjOutputs_step {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {A₀ A₁ A : RegionAbs}
    {tbl₀ tbl₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {t₀ t₁ allIns : List DataVal}
    {outTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂) :
    let ctx' := mergeWaitsCtx ctx A₀ A₁ A
    absPendingProjOutputs (GF := GF) γt M ctx (tbl₀ ++ (A₀.allInSlotData ctx.edgeChildTys).zip t₀)
      A₀.projs (A₀.pendingProjBorrowsData.map (lookupSlotDataVal outTable)) ∗
    absPendingProjOutputs (GF := GF) γt M ctx (tbl₁ ++ (A₁.allInSlotData ctx.edgeChildTys).zip t₁)
      A₁.projs (A₁.pendingProjBorrowsData.map (lookupSlotDataVal outTable)) ⊢
    absPendingProjOutputs γt M ctx' ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip allIns)
      A.projs ((A₀.pendingProjBorrowsData.map (lookupSlotDataVal outTable)) ++
        (A₁.pendingProjBorrowsData.map (lookupSlotDataVal outTable))) := by
  intro ctx'
  iintro ⟨Hpend_o0, Hpend_o1⟩
  let inTable := (A.allInSlotData ctx'.edgeChildTys).zip allIns
  iapply (absPendingProjOutputs_congr_ctx_of_indep (ctx₀ := ctx) (ctx₁ := ctx')
    (fun ℓ v shr hv₁ hv₂ => by
      dsimp only [ctx', mergeWaitsCtx]; exact hresLoan_indep ℓ v shr hv₁ hv₂))
  iapply (absPendingProjOutputs_merge_step γt M ctx ([] ++ inTable) hm (by simp) (by simp))
  isplitl [Hpend_o0]
  · iapply (absPendingProjOutputs_congr_any_inTable hresLoan_indep) $$ Hpend_o0
  · iapply (absPendingProjOutputs_congr_any_inTable hresLoan_indep) $$ Hpend_o1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mergeAbsWaits_mutLoanInputs_left {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {A₀ : RegionAbs} {lm₀_rem canc_mut : List (LLBCSharp.Loan × Ty)}
    {fullTbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {inVals₀ : List DataVal} {ns_lm0 ns_canc : List (LLBC.Val × ShrList)}
    (hp_lm0 : (regionAbsLoanMutTys A₀).Perm (lm₀_rem ++ canc_mut))
    (hnd_allIn₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (hlen_in0 : inVals₀.length = (A₀.allInSlotData ctx.edgeChildTys).length)
    (hinVals₀ : inVals₀ = (A₀.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal fullTbl)) :
    absMutLoanInputsNested (GF := GF) γt L lm₀_rem
      (lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_lm0 ∗
    absMutLoanInputsNested γt L canc_mut
      (canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_canc ⊢
    ∃ (ns₀ : List (LLBC.Val × ShrList)),
      absMutLoanInputsNested γt L (regionAbsLoanMutTys A₀) (inVals₀.take A₀.numLoansMut) ns₀ ∗
      (absNestedLoanResiduals ctx (regionAbsLoanMutTys A₀) (inVals₀.take A₀.numLoansMut) ns₀ -∗
        absNestedLoanResiduals ctx lm₀_rem
          (lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_lm0 ∗
        absNestedLoanResiduals ctx canc_mut
          (canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_canc) := by
  iintro ⟨Hmut_lm0, Hmut_canc⟩
  icases (absMutLoanInputsNested_append_intro (ctx := ctx) (slots₀ := lm₀_rem) (slots₁ := canc_mut)
    (hvs₀ := lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
    (hvs₁ := canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
    (by rw [List.length_map])) $$ [Hmut_lm0 Hmut_canc] with ⟨Hmut_app0, Hres_app0⟩
  · iframe Hmut_lm0 Hmut_canc
  irevert Hmut_app0; rw [← List.map_append]; iintro Hmut_app0
  icases (absMutLoanInputsNested_perm (ctx := ctx) hp_lm0.symm
    (hvs := (lm₀_rem ++ canc_mut).map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
    (by simp only [List.length_append, List.length_map])) $$ Hmut_app0 with
    ⟨%hvs_0, %ns₀, %⟨hlen_0, hp_zip_0⟩, Hmut0, Hres_back0⟩
  have hvs0_eq : hvs_0 = (regionAbsLoanMutTys A₀).map
      (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
    list_map_of_zip_perm hlen_0 hp_zip_0
  have hlm_0_eq : inVals₀.take A₀.numLoansMut =
      (regionAbsLoanMutTys A₀).map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
    rw [allIn_take_loansMut_eq ctx.edgeChildTys A₀ hnd_allIn₀ hlen_in0, hinVals₀]
    exact List.map_congr_left fun p hp => lookupSlotDataVal_zip_map hnd_allIn₀ (by
      simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.mem_append]
      exact .inl (.inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
        rw [loansMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))))
  irevert Hmut0; rw [hvs0_eq, ← hlm_0_eq]; iintro Hmut0
  iexists ns₀; isplitl [Hmut0]; · iexact Hmut0
  iintro Hres0
  ihave Hres_app0_in := Hres_back0 $$ Hres0
  iapply Hres_app0 $$ Hres_app0_in

private theorem mergeAbsWaits_hppl_0_eq
    {edgeChildTys : AbsId → AbsId → List DataTy} {A₀ A₁ A : RegionAbs}
    {cancTbl outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {inVals₀ : List DataVal}
    (hnd_allIn₀ : (A₀.allInSlotData edgeChildTys).Nodup)
    (hlen_in0 : inVals₀.length = (A₀.allInSlotData edgeChildTys).length)
    (hinVals₀ : inVals₀ = (A₀.allInSlotData edgeChildTys).map (fun (k, τ) =>
      lookupSlotDataVal (cancTbl ++ outTable₁ ++ inTable)
        (match k with
         | .childOut p c idx => if c == A₀.absId then .childOut p A.absId idx else .childOut p c idx
         | k => k, τ)))
    (hcanc_sym : ∀ k ∈ cancTbl.map Prod.fst, ∃ σ R, k.1 = LLBCSharp.SlotKey.symProj σ R)
    (hout1_eq : outTable₁.map Prod.fst = A₁.outSlotData) :
    (inVals₀.drop A₀.numInSlots).take A₀.pendingProjLoansData.length =
      A₀.pendingProjLoansData.map (lookupSlotDataVal inTable) := by
  rw [allIn_drop_numInSlots_take_pending edgeChildTys A₀ hnd_allIn₀ hlen_in0, hinVals₀]
  refine List.map_congr_left fun k hk => ?_
  rw [lookupSlotDataVal_zip_map hnd_allIn₀ (by simp [LLBCSharp.RegionAbs.allInSlotData, hk])]
  rw [show cancTbl ++ outTable₁ ++ inTable = cancTbl ++ (outTable₁ ++ inTable) from List.append_assoc ..]
  have hpend_key : ∃ ℓ R, k.1 = LLBCSharp.SlotKey.pending ℓ R := by
    obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
    cases r with
    | pendingProjLoans ℓ τ R => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨ℓ, R, rfl⟩
    | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr
  obtain ⟨ℓk, Rk, hkk⟩ := hpend_key
  rcases k with ⟨k₁, k₂⟩; dsimp only at hkk ⊢; rw [hkk]; dsimp only
  rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
    obtain ⟨σ, R, hs⟩ := hcanc_sym q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hf := congrArg Prod.fst heq; rw [hs] at hf; cases hf]
  refine lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_
  have hq_fst : q.1 ∈ A₁.outSlotData := hout1_eq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
  simp only [LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hq_fst
  rcases hq_fst with hbm | hpb
  · obtain ⟨r, _, hr⟩ := List.mem_map.mp hbm
    have hf : q.1.1 = LLBCSharp.SlotKey.pending ℓk Rk := congrArg Prod.fst heq
    rw [← hr] at hf; cases hf
  · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
    cases r with
    | projBorrows _ _ _ =>
      simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
      rcases hr with ⟨_, _, hr_eq⟩
      have hf : q.1.1 = LLBCSharp.SlotKey.pending ℓk Rk := congrArg Prod.fst heq
      rw [← hr_eq] at hf; cases hf
    | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr

private theorem mergeAbsWaits_hch_0_eq
    {edgeChildTys : AbsId → AbsId → List DataTy} {A₀ A₁ A : RegionAbs}
    {cancTbl outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {inVals₀ : List DataVal}
    (hnd_allIn₀ : (A₀.allInSlotData edgeChildTys).Nodup)
    (hlen_in0 : inVals₀.length = (A₀.allInSlotData edgeChildTys).length)
    (hinVals₀ : inVals₀ = (A₀.allInSlotData edgeChildTys).map (fun (k, τ) =>
      lookupSlotDataVal (cancTbl ++ outTable₁ ++ inTable)
        (match k with
         | .childOut p c idx => if c == A₀.absId then .childOut p A.absId idx else .childOut p c idx
         | k => k, τ)))
    (hcanc_sym : ∀ k ∈ cancTbl.map Prod.fst, ∃ σ R, k.1 = LLBCSharp.SlotKey.symProj σ R)
    (hout1_eq : outTable₁.map Prod.fst = A₁.outSlotData) :
    inVals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length) =
      (A₀.childOutSlotData edgeChildTys).map (fun p =>
        lookupSlotDataVal inTable
          (match p.1 with
           | .childOut pid cid idx => if cid == A₀.absId then .childOut pid A.absId idx else .childOut pid cid idx
           | k => k, p.2)) := by
  rw [allIn_drop_childOut edgeChildTys A₀ hnd_allIn₀ hlen_in0, hinVals₀]
  refine List.map_congr_left fun k hk => ?_
  rw [lookupSlotDataVal_zip_map hnd_allIn₀ (by simp [LLBCSharp.RegionAbs.allInSlotData, hk])]
  simp only [LLBCSharp.RegionAbs.childOutSlotData, List.mem_flatMap, List.mem_mapIdx] at hk
  obtain ⟨pid, _, idx, _, hkk⟩ := hk
  rw [← hkk]; dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [show cancTbl ++ outTable₁ ++ inTable = cancTbl ++ (outTable₁ ++ inTable) from List.append_assoc ..]
  rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
    obtain ⟨σ, R, hs⟩ := hcanc_sym q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hf := congrArg Prod.fst heq; rw [hs] at hf; cases hf]
  refine lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_
  have hq_fst : q.1 ∈ A₁.outSlotData := hout1_eq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
  simp only [LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hq_fst
  rcases hq_fst with hbm | hpb
  · obtain ⟨r, _, hr⟩ := List.mem_map.mp hbm
    have hf : q.1.1 = LLBCSharp.SlotKey.childOut pid A.absId idx := congrArg Prod.fst heq
    rw [← hr] at hf; cases hf
  · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
    cases r with
    | projBorrows _ _ _ =>
      simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
      rcases hr with ⟨_, _, hr_eq⟩
      have hf : q.1.1 = LLBCSharp.SlotKey.childOut pid A.absId idx := congrArg Prod.fst heq
      rw [← hr_eq] at hf; cases hf
    | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mergeAbsWaits_hexIn0_eq
    {ctx : NestedResCtx GF} {A₀ A₁ A : RegionAbs}
    {extraIn₀ : List (AbsId × (List DataVal → IProp GF))}
    {tbl₀ cancTbl outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {inVals₀ : List DataVal}
    (hnotA₀ : A.absId ∉ A₀.waitsOn)
    (hin₀ : ∀ p ∈ extraIn₀, p.1 ∈ A₀.waitsOn)
    (hw0_cons : ∀ pid ∈ A₀.waitsOn, A₀.absId ∈ ctx.consumers pid ∧ ctx.edgeChildTys pid A₁.absId = [])
    (hdisj₀ : ∀ e ∈ tbl₀, ∀ aid ∈ A₀.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid A₀.absId i)
    (hnd_allIn₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (hinVals₀ : inVals₀ = (A₀.allInSlotData ctx.edgeChildTys).map (fun (k, τ) =>
      lookupSlotDataVal (cancTbl ++ outTable₁ ++ inTable)
        (match k with
         | .childOut p c idx => if c == A₀.absId then .childOut p A.absId idx else .childOut p c idx
         | k => k, τ)))
    (hcanc_sym : ∀ k ∈ cancTbl.map Prod.fst, ∃ σ R, k.1 = LLBCSharp.SlotKey.symProj σ R)
    (hout1_eq : outTable₁.map Prod.fst = A₁.outSlotData) :
    let ctx' := mergeWaitsCtx ctx A₀ A₁ A
    extraInsEval (GF := GF) ctx' A.absId extraIn₀ ([] ++ inTable) =
      extraInsEval ctx A₀.absId extraIn₀ (tbl₀ ++ (A₀.allInSlotData ctx.edgeChildTys).zip inVals₀) := by
  intro ctx'
  induction extraIn₀ with
  | nil => rfl
  | cons p ps ih =>
    have hp_w := hin₀ p List.mem_cons_self
    have ih' := ih (fun q hq => hin₀ q (List.mem_cons_of_mem _ hq))
    dsimp only [extraInsEval, List.foldr_cons]
    change iprop(p.2 (extractChildVals ctx'.edgeChildTys p.1 A.absId ([] ++ inTable)) ∗
        extraInsEval ctx' A.absId ps ([] ++ inTable)) =
      iprop(p.2 (extractChildVals ctx.edgeChildTys p.1 A₀.absId _) ∗
        extraInsEval ctx A₀.absId ps _)
    rw [ih']
    have hneA : p.1 ≠ A.absId := fun h => hnotA₀ (h ▸ hp_w)
    have ⟨_, he1⟩ := hw0_cons p.1 hp_w
    have hct : ctx'.edgeChildTys p.1 A.absId = ctx.edgeChildTys p.1 A₀.absId := by
      dsimp only [ctx', mergeWaitsCtx]
      rw [beq_false_of_ne hneA, beq_self_eq_true]
      simp only [Bool.false_eq_true, ↓reduceIte, he1, List.append_nil]
    congr 1
    dsimp only [extractChildVals]
    rw [hct, List.nil_append]
    refine congrArg p.2 (List.ext_getElem (by simp) fun i hi1 hi2 => by
      have hi_lt : i < (ctx.edgeChildTys p.1 A₀.absId).length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_mapIdx]
      have hmem_slot : (LLBCSharp.SlotKey.childOut p.1 A₀.absId i, (ctx.edgeChildTys p.1 A₀.absId)[i]) ∈
          A₀.allInSlotData ctx.edgeChildTys := by
        simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
          List.mem_append, List.mem_flatMap, List.mem_mapIdx]
        exact .inr ⟨p.1, hp_w, i, hi_lt, rfl⟩
      rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj₀ e he p.1 hp_w j)]
      have hzip : lookupSlotDataVal ((A₀.allInSlotData ctx.edgeChildTys).zip inVals₀)
            (LLBCSharp.SlotKey.childOut p.1 A₀.absId i, (ctx.edgeChildTys p.1 A₀.absId)[i]) =
          lookupSlotDataVal (cancTbl ++ outTable₁ ++ inTable)
            (LLBCSharp.SlotKey.childOut p.1 A.absId i, (ctx.edgeChildTys p.1 A₀.absId)[i]) := by
        rw [hinVals₀, lookupSlotDataVal_zip_map
          (f := fun (k, τ) => lookupSlotDataVal (cancTbl ++ outTable₁ ++ inTable)
            (match k with
             | .childOut p c idx => if c == A₀.absId then .childOut p A.absId idx else .childOut p c idx
             | k => k, τ))
          hnd_allIn₀ hmem_slot]
        dsimp only
        simp only [beq_self_eq_true, ↓reduceIte]
      rw [hzip]
      rw [show cancTbl ++ outTable₁ ++ inTable = cancTbl ++ (outTable₁ ++ inTable) from List.append_assoc ..]
      rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
        obtain ⟨σ, R, hs⟩ := hcanc_sym q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        have hf := congrArg Prod.fst heq; rw [hs] at hf; cases hf]
      refine Eq.symm (lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_)
      have hq_fst : q.1 ∈ A₁.outSlotData := hout1_eq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
      simp only [LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hq_fst
      rcases hq_fst with hbm | hpb
      · obtain ⟨r, _, hr⟩ := List.mem_map.mp hbm
        have hf : q.1.1 = LLBCSharp.SlotKey.childOut p.1 A.absId i := congrArg Prod.fst heq
        rw [← hr] at hf; cases hf
      · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
        cases r with
        | projBorrows _ _ _ =>
          simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
          rcases hr with ⟨_, _, hr_eq⟩
          have hf : q.1.1 = LLBCSharp.SlotKey.childOut p.1 A.absId i := congrArg Prod.fst heq
          rw [← hr_eq] at hf; cases hf
        | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr)

private theorem mergeAbsWaits_shr_branch {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {q₀ f₀ q₁ f₁ : FracMap} {A₀ A₁ A : RegionAbs}
    {raw₀ raw₁ : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {extraShrOuts₀ extraShrIn₀ extraShrOuts₁ extraShrIn₁ : List (AbsId × IProp GF)}
    {psh₀ psh₁ Hboth₀ Hboth₁ : IProp GF}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hwaits_eq : A.waitsOn = A₀.waitsOn ++ A₁.waitsOn)
    (hnotA_A : A.absId ∉ A.waitsOn)
    (hnoBoth_cons : ∀ c ∈ ctx.consumers A₀.absId, c ∉ ctx.consumers A₁.absId)
    (hw0_cons : ∀ pid ∈ A₀.waitsOn, A₀.absId ∈ ctx.consumers pid)
    (hw1_cons : ∀ pid ∈ A₁.waitsOn, A₀.absId ∉ ctx.consumers pid)
    (rem₁ keep₁ : FracMap)
    (hrem₁_def : rem₁ = fun ℓ => if A.containsTopBorrowShrRes ℓ then none else f₁ ℓ)
    (hkeep₁_def : keep₁ = fun ℓ => if A.containsTopBorrowShrRes ℓ then f₁ ℓ else none)
    (hf1_eq : f₁ = FracMap.add keep₁ rem₁)
    (h_shr₀ : Hboth₀ ⊢ (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A₀.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q₀ ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q₀ ls_in -∗ rawShrTokBag γt raw₀ -∗ psh₀ -∗
        absProjShrInputs γt S_sym A₀.projs -∗ absPendingProjShrInputs γt ctx A₀.projs -∗
        absChildOutShrInputs ctx A₀.absId A₀.waitsOn -∗ extraShrEval extraShrIn₀ ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f₀ ls_out ∗ absProjShrOutputs γt S_sym A₀.projs ∗
            absPendingProjShrOutputs γt M ctx A₀.projs ∗
            absChildOutShrOutputs ctx A₀.absId (ctx.consumers A₀.absId) ∗ extraShrEval extraShrOuts₀))
    (h_shr₁ : Hboth₁ ⊢ (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A₁.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q₁ ls_in -∗ rawShrTokBag γt raw₁ -∗ psh₁ -∗
        absProjShrInputs γt S_sym A₁.projs -∗ absPendingProjShrInputs γt ctx A₁.projs -∗
        absChildOutShrInputs ctx A₁.absId A₁.waitsOn -∗ extraShrEval extraShrIn₁ ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f₁ ls_out ∗ absProjShrOutputs γt S_sym A₁.projs ∗
            absPendingProjShrOutputs γt M ctx A₁.projs ∗
            absChildOutShrOutputs ctx A₁.absId (ctx.consumers A₁.absId) ∗ extraShrEval extraShrOuts₁)) :
    let ctx' := mergeWaitsCtx ctx A₀ A₁ A
    Hboth₀ -∗ Hboth₁ -∗
    ⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁) ls_in -∗
        rawShrTokBag γt (raw₀ ++ raw₁) -∗ (psh₀ ∗ psh₁) -∗
        absProjShrInputs γt S_sym A.projs -∗ absPendingProjShrInputs γt ctx' A.projs -∗
        absChildOutShrInputs ctx' A.absId A.waitsOn -∗ extraShrEval (extraShrIn₀ ++ extraShrIn₁) ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (FracMap.add f₀ keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S (FracMap.add f₀ keep₁) ls_out ∗ absProjShrOutputs γt S_sym A.projs ∗
            absPendingProjShrOutputs γt M ctx' A.projs ∗
            absChildOutShrOutputs ctx' A.absId (ctx'.consumers A.absId) ∗
            extraShrEval (extraShrOuts₀ ++ extraShrOuts₁) := by
  intro ctx'
  iintro Hboth₀ Hboth₁ %⟨hp_m, hp_nps⟩ %ls_in %⟨hnd_in, hcov_in⟩ Hshr Hraw ⟨Hpsh0, Hpsh1⟩ Hpsi Hpend_s Hch_s HexShrIn
  have hnps : A₀.noPureShr = Bool.false ∧ A₁.noPureShr = Bool.false := by
    rw [LLBCSharp.MergeAbs.noPureShr_eq hm] at hp_nps
    cases h0 : A₀.noPureShr <;> cases h1 : A₁.noPureShr <;> simp [h0, h1] at hp_nps ⊢
  have hp0 : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A₀.noPureShr = Bool.false := ⟨hp_m, hnps.1⟩
  have hp1 : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A₁.noPureShr = Bool.false := ⟨hp_m, hnps.2⟩
  ihave Hrel₀ := h_shr₀ $$ Hboth₀
  ihave Hrel₁ := h_shr₁ $$ Hboth₁
  icases (rawShrTokBag_append raw₀ raw₁).mp $$ Hraw with ⟨Hraw0, Hraw1⟩
  icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁ ls_in).mp $$ Hshr with ⟨Hshr0, Hshr1⟩
  icases (extraShrEval_append extraShrIn₀ extraShrIn₁).mp $$ HexShrIn with ⟨HexShrIn0, HexShrIn1⟩
  have hcov0_sub : ∀ ℓ, (optQpSub (q₀ ℓ) (rem₁ ℓ)).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_in ℓ (by
    rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;> simp [h0, optQpAdd] at hs ⊢)
  have hcov1 : ∀ ℓ, (q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_in ℓ (by
    rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;> simp [h1, optQpAdd] at hs ⊢)
  obtain ⟨U_in0, U_out1, hps_1, hps_2, hps_3⟩ := absProjShr_merge_step_core (GF := GF) (γt := γt) (S_sym := S_sym) hm
  icases hps_1 $$ Hpsi with ⟨HUin0, Hpsi1⟩
  ihave Hpend_ctx : absPendingProjShrInputs γt ctx A.projs $$ [Hpend_s]
  · iapply (absPendingProjShrInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun ℓ _ _ _ v shr => by
      simp [ctx', mergeWaitsCtx]) $$ Hpend_s
  icases (absPendingProjShr_merge_step γt M ctx hm).1 $$ Hpend_ctx with ⟨Hpend0, Hpend1⟩
  ihave Hch_all : (absChildOutShrInputs ctx' A.absId A₀.waitsOn ∗ absChildOutShrInputs ctx' A.absId A₁.waitsOn) $$ [Hch_s]
  · rw [hwaits_eq]
    iapply (absChildOutShrInputs_append ctx' A.absId A₀.waitsOn A₁.waitsOn).mp $$ Hch_s
  icases Hch_all with ⟨Hch0_c, Hch1_c⟩
  ihave Hch0 : absChildOutShrInputs ctx A₀.absId A₀.waitsOn $$ [Hch0_c]
  · iapply (absChildOutShrInputs_congr_edge (c₀ := ctx') (c₁ := ctx) (k₀ := A.absId) (k₁ := A₀.absId)
      fun pid hpid => by
      have hneA : pid ≠ A.absId := fun h => hnotA_A (h ▸ hwaits_eq ▸ List.mem_append_left _ hpid)
      dsimp only [ctx', mergeWaitsCtx]
      rw [beq_false_of_ne hneA, beq_self_eq_true]
      simp only [Bool.false_eq_true, ↓reduceIte, hw0_cons pid hpid]; exact .rfl) $$ Hch0_c
  ihave Hch1 : absChildOutShrInputs ctx A₁.absId A₁.waitsOn $$ [Hch1_c]
  · iapply (absChildOutShrInputs_congr_edge (c₀ := ctx') (c₁ := ctx) (k₀ := A.absId) (k₁ := A₁.absId)
      fun pid hpid => by
      have hneA : pid ≠ A.absId := fun h => hnotA_A (h ▸ hwaits_eq ▸ List.mem_append_right _ hpid)
      dsimp only [ctx', mergeWaitsCtx]
      rw [beq_false_of_ne hneA, beq_self_eq_true]
      simp only [Bool.false_eq_true, ↓reduceIte, hw1_cons pid hpid]; exact .rfl) $$ Hch1_c
  imod Hrel₁ $$ %hp1 %ls_in %⟨hnd_in, hcov1⟩ Hshr1 Hraw1 Hpsh1 Hpsi1 Hpend1 Hch1 HexShrIn1 with
    ⟨%ls_o1, %⟨hnd_o1, hcov_o1⟩, Hsh_o1, Hpso1, Hpend_so1, HremShr1, HexShrOut1⟩
  icases hps_2 $$ [HUin0 Hpso1] with ⟨Hpsi0, HUout1⟩
  · iframe HUin0 Hpso1
  have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
    rw [hkeep₁_def] at hs; dsimp only at hs; split at hs
    · exact hcov_o1 ℓ hs
    · cases hs
  have hcov_rem1 : ∀ ℓ, (rem₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
    rw [hrem₁_def] at hs; dsimp only at hs; split at hs
    · cases hs
    · exact hcov_o1 ℓ hs
  irevert Hsh_o1; rw [hf1_eq]; iintro Hsh_o1
  icases (shrTokBag_add γt L S keep₁ rem₁ ls_o1).mp $$ Hsh_o1 with ⟨Hkeep, Hrem1⟩
  ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁)
      (mergeLoans ls_in ls_o1) $$ [Hshr0 Hrem1]
  · iapply (shrTokBag_merge_local hnd_in hnd_o1 hcov0_sub hcov_rem1); iframe Hshr0 Hrem1
  have hle0 : ∀ ℓ, optQpLe (q₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁ ℓ) :=
    fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_local _ _
  icases (shrTokBag_split_le γt L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hshr0_full, _⟩
  have hcov0 : ∀ ℓ, (q₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := fun ℓ hs => by
    have h := optQpLe_isSome (hle0 ℓ) hs
    rw [FracMap.add_apply] at h
    cases h1 : rem₁ ℓ with
    | none =>
      rw [h1, optQpAdd_none_right] at h
      exact mem_mergeLoans.mpr (.inl (hcov0_sub ℓ (by rw [h1]; exact h)))
    | some _ =>
      exact mem_mergeLoans.mpr (.inr (hcov_rem1 ℓ (by simp [h1])))
  imod Hrel₀ $$ %hp0 %(mergeLoans ls_in ls_o1) %⟨mergeLoans_nodup hnd_in hnd_o1, hcov0⟩
    Hshr0_full Hraw0 Hpsh0 Hpsi0 Hpend0 Hch0 HexShrIn0 with
    ⟨%ls_o0, %⟨hnd_o0, hcov_o0⟩, Hsh_o0, Hpso0, Hpend_so0, HremShr0, HexShrOut0⟩
  imodintro
  iexists mergeLoans ls_o0 ls_o1
  isplitl []
  · ipureintro; refine ⟨mergeLoans_nodup hnd_o0 hnd_o1, fun ℓ hs => mem_mergeLoans.mpr ?_⟩
    rw [FracMap.add_apply] at hs
    cases h0 : f₀ ℓ <;> cases hk : keep₁ ℓ <;> simp only [optQpAdd, h0, hk, Option.isSome_some, Option.isSome_none] at hs
    · cases hs
    · exact Or.inr (hcov_keep ℓ (by simp [hk]))
    · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
    · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
  isplitl [Hsh_o0 Hkeep]; · iapply (shrTokBag_merge_local hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
  isplitl [Hpso0 HUout1]; · iapply hps_3; iframe Hpso0 HUout1
  isplitl [Hpend_so0 Hpend_so1]
  · iapply (absPendingProjShrOutputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun ℓ _ _ _ v shr hv => by
      simp [ctx', mergeWaitsCtx])
    iapply (absPendingProjShr_merge_step γt M ctx hm).2; iframe Hpend_so0 Hpend_so1
  isplitl [HremShr0 HremShr1]
  · have hconsA : ctx'.consumers A.absId = ctx.consumers A₀.absId ++ ctx.consumers A₁.absId := by
      dsimp only [ctx', mergeWaitsCtx]; simp
    rw [hconsA]
    iapply (absChildOutShrOutputs_append ctx' A.absId (ctx.consumers A₀.absId) (ctx.consumers A₁.absId)).mpr
    isplitl [HremShr0]
    · iapply (absChildOutShrOutputs_congr_edge (c₀ := ctx) (c₁ := ctx') (p₀ := A₀.absId) (p₁ := A.absId)
        fun c hc => by
        dsimp only [ctx', mergeWaitsCtx]; simp [hc]) $$ HremShr0
    · iapply (absChildOutShrOutputs_congr_edge (c₀ := ctx) (c₁ := ctx') (p₀ := A₁.absId) (p₁ := A.absId)
        fun c hc => by
        have hnot₀ : c ∉ ctx.consumers A₀.absId := fun h => hnoBoth_cons c h hc
        dsimp only [ctx', mergeWaitsCtx]; simp [hnot₀]) $$ HremShr1
  · iapply (extraShrEval_append extraShrOuts₀ extraShrOuts₁).mpr; iframe HexShrOut0 HexShrOut1

private theorem merge_nonPend_symProj_eq {A₀ A₁ : RegionAbs} {outVals₁ : List DataVal}
    {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hlen : outVals₁.length = A₁.allOutSlotData.length)
    {σ : LLBCSharp.SymId} {R : List LLBCSharp.RegionVar} {d : DataTy} :
    let outTable₁ := A₁.allOutSlotData.zip outVals₁
    let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
        (.symProj σ R, d) =
      lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)
        (.symProj σ R, d) := by
  intro outTable₁ outTable₁_nonPend
  have hle : A₁.outSlotData.length ≤ outVals₁.length := by
    rw [hlen]; simp [LLBCSharp.RegionAbs.allOutSlotData]
  have hout1_split : outTable₁ = outTable₁_nonPend ++
      A₁.pendingProjBorrowsData.zip (outVals₁.drop A₁.outSlotData.length) := by
    dsimp only [outTable₁, outTable₁_nonPend, LLBCSharp.RegionAbs.allOutSlotData]
    conv => lhs; rhs; rw [← List.take_append_drop A₁.outSlotData.length outVals₁]
    exact List.zip_append (List.length_take_of_le hle).symm
  rw [List.append_assoc, List.append_assoc]
  dsimp only [lookupSlotDataVal]
  rw [List.findSome?_append]
  conv => rhs; rw [List.findSome?_append]
  cases hfc : (cancelProjOutTable A₀ A₁ outTable₁).findSome?
      (fun x => if (x.1 == (.symProj σ R, d)) = true then some x.2 else none) with
  | some v => rfl
  | none =>
    have hnone_p : (A₁.pendingProjBorrowsData.zip (outVals₁.drop A₁.outSlotData.length)).findSome?
        (fun x => if (x.1 == (.symProj σ R, d)) = true then some x.2 else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro q hq
      have hq1 := (List.of_mem_zip hq).1
      dsimp only [LLBCSharp.RegionAbs.pendingProjBorrowsData] at hq1
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq1
      cases r with
      | pendingProjBorrows ℓ' τ' R' =>
        simp only [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
        cases hg : giveBackDataTy? R' τ' <;> simp only [hg, Option.map_none, Option.map_some,
          Option.some.injEq] at hr
        · cases hr
        · rw [← hr]
          split
          · next heq => rw [beq_iff_eq] at heq; cases heq
          · rfl
      | _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
    simp only [Option.none_or]
    rw [List.findSome?_append]
    conv => rhs; rw [hout1_split, List.append_assoc, List.findSome?_append,
      List.findSome?_append, hnone_p, Option.none_or]

theorem OwnAbsEntryNested.mergeAbsWaits {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q₀ f₀ q₁ f₁ : FracMap} {A₀ A₁ A : RegionAbs}
    {extraOuts₀ extraIn₀ extraOuts₁ extraIn₁ : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts₀ extraShrIn₀ extraShrOuts₁ extraShrIn₁ : List (AbsId × IProp GF)}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hnoSelf₀ : A₀.absId ∉ A₀.waitsOn) (hnoSelf₁ : A₁.absId ∉ A₁.waitsOn)
    (hnotA₀ : A.absId ∉ A₀.waitsOn) (hnotA₁ : A.absId ∉ A₁.waitsOn)
    (hdisjW : ∀ w ∈ A₀.waitsOn, w ∉ A₁.waitsOn)
    (hnd_w₀ : A₀.waitsOn.Nodup) (hnd_w₁ : A₁.waitsOn.Nodup)
    (hnd_allIn₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (hnd_allIn₁ : (A₁.allInSlotData ctx.edgeChildTys).Nodup)
    (hnd_allInA : (A.allInSlotData (mergeWaitsCtx ctx A₀ A₁ A).edgeChildTys).Nodup)
    (hnd_allOut₀ : A₀.allOutSlotData.Nodup)
    (hnd_allOut₁ : A₁.allOutSlotData.Nodup)
    (hnd_allOutA : A.allOutSlotData.Nodup)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false ∧ A.containsBorrowMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjBm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hnoBoth_cons : ∀ c ∈ ctx.consumers A₀.absId, c ∉ ctx.consumers A₁.absId)
    (hw0_cons : ∀ pid ∈ A₀.waitsOn, A₀.absId ∈ ctx.consumers pid ∧ ctx.edgeChildTys pid A₁.absId = [])
    (hw1_cons : ∀ pid ∈ A₁.waitsOn, A₀.absId ∉ ctx.consumers pid ∧ ctx.edgeChildTys pid A₀.absId = [])
    (he0_nil : ∀ c ∈ ctx.consumers A₁.absId, ctx.edgeChildTys A₀.absId c = [])
    (he1_nil : ∀ c ∈ ctx.consumers A₀.absId, ctx.edgeChildTys A₁.absId c = [])
    (hout_cons₀ : ∀ p ∈ extraOuts₀, p.1 ∈ ctx.consumers A₀.absId)
    (hout_cons₁ : ∀ p ∈ extraOuts₁, p.1 ∈ ctx.consumers A₁.absId)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    (hback_rel : ∀ vb₀ vb₁ : BackClosure Eff,
      ρ.getBack A₀.absId = some vb₀ → ρ.getBack A₁.absId = some vb₁ →
      ρ'.getBack A.absId = some (mergeAbsBackCore A₀ A₁ A ctx.edgeChildTys vb₀ vb₁)) :
    let rem₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ then none else f₁ ℓ
    let keep₁ : FracMap := fun ℓ => if A.containsTopBorrowShrRes ℓ then f₁ ℓ else none
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q₀ f₀ A₀
        extraOuts₀ extraIn₀ extraShrOuts₀ extraShrIn₀ ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q₁ f₁ A₁
        extraOuts₁ extraIn₁ extraShrOuts₁ extraShrIn₁ ⊢
    OwnAbsEntryNested γt M L S S_sym ρ' (mergeWaitsCtx ctx A₀ A₁ A)
      (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁) (FracMap.add f₀ keep₁) A
      (extraOuts₀ ++ extraOuts₁) (extraIn₀ ++ extraIn₁)
      (extraShrOuts₀ ++ extraShrOuts₁) (extraShrIn₀ ++ extraShrIn₁) := by
  intro rem₁ keep₁
  let ctx' := mergeWaitsCtx ctx A₀ A₁ A
  have hf1_eq : f₁ = FracMap.add keep₁ rem₁ := by
    funext ℓ; by_cases hc : A.containsTopBorrowShrRes ℓ = Bool.true <;>
      simp [keep₁, rem₁, hc, FracMap.add, optQpAdd] <;> cases f₁ ℓ <;> rfl
  have hwaits_eq : A.waitsOn = A₀.waitsOn ++ A₁.waitsOn :=
    MergeAbs.waitsOn_eq_append hm hnd_w₀ hnd_w₁ hdisjW hnoSelf₀ hnoSelf₁ hnotA₀ hnotA₁
  have hnotA_A : A.absId ∉ A.waitsOn := fun h => by
    rw [hwaits_eq, List.mem_append] at h; exact h.elim hnotA₀ hnotA₁
  have hpend_eq := MergeAbs.pendingProj_eq_append hm
  have hnd_out₀ : A₀.outSlotData.Nodup := (List.nodup_append.mp hnd_allOut₀).1
  have hnd_out₁ : A₁.outSlotData.Nodup := (List.nodup_append.mp hnd_allOut₁).1
  have hnd_proj₀ : A₀.projLoansData.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_allIn₀).1).1).2.1
  have hnd_pendOut₁ : A₁.pendingProjBorrowsData.Nodup := (List.nodup_append.mp hnd_allOut₁).2.1
  have hconsA : ctx'.consumers A.absId = ctx.consumers A₀.absId ++ ctx.consumers A₁.absId := by
    dsimp only [ctx', mergeWaitsCtx]; simp
  have hct_A_eq : ctx'.childTys A.absId = ctx.childTys A₀.absId ++ ctx.childTys A₁.absId := by
    dsimp only [NestedResCtx.childTys]
    rw [hconsA, List.flatMap_append]
    congr 1
    · exact flatMap_congr_mem fun c hc => by
        dsimp only [ctx', mergeWaitsCtx]; simp [he1_nil c hc]
    · exact flatMap_congr_mem fun c hc => by
        dsimp only [ctx', mergeWaitsCtx]; simp [he0_nil c hc]
  obtain ⟨his₀, his₁⟩ := hm.isStatic_eq
  dsimp only [OwnAbsEntryNested]
  rw [← his₀, ← his₁]
  cases hsA : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨⟨#Hag₀, %vb₀, %hb₀, %hq₀, %hf₀, %hwf₀, %heo₀, %hei₀, %heso₀, %hesi₀⟩,
      ⟨#Hag₁, %vb₁, %hb₁, %hq₁, %hf₁, %hwf₁, %heo₁, %hei₁, %heso₁, %hesi₁⟩⟩
    isplitl []
    · have htr_sub : ∀ ℓ_s p ℓ, NestedShrTriple A.vals ℓ_s p ℓ →
          NestedShrTriple A₀.vals ℓ_s p ℓ ∨ NestedShrTriple A₁.vals ℓ_s p ℓ := fun ℓ_s p ℓ h => by
        obtain ⟨v, hv, hrest⟩ := h
        rcases LLBCSharp.MergeAbs.vals_subset hm hv with h0 | h1
        · exact .inl ⟨v, h0, hrest⟩
        · exact .inr ⟨v, h1, hrest⟩
      iapply (TriplesAddrAgree.union htr_sub)
      isplitl []; · iexact Hag₀
      · iexact Hag₁
    iexists mergeAbsBackCore A₀ A₁ A ctx.edgeChildTys vb₀ vb₁
    ipureintro
    obtain ⟨hp₀, hw₀, he₀, hn₀, hv₀⟩ := (LLBCSharp.RegionAbs.staticWF_iff A₀).mp hwf₀
    obtain ⟨hp₁, hw₁, he₁, hn₁, hv₁⟩ := (LLBCSharp.RegionAbs.staticWF_iff A₁).mp hwf₁
    have hwfA : A.staticWF = Bool.true := by
      refine (LLBCSharp.RegionAbs.staticWF_iff A).mpr ⟨?_, by simp [hwaits_eq, hw₀, hw₁],
        by simp [hm.edgeOutTys_eq, he₀, he₁], by simp [hm.noPureShr_eq, hn₀, hn₁], fun v hv => ?_⟩
      · obtain ⟨canc, u₀, u₁, hc₀, hc₁, hAp, _⟩ := mergeAbs_proj_partition_core hm
        rw [hp₀] at hc₀; rw [hp₁] at hc₁
        have hu₀ : u₀ = [] := (List.append_eq_nil_iff.mp hc₀.nil_eq.symm).2
        have hu₁ : u₁ = [] := (List.append_eq_nil_iff.mp hc₁.nil_eq.symm).2
        rw [hu₀, hu₁, List.nil_append] at hAp
        exact hAp.symm.nil_eq.symm
      · rcases LLBCSharp.MergeAbs.vals_subset hm hv with h0 | h1
        · exact hv₀ v h0
        · exact hv₁ v h1
    refine ⟨hback_rel vb₀ vb₁ hb₀ hb₁, fun ℓ => ?_, fun ℓ => ?_, hwfA,
      by simp [heo₀, heo₁], by simp [hei₀, hei₁], by simp [heso₀, heso₁], by simp [hesi₀, hesi₁]⟩
    · simp [FracMap.add, hq₀ ℓ, hq₁ ℓ, optQpSub, optQpAdd]
    · dsimp only [FracMap.add, keep₁]; rw [hf₀ ℓ, hf₁ ℓ]; split <;> rfl
  iintro ⟨⟨#Hag₀, %vb₀, %raw₀, %tbl₀, %psh₀, %pmh₀, %res₀, ⟨%hb₀, %hq₀, %hdisj₀, %hin₀⟩,
      Hraw₀, Hpsh₀, Hpmh₀, Hres₀, Hinter₀⟩,
    ⟨#Hag₁, %vb₁, %raw₁, %tbl₁, %psh₁, %pmh₁, %res₁, ⟨%hb₁, %hq₁, %hdisj₁, %hin₁⟩,
      Hraw₁, Hpsh₁, Hpmh₁, Hres₁, Hinter₁⟩⟩
  isplitl []
  · have htr_sub : ∀ ℓ_s p ℓ, NestedShrTriple A.vals ℓ_s p ℓ →
        NestedShrTriple A₀.vals ℓ_s p ℓ ∨ NestedShrTriple A₁.vals ℓ_s p ℓ := fun ℓ_s p ℓ h => by
      obtain ⟨v, hv, hrest⟩ := h
      rcases LLBCSharp.MergeAbs.vals_subset hm hv with h0 | h1
      · exact .inl ⟨v, h0, hrest⟩
      · exact .inr ⟨v, h1, hrest⟩
    iapply (TriplesAddrAgree.union htr_sub)
    isplitl []
    · iexact Hag₀
    · iexact Hag₁
  iexists mergeAbsBackCore A₀ A₁ A ctx.edgeChildTys vb₀ vb₁, raw₀ ++ raw₁, [], BI.sep psh₀ psh₁, BI.sep pmh₀ pmh₁, BI.sep res₀ res₁
  isplitl []
  · ipureintro; refine ⟨hback_rel vb₀ vb₁ hb₀ hb₁, fun ℓ hs => ?_, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    · rw [FracMap.add_apply] at hs
      have hq0_sub : (optQpSub (q₀ ℓ) (rem₁ ℓ)).isSome = Bool.true → (q₀ ℓ).isSome = Bool.true := fun h => by
        cases hq0 : q₀ ℓ <;> simp [hq0] at h ⊢
      cases hsub : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases hq1 : q₁ ℓ <;>
        simp only [optQpAdd, hsub, hq1, Option.isSome_some, Option.isSome_none] at hs
      · cases hs
      · exact MergeAbs.containsLoanShr_of_left_or_right hm (Or.inr (hq₁ ℓ (by simp [hq1])))
      · exact MergeAbs.containsLoanShr_of_left_or_right hm (Or.inl (hq₀ ℓ (hq0_sub (by simp [hsub]))))
      · exact MergeAbs.containsLoanShr_of_left_or_right hm (Or.inl (hq₀ ℓ (hq0_sub (by simp [hsub]))))
    · intro p hp; rw [hwaits_eq, List.mem_append]
      rcases List.mem_append.mp hp with hp0 | hp1
      · exact .inl (hin₀ p hp0)
      · exact .inr (hin₁ p hp1)
  isplitl [Hraw₀ Hraw₁]; · iapply (rawShrTokBag_append raw₀ raw₁).mpr; iframe Hraw₀ Hraw₁
  isplitl [Hpsh₀ Hpsh₁]; · iframe Hpsh₀ Hpsh₁
  isplitl [Hpmh₀ Hpmh₁]; · iframe Hpmh₀ Hpmh₁
  isplitl [Hres₀ Hres₁]; · iframe Hres₀ Hres₁
  dsimp only [InterpAbsNested]
  icases Hinter₀ with ⟨%hfout₀, Hboth₀⟩
  icases Hinter₁ with ⟨%hfout₁, Hboth₁⟩
  isplitl []
  · ipureintro; intro ℓ
    rw [FracMap.add_apply]; cases hf0 : f₀ ℓ with
    | some q =>
      have hc0 : A₀.containsTopBorrowShrRes ℓ = Bool.true := by rw [← hfout₀]; simp [hf0]
      cases keep₁ ℓ <;> simp [optQpAdd, MergeAbs.containsTopBorrowShrRes_left hm hc0]
    | none =>
      have hnc0 : A₀.containsTopBorrowShrRes ℓ = Bool.false := by
        cases hc : A₀.containsTopBorrowShrRes ℓ <;> simp [← hfout₀, hf0] at hc ⊢
      dsimp only [keep₁]; split
      · next hcA =>
        cases hcb : f₁ ℓ with
        | some q => simp [optQpAdd, hcA]
        | none =>
          have hnc1 : A₁.containsTopBorrowShrRes ℓ = Bool.false := by rw [← hfout₁]; simp [hcb]
          exfalso; rcases MergeAbs.containsTopBorrowShrRes_imp hm hcA with h0 | h1
          · rw [hnc0] at h0; cases h0
          · rw [hnc1] at h1; cases h1
      · next hncA => simp [optQpAdd, hncA]
  isplit
  · iapply (mergeAbsWaits_shr_branch (raw₀ := raw₀) (raw₁ := raw₁) (psh₀ := psh₀) (psh₁ := psh₁)
      (extraShrOuts₀ := extraShrOuts₀) (extraShrIn₀ := extraShrIn₀)
      (extraShrOuts₁ := extraShrOuts₁) (extraShrIn₁ := extraShrIn₁)
      hm hwaits_eq hnotA_A hnoBoth_cons
      (fun pid hpid => (hw0_cons pid hpid).1) (fun pid hpid => (hw1_cons pid hpid).1)
      rem₁ keep₁ rfl rfl hf1_eq BI.and_elim_l BI.and_elim_l) $$ Hboth₀ Hboth₁
  · icases BI.and_elim_r $$ Hboth₀ with Hfun₀
    icases BI.and_elim_r $$ Hboth₁ with Hfun₁
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_in, %hnd_ls, %hcov_ls⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s ⟨Hpm0, Hpm1⟩ ⟨Hres0, Hres1⟩ HexIn HexShrIn Hshr Hraw ⟨Hpsh0, Hpsh1⟩ Hpsi
    let remapCons : AbsId → LLBCSharp.SlotKey → LLBCSharp.SlotKey := fun c_old k =>
      match k with
      | .childOut p c idx => if c == c_old then .childOut p A.absId idx else .childOut p c idx
      | k => k
    let inTable := (A.allInSlotData ctx'.edgeChildTys).zip allIns
    let inVals₁ := (A₁.allInSlotData ctx.edgeChildTys).map
      (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
    have hlen_in1 : inVals₁.length = (A₁.allInSlotData ctx.edgeChildTys).length := List.length_map ..
    have hwp_unfold : mergeAbsBackCore A₀ A₁ A ctx.edgeChildTys vb₀ vb₁ allIns =
        ITree.ITree.bind (vb₁ inVals₁) (fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
          ITree.ITree.bind (vb₀ ((A₀.allInSlotData ctx.edgeChildTys).map
            (fun (k, τ) =>
              lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
                (remapCons A₀.absId k, τ)))) (fun allOuts₀ =>
          let outTable := A₀.allOutSlotData.zip (allOuts₀.take A₀.allOutSlotData.length) ++ outTable₁
          ITree.ITree.ret ((A.allOutSlotData.map (lookupSlotDataVal outTable)) ++
            allOuts₀.drop A₀.allOutSlotData.length ++ allOuts₁.drop A₁.allOutSlotData.length))) := by
      dsimp only [mergeAbsBackCore, inVals₁, inTable, remapCons]
      have hedge_in : A.allInSlotData
          (fun pid cid =>
            if pid == A.absId then ctx.edgeChildTys A₀.absId cid ++ ctx.edgeChildTys A₁.absId cid
            else if cid == A.absId then ctx.edgeChildTys pid A₀.absId ++ ctx.edgeChildTys pid A₁.absId
            else ctx.edgeChildTys pid cid) =
          A.allInSlotData ctx'.edgeChildTys := by
        simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData]
        congr 1; exact flatMap_congr_mem fun pid hpid => by
          have hneA : pid ≠ A.absId := fun h => hnotA_A (h ▸ hpid)
          dsimp only [ctx', mergeWaitsCtx]
          simp [beq_false_of_ne hneA]
      rw [hedge_in]; rfl
    irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [hwp_unfold, LeanDev.ITree.Iris.wpWithFail_bind_eq]; iintro Hwp
    icases (extraInsEval_append ctx' A.absId extraIn₀ extraIn₁ ([] ++ inTable)).mp $$ HexIn with ⟨HexIn0, HexIn1⟩
    icases (extraShrEval_append extraShrIn₀ extraShrIn₁).mp $$ HexShrIn with ⟨HexShrIn0, HexShrIn1⟩
    icases (rawShrTokBag_append raw₀ raw₁).mp $$ Hraw with ⟨Hraw0, Hraw1⟩
    icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁ ls_in).mp $$ Hshr with ⟨Hshr0, Hshr1⟩
    have hcov0_sub : ∀ ℓ, (optQpSub (q₀ ℓ) (rem₁ ℓ)).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_ls ℓ (by
      rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;> simp_all [optQpAdd])
    have hcov1 : ∀ ℓ, (q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_ls ℓ (by
      rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;> simp_all [optQpAdd])
    obtain ⟨bm₁_rem, lm₀_rem, canc_mut, hp_bm1, hp_lm0, hp_bmA, hp_lmA⟩ := MergeAbs.slot_decomp hm
    have hlm_A_eq : allIns.take A.numLoansMut =
        (regionAbsLoanMutTys A).map (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      allIn_take_loansMut_eq ctx'.edgeChildTys A hnd_allInA hlen_in
    have hlm_1_eq : inVals₁.take A₁.numLoansMut =
        (regionAbsLoanMutTys A₁).map (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      rw [allIn_take_loansMut_eq ctx.edgeChildTys A₁ hnd_allIn₁ hlen_in1]
      refine List.map_congr_left fun p hp => ?_
      have hmem1 : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ A₁.allInSlotData ctx.edgeChildTys := by
        simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.mem_append]
        exact .inl (.inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [loansMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)))
      rw [lookupSlotDataVal_zip_map hnd_allIn₁ hmem1]
    irevert Hmut; rw [hlm_A_eq]; iintro Hmut
    icases (absMutLoanInputsNested_perm (ctx := ctx) hp_lmA (by simp)) $$ Hmut with
      ⟨%hvs_lm, %ns_lm, %⟨hlen_lm, hp_zip_lm⟩, Hmut_perm, Hres_lm_back⟩
    have hvs_lm_eq : hvs_lm = (lm₀_rem ++ regionAbsLoanMutTys A₁).map
        (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      list_map_of_zip_perm hlen_lm hp_zip_lm
    irevert Hmut_perm; rw [hvs_lm_eq, List.map_append]; iintro Hmut_perm
    icases (absMutLoanInputsNested_append_elim (ctx := ctx) (by simp)) $$ Hmut_perm with
      ⟨%ns_lm0, %ns_lm1, Hmut_lm0, Hmut_lm1, Hres_lm_app⟩
    irevert Hmut_lm1; rw [← hlm_1_eq]; iintro Hmut_lm1
    have hpl_A_eq : (allIns.drop A.numLoansMut).take A.projLoansData.length =
        A.projLoansData.map (lookupSlotDataVal inTable) :=
      allIn_drop_loansMut_take_projLoans ctx'.edgeChildTys A hnd_allInA hlen_in
    have hpl_1_eq : (inVals₁.drop A₁.numLoansMut).take A₁.projLoansData.length =
        A₁.projLoansData.map (lookupSlotDataVal inTable) := by
      rw [allIn_drop_loansMut_take_projLoans ctx.edgeChildTys A₁ hnd_allIn₁ hlen_in1]
      refine List.map_congr_left fun k hk => ?_
      rw [lookupSlotDataVal_zip_map hnd_allIn₁ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, hk])]
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
      cases r with
      | projLoans σ τ R =>
        simp only [LLBCSharp.AbsProj.projLoansSlotData?] at hr
        cases hg : giveBackDataTy? R τ <;> simp [hg] at hr
        rcases hr with ⟨rfl, rfl⟩; rfl
      | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr
    have hppl_A_eq : (allIns.drop A.numInSlots).take A.pendingProjLoansData.length =
        (A₀.pendingProjLoansData.map (lookupSlotDataVal inTable)) ++ (A₁.pendingProjLoansData.map (lookupSlotDataVal inTable)) := by
      rw [allIn_drop_numInSlots_take_pending ctx'.edgeChildTys A hnd_allInA hlen_in, hpend_eq.1, List.map_append]
    have hppl_1_eq : (inVals₁.drop A₁.numInSlots).take A₁.pendingProjLoansData.length =
        A₁.pendingProjLoansData.map (lookupSlotDataVal inTable) := by
      rw [allIn_drop_numInSlots_take_pending ctx.edgeChildTys A₁ hnd_allIn₁ hlen_in1]
      refine List.map_congr_left fun k hk => ?_
      rw [lookupSlotDataVal_zip_map hnd_allIn₁ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, hk])]
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
      cases r with
      | pendingProjLoans ℓ τ R =>
        simp only [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr
        cases hg : giveBackDataTy? R τ <;> simp [hg] at hr
        rcases hr with ⟨rfl, rfl⟩; rfl
      | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr
    irevert Hpend; rw [hppl_A_eq]; iintro Hpend
    ihave Hpend_c := (absPendingProjInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun ℓ _ _ _ v shr => by
      simp [ctx', mergeWaitsCtx]) $$ Hpend
    icases (absPendingProjInputs_merge_step γt ctx hm (by simp) (by simp)) $$ Hpend_c with
      ⟨Hpend0, Hpend1⟩
    irevert Hpend1; rw [← hppl_1_eq]; iintro Hpend1
    have hch_1_eq : inVals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) =
        (A₁.waitsOn.flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
          (LLBCSharp.SlotKey.childOut pid A.absId i, t)).map (lookupSlotDataVal inTable) := by
      rw [allIn_drop_childOut ctx.edgeChildTys A₁ hnd_allIn₁ hlen_in1]
      have hsub_1 : ((A₁.childOutSlotData ctx.edgeChildTys).map
            (lookupSlotDataVal ((A₁.allInSlotData ctx.edgeChildTys).zip inVals₁))) =
          (A₁.childOutSlotData ctx.edgeChildTys).map
            (fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ)) :=
        List.map_congr_left fun k hk => by
          dsimp only [inVals₁]
          exact lookupSlotDataVal_zip_map
            (f := fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
            hnd_allIn₁ (by simp [LLBCSharp.RegionAbs.allInSlotData, hk])
      rw [hsub_1]
      dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
      rw [map_flatMap_eq, map_flatMap_eq]
      refine flatMap_congr_mem fun pid hpid => ?_
      have hneA : pid ≠ A.absId := fun h => hnotA₁ (h ▸ hpid)
      have ⟨_, he0⟩ := hw1_cons pid hpid
      have hct : ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A₁.absId := by
        dsimp only [ctx', mergeWaitsCtx]
        rw [beq_false_of_ne hneA, beq_self_eq_true]
        simp only [Bool.false_eq_true, ↓reduceIte, he0, List.nil_append]
      rw [hct, map_mapIdx_eq, map_mapIdx_eq]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_mapIdx]
      congr 1; congr 1
      dsimp only [remapCons]
      simp only [beq_self_eq_true, ↓reduceIte]
    have hch_A_eq : allIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
        ((A₀.waitsOn.flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
            (LLBCSharp.SlotKey.childOut pid A.absId i, t)).map (lookupSlotDataVal inTable)) ++
          (inVals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length)) := by
      rw [allIn_drop_childOut ctx'.edgeChildTys A hnd_allInA hlen_in, hch_1_eq]
      dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
      rw [hwaits_eq, List.flatMap_append, List.map_append]
    have hch_len0 : ((A₀.waitsOn.flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
            (LLBCSharp.SlotKey.childOut pid A.absId i, t)).map (lookupSlotDataVal inTable)).length =
        (A₀.waitsOn.flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
          (LLBCSharp.SlotKey.childOut pid A.absId i, t)).length := List.length_map ..
    irevert Hch; rw [hch_A_eq, hwaits_eq]; iintro Hch
    icases (absChildOutInputs_append ctx' A.absId (ws₀ := A₀.waitsOn) (ws₁ := A₁.waitsOn) hch_len0).mp $$ Hch with
      ⟨Hch0_c, Hch1_c⟩
    ihave Hch1 : absChildOutInputs ctx A₁.absId A₁.waitsOn
        (inVals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length)) $$ [Hch1_c]
    · iapply (absChildOutInputs_congr_edge (c₀ := ctx') (c₁ := ctx) (k₀ := A.absId) (k₁ := A₁.absId)
        fun pid hpid => by
        have hneA : pid ≠ A.absId := fun h => hnotA₁ (h ▸ hpid)
        have ⟨hnc, he0⟩ := hw1_cons pid hpid
        refine ⟨by dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hneA, beq_self_eq_true]; simp [he0],
          fun _ => by dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hneA, beq_self_eq_true]; simp [hnc]⟩) $$ Hch1_c
    ihave Hch_s_all : (absChildOutShrInputs ctx' A.absId A₀.waitsOn ∗
        absChildOutShrInputs ctx' A.absId A₁.waitsOn) $$ [Hch_s]
    · iapply (absChildOutShrInputs_append ctx' A.absId A₀.waitsOn A₁.waitsOn).mp $$ Hch_s
    icases Hch_s_all with ⟨Hch_s0_c, Hch_s1_c⟩
    ihave Hch_s0 : absChildOutShrInputs ctx A₀.absId A₀.waitsOn $$ [Hch_s0_c]
    · iapply (absChildOutShrInputs_congr_edge (c₀ := ctx') (c₁ := ctx) (k₀ := A.absId) (k₁ := A₀.absId)
        fun pid hpid => by
        have hneA : pid ≠ A.absId := fun h => hnotA₀ (h ▸ hpid)
        have ⟨hmc, _⟩ := hw0_cons pid hpid
        dsimp only [ctx', mergeWaitsCtx]
        rw [beq_false_of_ne hneA, beq_self_eq_true]
        simp only [Bool.false_eq_true, ↓reduceIte, hmc]; exact .rfl) $$ Hch_s0_c
    ihave Hch_s1 : absChildOutShrInputs ctx A₁.absId A₁.waitsOn $$ [Hch_s1_c]
    · iapply (absChildOutShrInputs_congr_edge (c₀ := ctx') (c₁ := ctx) (k₀ := A.absId) (k₁ := A₁.absId)
        fun pid hpid => by
        have hneA : pid ≠ A.absId := fun h => hnotA₁ (h ▸ hpid)
        have ⟨hnc, _⟩ := hw1_cons pid hpid
        dsimp only [ctx', mergeWaitsCtx]
        rw [beq_false_of_ne hneA, beq_self_eq_true]
        simp only [Bool.false_eq_true, ↓reduceIte, hnc]; exact .rfl) $$ Hch_s1_c
    obtain ⟨U_ps0, U_ps1, hps1, hps2, hps3⟩ := absProjShr_merge_step_core (GF := GF) (γt := γt) (S_sym := S_sym) hm
    icases hps1 $$ Hpsi with ⟨HUps0, Hpsi1⟩
    obtain ⟨U_pm0, hpm1, hpm_cont1⟩ := absProjMut_merge_step_core (GF := GF) hm hnoUncancProj hdisjProjBorrows
      huniqProjCancel hnd_proj₀ hnd_allInA hnd_out₀ hnd_out₁ hlen_in
    icases hpm1 $$ Hpmut with ⟨HUpm0, Hpmut1⟩
    irevert Hpmut1; rw [← hpl_1_eq]; iintro Hpmut1
    have hexIn1_eq : extraInsEval (GF := GF) ctx' A.absId extraIn₁ ([] ++ inTable) =
        extraInsEval ctx A₁.absId extraIn₁ (tbl₁ ++ (A₁.allInSlotData ctx.edgeChildTys).zip inVals₁) := by
      induction extraIn₁ with
      | nil => rfl
      | cons p ps ih =>
        have hp_w := hin₁ p List.mem_cons_self
        have ih' := ih (fun q hq => hin₁ q (List.mem_cons_of_mem _ hq))
        dsimp only [extraInsEval, List.foldr_cons]
        change iprop(p.2 (extractChildVals ctx'.edgeChildTys p.1 A.absId ([] ++ inTable)) ∗
            extraInsEval ctx' A.absId ps ([] ++ inTable)) =
          iprop(p.2 (extractChildVals ctx.edgeChildTys p.1 A₁.absId _) ∗
            extraInsEval ctx A₁.absId ps _)
        rw [ih']
        have hneA : p.1 ≠ A.absId := fun h => hnotA₁ (h ▸ hp_w)
        have ⟨_, he0⟩ := hw1_cons p.1 hp_w
        have hct : ctx'.edgeChildTys p.1 A.absId = ctx.edgeChildTys p.1 A₁.absId := by
          dsimp only [ctx', mergeWaitsCtx]
          rw [beq_false_of_ne hneA, beq_self_eq_true]
          simp only [Bool.false_eq_true, ↓reduceIte, he0, List.nil_append]
        congr 1
        dsimp only [extractChildVals]
        rw [hct, List.nil_append]
        refine congrArg p.2 (List.ext_getElem (by simp) fun i hi1 hi2 => by
          have hi_lt : i < (ctx.edgeChildTys p.1 A₁.absId).length := by simpa using hi1
          simp only [List.getElem_map, List.getElem_mapIdx]
          have hmem_slot : (LLBCSharp.SlotKey.childOut p.1 A₁.absId i, (ctx.edgeChildTys p.1 A₁.absId)[i]) ∈
              A₁.allInSlotData ctx.edgeChildTys := by
            simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
              List.mem_append, List.mem_flatMap, List.mem_mapIdx]
            exact .inr ⟨p.1, hp_w, i, hi_lt, rfl⟩
          rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj₁ e he p.1 hp_w j)]
          dsimp only [inVals₁]
          rw [lookupSlotDataVal_zip_map
            (f := fun (k, τ) => lookupSlotDataVal inTable (remapCons A₁.absId k, τ))
            hnd_allIn₁ hmem_slot]
          dsimp only [remapCons]
          simp only [beq_self_eq_true, ↓reduceIte])
    irevert HexIn1; rw [hexIn1_eq]; iintro HexIn1
    imod Hfun₁ $$ %inVals₁ %ns_lm1 %Φ_panic %(fun allOuts₁ => ITree.Iris.wpMWithFail M Φ_panic
        (let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
         let outTable₁ := A₁.allOutSlotData.zip outVals₁
         let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
         ITree.ITree.bind (vb₀ ((A₀.allInSlotData ctx.edgeChildTys).map
           (fun (k, τ) =>
             lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
               (remapCons A₀.absId k, τ)))) fun allOuts₀ =>
         let outTable := A₀.allOutSlotData.zip (allOuts₀.take A₀.allOutSlotData.length) ++ outTable₁
         ITree.ITree.ret ((A.allOutSlotData.map (lookupSlotDataVal outTable)) ++
           allOuts₀.drop A₀.allOutSlotData.length ++ allOuts₁.drop A₁.allOutSlotData.length)) Ψ)
      %ls_in %⟨hlen_in1, hnd_ls, hcov1⟩ Hwp Hmut_lm1 Hpmut1 Hpend1 Hch1 Hch_s1 Hpm1 Hres1 HexIn1 HexShrIn1 Hshr1 Hraw1 Hpsh1 Hpsi1 with
      ⟨%allOuts₁, %ls_o1, %⟨hlen_o1, hnd_o1, hcov_o1⟩, Hwp₁, Hbm1, Hpout1, Hpend_o1, HresLoan1, Hrem1, HremShr1, Hshr_o1, Hpso1, Hextra1, HexShrOut1⟩
    have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
      by_cases hc : A.containsTopBorrowShrRes ℓ = Bool.true <;> simp [keep₁, hc] at hs
      exact hcov_o1 ℓ hs
    have hcov_rem1 : ∀ ℓ, (rem₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
      by_cases hc : A.containsTopBorrowShrRes ℓ = Bool.true <;> simp [rem₁, hc] at hs
      exact hcov_o1 ℓ hs
    irevert Hshr_o1; rw [hf1_eq]; iintro Hshr_o1
    icases (shrTokBag_add γt L S keep₁ rem₁ ls_o1).mp $$ Hshr_o1 with ⟨Hkeep, Hrem1_tok⟩
    ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁)
        (mergeLoans ls_in ls_o1) $$ [Hshr0 Hrem1_tok]
    · iapply (shrTokBag_merge_local hnd_ls hnd_o1 hcov0_sub hcov_rem1); iframe Hshr0 Hrem1_tok
    have hle0 : ∀ ℓ, optQpLe (q₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁ ℓ) :=
      fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_local _ _
    icases (shrTokBag_split_le γt L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hshr0_full, _⟩
    have hcov0 : ∀ ℓ, (q₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := fun ℓ hs => by
      have h := optQpLe_isSome (hle0 ℓ) hs
      rw [FracMap.add_apply] at h
      cases h1 : rem₁ ℓ with
      | none =>
        rw [h1, optQpAdd_none_right] at h
        exact mem_mergeLoans.mpr (.inl (hcov0_sub ℓ (by rw [h1]; exact h)))
      | some _ =>
        exact mem_mergeLoans.mpr (.inr (hcov_rem1 ℓ (by simp [h1])))
    let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
    let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
    let outTable₁ := A₁.allOutSlotData.zip outVals₁
    let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
    let fullTbl := cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable
    let inVals₀ := (A₀.allInSlotData ctx.edgeChildTys).map
      (fun (k, τ) => lookupSlotDataVal fullTbl (remapCons A₀.absId k, τ))
    have hlen_out1 : outVals₁.length = A₁.allOutSlotData.length := by
      rw [List.length_take, hlen_o1]; exact Nat.min_eq_left (Nat.le_add_right _ _)
    have hlen_out1_np : (outVals₁.take A₁.outSlotData.length).length = A₁.outSlotData.length := by
      rw [List.length_take, hlen_out1]
      exact Nat.min_eq_left (by simp [LLBCSharp.RegionAbs.allOutSlotData])
    have hlen_in0 : inVals₀.length = (A₀.allInSlotData ctx.edgeChildTys).length := List.length_map ..
    obtain ⟨U_pm1, hpm2, hpm_cont0⟩ := hpm_cont1 outVals₁ hlen_out1
    have hpout1_eq : (allOuts₁.take A₁.allOutSlotData.length).take A₁.numOutSlots = outVals₁.take A₁.numOutSlots := rfl
    irevert Hpout1; rw [hpout1_eq]; iintro Hpout1
    icases hpm2 $$ [HUpm0 Hpout1] with ⟨Hpmut0, HUpm1⟩
    · iframe HUpm0 Hpout1
    have hpl_0_eq : (inVals₀.drop A₀.numLoansMut).take A₀.projLoansData.length =
        A₀.projLoansData.map (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)) := by
      rw [allIn_drop_loansMut_take_projLoans ctx.edgeChildTys A₀ hnd_allIn₀ hlen_in0]
      refine List.map_congr_left fun k hk => ?_
      rw [lookupSlotDataVal_zip_map hnd_allIn₀ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, hk])]
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
      cases r with
      | projLoans σ τ R =>
        simp only [LLBCSharp.AbsProj.projLoansSlotData?] at hr
        cases hg : giveBackDataTy? R τ <;> simp [hg] at hr
        rcases hr with ⟨rfl, rfl⟩
        exact merge_nonPend_symProj_eq hlen_out1
      | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr
    irevert Hpmut0; rw [← hpl_0_eq]; iintro Hpmut0
    icases hps2 $$ [HUps0 Hpso1] with ⟨Hpsi0, HUps1⟩
    · iframe HUps0 Hpso1
    have hno_canc_in_out1 : ∀ (k : LLBCSharp.SlotKey × DataTy),
        k ∈ (cancelProjOutTable A₀ A₁ outTable₁).map Prod.fst →
        ∃ σ R, k.1 = LLBCSharp.SlotKey.symProj σ R := fun k hk => by
      obtain ⟨⟨k', v⟩, hp, rfl⟩ := List.mem_map.mp hk
      dsimp only [cancelProjOutTable] at hp
      obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hp
      cases q with
      | projLoans σ τ₀ R₀ =>
        dsimp only at hq
        cases hg : giveBackDataTy? R₀ τ₀ <;> simp only [hg] at hq
        · cases hq
        · split at hq
          · cases hq; exact ⟨σ, R₀, rfl⟩
          · cases hq
      | _ => cases hq
    have hbm1_eq : (allOuts₁.take A₁.allOutSlotData.length).take A₁.numBorrowsMut =
        (regionAbsBorrowMutTys A₁).map (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      allOut_take_borrowsMut_eq A₁ hnd_out₁ hlen_out1
    irevert Hbm1; rw [hbm1_eq, absMutBorrowOutputsNested_eq_listZipSep (by simp)]; iintro Hbm1
    ihave Hbm1' := (listZipSep_map_perm (mutBorrowAtom γt L ctx)
      (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) hp_bm1) $$ Hbm1
    irevert Hbm1'; rw [List.map_append]; iintro Hbm1'
    icases (listZipSep_append (mutBorrowAtom γt L ctx) (by simp)).mp $$ Hbm1' with
      ⟨Hbm1_rem, Hcanc⟩
    have hcanc_eq : canc_mut.map (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
        canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      refine List.map_congr_left fun p hp => ?_
      have hp1 := hp_bm1.symm.subset (List.mem_append_right _ hp)
      have hp_out : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ A₁.outSlotData := by
        simp only [LLBCSharp.RegionAbs.outSlotData, List.mem_append]
        exact .inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp1, rfl⟩, rfl⟩)
      have hout1_split : outTable₁ = outTable₁_nonPend ++
          A₁.pendingProjBorrowsData.zip (outVals₁.drop A₁.outSlotData.length) := by
        dsimp only [outTable₁, outTable₁_nonPend, LLBCSharp.RegionAbs.allOutSlotData]
        conv => lhs; rhs; rw [← List.take_append_drop A₁.outSlotData.length outVals₁]
        exact List.zip_append hlen_out1_np.symm
      have hmem_np : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ outTable₁_nonPend.map Prod.fst := by
        rw [List.map_fst_zip (Nat.le_of_eq hlen_out1_np.symm)]; exact hp_out
      rw [hout1_split, lookupSlotDataVal_append_of_mem_fst _ _ hmem_np]
      symm
      rw [show fullTbl = cancelProjOutTable A₀ A₁ outTable₁ ++ (outTable₁_nonPend ++ inTable) from List.append_assoc ..]
      rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
        obtain ⟨σ, R, hs⟩ := hno_canc_in_out1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [congrArg Prod.fst heq] at hs; cases hs]
      exact lookupSlotDataVal_append_of_mem_fst _ _ hmem_np
    irevert Hcanc; rw [hcanc_eq]; iintro Hcanc
    icases (mutBorrow_canc_to_loanInputs (by simp)) $$ Hcanc with ⟨%ns_canc, Hmut_canc⟩
    have hlm0_eq : lm₀_rem.map (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
        lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      refine List.map_congr_left fun p hp => Eq.symm ?_
      have hp_A : A.containsLoanMut p.1 = Bool.true :=
        regionAbsLoanMutTys_containsLoanMut (hp_lmA.symm.subset (List.mem_append_left _ hp))
      have hp_0 : A₀.containsLoanMut p.1 = Bool.true :=
        regionAbsLoanMutTys_containsLoanMut (hp_lm0.symm.subset (List.mem_append_left _ hp))
      have hnb1 : A₁.containsBorrowMut p.1 = Bool.false := by
        cases hc : A₁.containsBorrowMut p.1
        · rfl
        · have hf := (hnoUncanc p.1 hp_0 hc).1; rw [hp_A] at hf; cases hf
      rw [show fullTbl = cancelProjOutTable A₀ A₁ outTable₁ ++ (outTable₁_nonPend ++ inTable) from List.append_assoc ..,
        lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
          obtain ⟨σ, R, hs⟩ := hno_canc_in_out1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rw [congrArg Prod.fst heq] at hs; cases hs]
      refine lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_
      have hq_mem : q.1 ∈ A₁.outSlotData :=
        (List.map_fst_zip (Nat.le_of_eq hlen_out1_np.symm)) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
      simp only [LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hq_mem
      rcases hq_mem with hbm | hpb
      · obtain ⟨⟨ℓ'', τ''⟩, hm_b, h1⟩ := List.mem_map.mp hbm
        rw [← h1] at heq; injection heq with h1' _; injection h1' with hl
        rw [borrowsMutData_eq_map, List.mem_map] at hm_b
        obtain ⟨r, hr, hre⟩ := hm_b; cases hre
        have hbm1 : A₁.containsBorrowMut r.1 = Bool.true := regionAbsBorrowMutTys_containsBorrowMut hr
        rw [← hl] at hnb1; rw [hbm1] at hnb1; cases hnb1
      · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
        cases r with
        | projBorrows _ _ _ =>
          simp only [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
          obtain ⟨_, _, hr_eq⟩ := Option.map_eq_some_iff.mp hr
          have hf := congrArg Prod.fst heq
          rw [← hr_eq] at hf; cases hf
        | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
    have hinVals₀_unfold : inVals₀ = (A₀.allInSlotData ctx.edgeChildTys).map (fun (k, τ) =>
        lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ inTable)
          (match k with
           | .childOut p c idx => if c == A₀.absId then .childOut p A.absId idx else .childOut p c idx
           | k => k, τ)) := rfl
    have hinVals₀_loan : ∀ p ∈ regionAbsLoanMutTys A₀,
        lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) =
        lookupSlotDataVal (A₀.allInSlotData ctx.edgeChildTys |>.zip inVals₀)
          (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) := fun p hp => by
      have hmem0 : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ A₀.allInSlotData ctx.edgeChildTys := by
        simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.mem_append]
        exact .inl (.inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [loansMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)))
      dsimp only [inVals₀]
      exact (lookupSlotDataVal_zip_map
        (f := fun (k, τ) => lookupSlotDataVal fullTbl (remapCons A₀.absId k, τ))
        hnd_allIn₀ hmem0).symm
    have htake_lm0 : inVals₀.take A₀.numLoansMut =
        (regionAbsLoanMutTys A₀).map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      rw [allIn_take_loansMut_eq ctx.edgeChildTys A₀ hnd_allIn₀ hlen_in0]
      exact List.map_congr_left fun p hp => (hinVals₀_loan p hp).symm
    irevert Hmut_lm0; rw [hlm0_eq]; iintro Hmut_lm0
    icases (absMutLoanInputsNested_append_intro (ctx := ctx) (slots₀ := lm₀_rem) (slots₁ := canc_mut)
      (hvs₀ := lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
      (hvs₁ := canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
      (by rw [List.length_map])) $$ [Hmut_lm0 Hmut_canc] with ⟨Hmut_app0, Hres_app0⟩
    · iframe Hmut_lm0 Hmut_canc
    irevert Hmut_app0; rw [← List.map_append]; iintro Hmut_app0
    icases (absMutLoanInputsNested_perm (ctx := ctx) hp_lm0.symm
      (hvs := (lm₀_rem ++ canc_mut).map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
      (by simp only [List.length_append, List.length_map])) $$ Hmut_app0 with
      ⟨%hvs_0, %ns₀, %⟨hlen_0, hp_zip_0⟩, Hmut0, Hres_back0⟩
    have hvs0_eq : hvs_0 = (regionAbsLoanMutTys A₀).map
        (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      list_map_of_zip_perm hlen_0 hp_zip_0
    irevert Hmut0; rw [hvs0_eq, ← htake_lm0]; iintro Hmut0
    have hppl_0_eq : (inVals₀.drop A₀.numInSlots).take A₀.pendingProjLoansData.length =
        A₀.pendingProjLoansData.map (lookupSlotDataVal inTable) :=
      mergeAbsWaits_hppl_0_eq hnd_allIn₀ hlen_in0 hinVals₀_unfold
        (fun k hk => hno_canc_in_out1 k hk)
        (List.map_fst_zip (Nat.le_of_eq hlen_out1_np.symm))
    irevert Hpend0; rw [← hppl_0_eq]; iintro Hpend0
    have hch_0_eq : inVals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length) =
        (A₀.waitsOn.flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
          (LLBCSharp.SlotKey.childOut pid A.absId i, t)).map (lookupSlotDataVal inTable) := by
      rw [mergeAbsWaits_hch_0_eq hnd_allIn₀ hlen_in0 hinVals₀_unfold
        (fun k hk => hno_canc_in_out1 k hk)
        (List.map_fst_zip (Nat.le_of_eq hlen_out1_np.symm))]
      dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
      rw [map_flatMap_eq, map_flatMap_eq]
      refine flatMap_congr_mem fun pid hpid => ?_
      have hneA : pid ≠ A.absId := fun h => hnotA₀ (h ▸ hpid)
      have ⟨_, he1⟩ := hw0_cons pid hpid
      have hct : ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A₀.absId := by
        dsimp only [ctx', mergeWaitsCtx]
        rw [beq_false_of_ne hneA, beq_self_eq_true]
        simp only [Bool.false_eq_true, ↓reduceIte, he1, List.append_nil]
      rw [hct, map_mapIdx_eq, map_mapIdx_eq]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_mapIdx]
      congr 1; congr 1
      simp only [beq_self_eq_true, ↓reduceIte]
    ihave Hch0 : absChildOutInputs ctx A₀.absId A₀.waitsOn
        (inVals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length)) $$ [Hch0_c]
    · rw [hch_0_eq]
      iapply (absChildOutInputs_congr_edge (c₀ := ctx') (c₁ := ctx) (k₀ := A.absId) (k₁ := A₀.absId)
        fun pid hpid => by
        have hneA : pid ≠ A.absId := fun h => hnotA₀ (h ▸ hpid)
        have ⟨hmc, he1⟩ := hw0_cons pid hpid
        refine ⟨by dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hneA, beq_self_eq_true]; simp [he1],
          fun _ => by dsimp only [ctx', mergeWaitsCtx]; rw [beq_false_of_ne hneA, beq_self_eq_true]; simp [hmc]⟩) $$ Hch0_c
    have hexIn0_eq : extraInsEval (GF := GF) ctx' A.absId extraIn₀ ([] ++ inTable) =
        extraInsEval ctx A₀.absId extraIn₀ (tbl₀ ++ (A₀.allInSlotData ctx.edgeChildTys).zip inVals₀) :=
      mergeAbsWaits_hexIn0_eq hnotA₀ hin₀ hw0_cons hdisj₀ hnd_allIn₀ hinVals₀_unfold
        (fun k hk => hno_canc_in_out1 k hk)
        (List.map_fst_zip (Nat.le_of_eq hlen_out1_np.symm))
    irevert HexIn0; rw [hexIn0_eq]; iintro HexIn0
    irevert Hwp₁; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]; iintro Hwp₁
    imod Hfun₀ $$ %inVals₀ %ns₀ %Φ_panic %(fun allOuts₀ => ITree.Iris.wpMWithFail M Φ_panic
        (let outTable := A₀.allOutSlotData.zip (allOuts₀.take A₀.allOutSlotData.length) ++ outTable₁
         ITree.ITree.ret ((A.allOutSlotData.map (lookupSlotDataVal outTable)) ++
           allOuts₀.drop A₀.allOutSlotData.length ++ allOuts₁.drop A₁.allOutSlotData.length)) Ψ)
      %(mergeLoans ls_in ls_o1) %⟨hlen_in0, mergeLoans_nodup hnd_ls hnd_o1, hcov0⟩
        Hwp₁ Hmut0 Hpmut0 Hpend0 Hch0 Hch_s0 Hpm0 Hres0 HexIn0 HexShrIn0 Hshr0_full Hraw0 Hpsh0 Hpsi0 with
      ⟨%allOuts₀, %ls_o0, %⟨hlen_o0, hnd_o0, hcov_o0⟩, Hwp₀, Hbm0, Hpout0, Hpend_o0, HresLoan0, Hrem0, HremShr0, Hshr_o0, Hpso0, Hextra0, HexShrOut0⟩
    let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
    let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
    let outTable₀ := A₀.allOutSlotData.zip outVals₀
    let outTable := outTable₀ ++ outTable₁
    let allOuts_A := (A.allOutSlotData.map (lookupSlotDataVal outTable)) ++ childVals₀ ++ childVals₁
    have hlen_out0 : outVals₀.length = A₀.allOutSlotData.length := by
      rw [List.length_take, hlen_o0]; exact Nat.min_eq_left (Nat.le_add_right _ _)
    have hlen_ch0 : childVals₀.length = (ctx.childTys A₀.absId).length := by
      rw [List.length_drop, hlen_o0]; omega
    have hlen_ch1 : childVals₁.length = (ctx.childTys A₁.absId).length := by
      rw [List.length_drop, hlen_o1]; omega
    have hlen_allA : allOuts_A.length = A.allOutSlotData.length + (ctx'.childTys A.absId).length := by
      simp [allOuts_A, hct_A_eq, List.length_append, List.length_map, hlen_ch0, hlen_ch1]
    have htake_allA : allOuts_A.take A.allOutSlotData.length = A.allOutSlotData.map (lookupSlotDataVal outTable) := by
      have h : allOuts_A = (A.allOutSlotData.map (lookupSlotDataVal outTable)) ++ (childVals₀ ++ childVals₁) :=
        List.append_assoc ..
      rw [h, List.take_left' (by simp [List.length_map])]
    have hdrop_allA : allOuts_A.drop A.allOutSlotData.length = childVals₀ ++ childVals₁ := by
      have h : allOuts_A = (A.allOutSlotData.map (lookupSlotDataVal outTable)) ++ (childVals₀ ++ childVals₁) :=
        List.append_assoc ..
      rw [h, List.drop_left' (by simp [List.length_map])]
    irevert Hwp₀; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro Hwp₀
    imod Hwp₀ with HΨ
    imodintro
    iexists allOuts_A, mergeLoans ls_o0 ls_o1
    isplitl []
    · ipureintro; refine ⟨hlen_allA, mergeLoans_nodup hnd_o0 hnd_o1, fun ℓ hs => mem_mergeLoans.mpr ?_⟩
      rw [FracMap.add_apply] at hs
      cases h0 : f₀ ℓ <;> cases hk : keep₁ ℓ <;> simp only [optQpAdd, h0, hk, Option.isSome_some, Option.isSome_none] at hs
      · cases hs
      · exact Or.inr (hcov_keep ℓ (by simp [hk]))
      · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
      · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
    iframe HΨ
    isplitl [Hbm0 Hbm1_rem]
    · have hbm0_eq : (allOuts₀.take A₀.allOutSlotData.length).take A₀.numBorrowsMut =
          (regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable₀ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
        allOut_take_borrowsMut_eq A₀ hnd_out₀ hlen_out0
      irevert Hbm0; rw [hbm0_eq, absMutBorrowOutputsNested_eq_listZipSep (by simp)]; iintro Hbm0
      have hcon₀ : (regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable₀ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
          (regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
        refine List.map_congr_left fun p hp => Eq.symm (lookupSlotDataVal_append_of_mem_fst _ _ ?_)
        rw [List.map_fst_zip (by simp [hlen_out0])]
        simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append]
        exact .inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))
      have hcon₁ : bm₁_rem.map (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
          bm₁_rem.map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
        refine List.map_congr_left fun p hp => Eq.symm (lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_)
        rcases outTable_mem_fst_cases A₀ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) with
          ⟨ℓ', d_q, hqk⟩ | ⟨_, _, _, _, _, hqk, _⟩ | ⟨_, _, _, hqk⟩
        · rw [hqk] at heq; injection heq with h1 _; injection h1 with hl
          have hq_mem : (LLBCSharp.SlotKey.loan ℓ', d_q) ∈ A₀.allOutSlotData :=
            hqk ▸ (List.of_mem_zip hq).1
          simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hq_mem
          rcases hq_mem with (hbm | hpb) | hppb
          · obtain ⟨⟨ℓ'', τ''⟩, hm, h1⟩ := List.mem_map.mp hbm
            cases h1; rw [borrowsMutData_eq_map, List.mem_map] at hm
            obtain ⟨r, hr, hre⟩ := hm; cases hre
            exact hdisjBm r hr p (hp_bm1.symm.subset (List.mem_append_left _ hp)) hl
          · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
            cases r with | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
          · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hppb
            cases r with | pendingProjBorrows _ _ _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr | _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
        · rw [hqk] at heq; cases heq
        · rw [hqk] at heq; cases heq
      irevert Hbm0 Hbm1_rem; rw [hcon₀, hcon₁]; iintro Hbm0 Hbm1_rem
      have hbmA_eq : (allOuts_A.take A.allOutSlotData.length).take A.numBorrowsMut =
          (regionAbsBorrowMutTys A).map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
        rw [htake_allA, allOut_take_borrowsMut_eq A (List.nodup_append.mp hnd_allOutA).1 (List.length_map ..)]
        refine List.map_congr_left fun p hp => lookupSlotDataVal_zip_map hnd_allOutA (by
          simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append]
          exact .inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
            rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)))
      rw [hbmA_eq, absMutBorrowOutputsNested_eq_listZipSep (by simp)]
      iapply (listZipSep_map_perm (mutBorrowAtom γt L ctx')
        (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) hp_bmA.symm)
      rw [List.map_append]
      iapply (listZipSep_append (mutBorrowAtom γt L ctx') (by simp)).mpr
      isplitl [Hbm0]
      · rw [listZipSep_congr_elem (mutBorrowAtom γt L ctx') (mutBorrowAtom γt L ctx)
          (fun _ _ _ => by dsimp only [mutBorrowAtom, ctx', mergeWaitsCtx])]
        iexact Hbm0
      · rw [listZipSep_congr_elem (mutBorrowAtom γt L ctx') (mutBorrowAtom γt L ctx)
          (fun _ _ _ => by dsimp only [mutBorrowAtom, ctx', mergeWaitsCtx])]
        iexact Hbm1_rem
    isplitl [Hpout0 HUpm1]
    · have hpout0_eq : (allOuts₀.take A₀.allOutSlotData.length).take A₀.numOutSlots = outVals₀.take A₀.numOutSlots := rfl
      have hpoutA_eq : ((allOuts_A.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut =
          A.projBorrowsData.map (lookupSlotDataVal outTable) := by
        rw [htake_allA, ← outTable_map_projBorrows (List.nodup_append.mp hnd_allOutA).1 (List.length_map ..)]
        refine List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allOutA (by
          simp [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, hk])
      irevert Hpout0; rw [hpout0_eq]; iintro Hpout0; rw [hpoutA_eq]
      iapply (hpm_cont0 outVals₀ hlen_out0); iframe Hpout0 HUpm1
    isplitl [Hpend_o0 Hpend_o1]
    · have hpo0_eq : (allOuts₀.take A₀.allOutSlotData.length).drop A₀.numOutSlots =
          A₀.pendingProjBorrowsData.map (lookupSlotDataVal outTable) := by
        rw [allOut_drop_outSlots_eq A₀ hnd_allOut₀ hlen_out0]
        refine List.map_congr_left fun k hk => Eq.symm (lookupSlotDataVal_append_of_mem_fst _ _ ?_)
        rw [List.map_fst_zip (by simp [hlen_out0])]
        simp [LLBCSharp.RegionAbs.allOutSlotData, hk]
      have hpo1_eq : (allOuts₁.take A₁.allOutSlotData.length).drop A₁.numOutSlots =
          A₁.pendingProjBorrowsData.map (lookupSlotDataVal outTable) := by
        rw [allOut_drop_outSlots_eq A₁ hnd_allOut₁ hlen_out1]
        refine List.map_congr_left fun k hk => Eq.symm (lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_)
        rcases outTable_mem_fst_cases A₀ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) with
          ⟨_, _, hqk⟩ | ⟨_, _, _, _, _, hqk, _⟩ | ⟨_, _, _, hqk⟩
        · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
          cases r with | pendingProjBorrows _ _ _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr; rcases hr with ⟨_, _, rfl⟩; simp [hqk] at heq | _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
        · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
          cases r with | pendingProjBorrows _ _ _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr; rcases hr with ⟨_, _, rfl⟩; simp [hqk] at heq | _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
        · have hq0 : q.1 ∈ A₀.pendingProjBorrowsData := by
            have hm_z := (List.of_mem_zip hq).1
            simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hm_z
            rcases hm_z with (hbm | hpb) | hppb
            · exfalso; obtain ⟨r, _, hr⟩ := List.mem_map.mp hbm; rw [hqk] at hr; cases hr
            · exfalso; obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
              cases r with
              | projBorrows σ' τ' R' =>
                simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
                rcases hr with ⟨_, _, hr_eq⟩
                rw [← hr_eq] at hqk
                cases hqk
              | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
            · exact hppb
          have hnd_p : (A₀.pendingProjBorrowsData ++ A₁.pendingProjBorrowsData).Nodup := by
            rw [← hpend_eq.2]; exact (List.nodup_append.mp hnd_allOutA).2.1
          exact (List.nodup_append.mp hnd_p).2.2 q.1 hq0 k hk heq
      have hpoA_eq : (allOuts_A.take A.allOutSlotData.length).drop A.numOutSlots =
          (A₀.pendingProjBorrowsData.map (lookupSlotDataVal outTable)) ++
            (A₁.pendingProjBorrowsData.map (lookupSlotDataVal outTable)) := by
        rw [htake_allA, allOut_drop_outSlots_eq A hnd_allOutA (List.length_map ..), hpend_eq.2, List.map_append]
        congr 1
        · exact List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allOutA (by
            simp only [LLBCSharp.RegionAbs.allOutSlotData, hpend_eq.2, List.mem_append]
            exact .inr (by simp [hk]))
        · exact List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allOutA (by
            simp only [LLBCSharp.RegionAbs.allOutSlotData, hpend_eq.2, List.mem_append]
            exact .inr (by simp [hk]))
      irevert Hpend_o0 Hpend_o1; rw [hpo0_eq, hpo1_eq]; iintro Hpend_o0 Hpend_o1; rw [hpoA_eq]
      iapply (mergeAbsWaits_pendingProjOutputs_step hm hresLoan_indep)
      iframe Hpend_o0 Hpend_o1
    isplitl [HresLoan0 HresLoan1 Hres_lm_back Hres_lm_app Hres_app0 Hres_back0]
    · iapply (absNestedLoanResiduals_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => by
        simp [ctx', mergeWaitsCtx])
      ihave Hres_app0_in := Hres_back0 $$ HresLoan0
      ihave ⟨Hres_lm0, Hres_canc⟩ := Hres_app0 $$ Hres_app0_in
      ihave Hres_lm_step := Hres_lm_app $$ Hres_lm0
      ihave Hres_lm_in := Hres_lm_step $$ HresLoan1
      iapply Hres_lm_back; iexact Hres_lm_in
    isplitl [Hrem0 Hrem1]
    · rw [hdrop_allA, hconsA]
      have hlen_c0 : childVals₀.length = ((ctx.consumers A₀.absId).flatMap (ctx'.edgeChildTys A.absId)).length := by
        rw [hlen_ch0]; dsimp only [NestedResCtx.childTys]
        congr 1; exact flatMap_congr_mem fun c hc => by
          dsimp only [ctx', mergeWaitsCtx]; simp [he1_nil c hc]
      iapply (absChildOutOutputs_append ctx' A.absId (cs₀ := ctx.consumers A₀.absId)
        (cs₁ := ctx.consumers A₁.absId) hlen_c0).mpr
      isplitl [Hrem0]
      · iapply (absChildOutOutputs_congr_edge (c₀ := ctx) (c₁ := ctx') (p₀ := A₀.absId) (p₁ := A.absId)
          fun c hc => by
          refine ⟨by dsimp only [ctx', mergeWaitsCtx]; simp [he1_nil c hc],
            fun _ => by dsimp only [ctx', mergeWaitsCtx]; simp [hc]⟩) $$ Hrem0
      · iapply (absChildOutOutputs_congr_edge (c₀ := ctx) (c₁ := ctx') (p₀ := A₁.absId) (p₁ := A.absId)
          fun c hc => by
          have hnot₀ : c ∉ ctx.consumers A₀.absId := fun h => hnoBoth_cons c h hc
          refine ⟨by dsimp only [ctx', mergeWaitsCtx]; simp [he0_nil c hc],
            fun _ => by dsimp only [ctx', mergeWaitsCtx]; simp [hnot₀]⟩) $$ Hrem1
    isplitl [HremShr0 HremShr1]
    · rw [hconsA]
      iapply (absChildOutShrOutputs_append ctx' A.absId (ctx.consumers A₀.absId) (ctx.consumers A₁.absId)).mpr
      isplitl [HremShr0]
      · iapply (absChildOutShrOutputs_congr_edge (c₀ := ctx) (c₁ := ctx') (p₀ := A₀.absId) (p₁ := A.absId)
          fun c hc => by
          dsimp only [ctx', mergeWaitsCtx]; simp [hc]) $$ HremShr0
      · iapply (absChildOutShrOutputs_congr_edge (c₀ := ctx) (c₁ := ctx') (p₀ := A₁.absId) (p₁ := A.absId)
          fun c hc => by
          have hnot₀ : c ∉ ctx.consumers A₀.absId := fun h => hnoBoth_cons c h hc
          dsimp only [ctx', mergeWaitsCtx]; simp [hnot₀]) $$ HremShr1
    isplitl [Hshr_o0 Hkeep]; · iapply (shrTokBag_merge_local hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hshr_o0 Hkeep
    isplitl [Hpso0 HUps1]; · iapply hps3; iframe Hpso0 HUps1
    isplitl [Hextra0 Hextra1]
    · rw [hdrop_allA]
      iapply (extraOutsEval_merge_append hnoBoth_cons he0_nil he1_nil hout_cons₀ hout_cons₁ hlen_ch0).mpr
      iframe Hextra0 Hextra1
    · iapply (extraShrEval_append extraShrOuts₀ extraShrOuts₁).mpr; iframe HexShrOut0 HexShrOut1

end StateRelNestedHelpers

end LeanDev.LLBCSharp.IrisWP
