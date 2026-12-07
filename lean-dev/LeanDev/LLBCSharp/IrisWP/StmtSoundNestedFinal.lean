import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCall
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift

/-!
# Stage 1b Nested Call Bridges & Helpers (`StmtSoundNestedFinal`)

Companion module to `StmtSoundNested` and `StmtSoundNestedCall` implementing:
1. `NestedResCtx` congruence (`OwnAbsEntryNested.congr_ctx_on`, `OwnAbsListNested.congr_ctx_on`).
2. Amendment E bridges from `(ConcreteAbsInterpOuterNestedG, ConcreteAbsInterpPipeG,
   ConcreteAbsInterpMainNestedG)` to `OwnAbsEntryNested` and structural helpers for
   `StmtSoundNestedExec`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `NestedResCtx` Congruence & Small Override Helpers -/

section NestedCtxCongr

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_congr_ctx {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {c₀ c₁ : NestedResCtx GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → c₁.resBor p.1 = c₀.resBor p.1) →
      absMutBorrowOutputsNested (GF := GF) γt L c₀ slots hvs ⊢
        absMutBorrowOutputsNested γt L c₁ slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsNested]
    have htl := absMutBorrowOutputsNested_congr_ctx (γt := γt) (L := L)
      (c₀ := c₀) (c₁ := c₁) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      rw [h (ℓ, τ) List.mem_cons_self hn]
      exact BI.sep_mono .rfl htl
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_mono .rfl htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_congr_ctx {c₀ c₁ : NestedResCtx GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → c₁.resLoan p.1 = c₀.resLoan p.1) →
      absNestedLoanResiduals (GF := GF) c₀ slots hvs nestedIns =
        absNestedLoanResiduals c₁ slots hvs nestedIns
  | [], [], [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns, h => by
    dsimp only [absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => rfl
      | cons hd tl =>
        dsimp only
        rw [h (ℓ, τ) List.mem_cons_self hn,
          absNestedLoanResiduals_congr_ctx (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_congr_ctx (fun p hp => h p (List.mem_cons_of_mem _ hp))
  | _ :: _, [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | [], [], _ :: _, _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_congr_ctx {γt : LLBC.ThreadId} {c₀ c₁ : NestedResCtx GF}
    {ps : List AbsProj} :
    ∀ {hvs : List DataVal},
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ ps → c₁.resBor ℓ = c₀.resBor ℓ) →
      absPendingProjInputs (GF := GF) γt c₀ ps hvs =
        absPendingProjInputs γt c₁ ps hvs := by
  induction ps with
  | nil => intro hvs _; cases hvs <;> rfl
  | cons p ps ih =>
    intro hvs h
    have htl : ∀ hvs', absPendingProjInputs (GF := GF) γt c₀ ps hvs' =
        absPendingProjInputs γt c₁ ps hvs' := fun hvs' =>
      ih (fun ℓ' τ' R' hp => h ℓ' τ' R' (List.mem_cons_of_mem _ hp))
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [absPendingProjInputs]
      have hres : c₁.resBor ℓ = c₀.resBor ℓ := h ℓ τ R List.mem_cons_self
      cases giveBackDataTy? R τ with
      | none => simp only [pendingProjLoanShrAtom, hres, htl]
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp only [pendingProjLoanAtom, hres, htl]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_congr_ctx {γt : LLBC.ThreadId} {c₀ c₁ : NestedResCtx GF}
    {ps : List AbsProj} :
    (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ ps → c₁.resBor ℓ = c₀.resBor ℓ) →
    absPendingProjShrInputs (GF := GF) γt c₀ ps =
      absPendingProjShrInputs γt c₁ ps := by
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro h
    have htl := ih (fun ℓ' τ' R' hp => h ℓ' τ' R' (List.mem_cons_of_mem _ hp))
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [absPendingProjShrInputs, pendingProjLoanShrAtom]
      rw [h ℓ τ R List.mem_cons_self, htl]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_congr_ctx {γt : LLBC.ThreadId} {M : CoPset}
    {c₀ c₁ : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)}
    {ps : List AbsProj} :
    ∀ {hvs : List DataVal},
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ ps →
        c₁.resLoan ℓ = c₀.resLoan ℓ ∧ c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ) →
      absPendingProjOutputs (GF := GF) γt M c₀ inTable ps hvs =
        absPendingProjOutputs γt M c₁ inTable ps hvs := by
  induction ps with
  | nil => intro hvs _; cases hvs <;> rfl
  | cons p ps ih =>
    intro hvs h
    have htl : ∀ hvs', absPendingProjOutputs (GF := GF) γt M c₀ inTable ps hvs' =
        absPendingProjOutputs γt M c₁ inTable ps hvs' := fun hvs' =>
      ih (fun ℓ' τ' R' hp => h ℓ' τ' R' (List.mem_cons_of_mem _ hp))
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [absPendingProjOutputs]
      obtain ⟨hres, hslot⟩ := h ℓ τ R List.mem_cons_self
      cases giveBackDataTy? R τ with
      | none => simp only [pendingProjBorrowShrAtom, hres, htl]
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp only [lookupPendingLoanInVal, pendingProjBorrowAtom, hres, hslot, htl]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      exact htl hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_congr_ctx {γt : LLBC.ThreadId} {M : CoPset}
    {c₀ c₁ : NestedResCtx GF} {ps : List AbsProj} :
    (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ ps → c₁.resLoan ℓ = c₀.resLoan ℓ) →
    absPendingProjShrOutputs (GF := GF) γt M c₀ ps =
      absPendingProjShrOutputs γt M c₁ ps := by
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro h
    have htl := ih (fun ℓ' τ' R' hp => h ℓ' τ' R' (List.mem_cons_of_mem _ hp))
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [absPendingProjShrOutputs, pendingProjBorrowShrAtom]
      rw [h ℓ τ R List.mem_cons_self, htl]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      exact htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_congr_ctx {c₀ c₁ : NestedResCtx GF} (consId : AbsId) :
    ∀ {pids : List AbsId} {hvs : List DataVal},
      (∀ pid ∈ pids, c₁.edgeChildTys pid consId = c₀.edgeChildTys pid consId ∧
        ∀ v, c₁.remAbs pid consId v = c₀.remAbs pid consId v) →
      absChildOutInputs (GF := GF) c₀ consId pids hvs =
        absChildOutInputs c₁ consId pids hvs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | pid :: pids, hvs, h => by
    obtain ⟨hct, hrem⟩ := h pid List.mem_cons_self
    have htl : ∀ hvs', absChildOutInputs (GF := GF) c₀ consId pids hvs' =
        absChildOutInputs c₁ consId pids hvs' :=
      fun hvs' => absChildOutInputs_congr_ctx consId (fun p hp => h p (List.mem_cons_of_mem _ hp))
    dsimp only [absChildOutInputs]
    rw [hct]
    split
    · rw [hrem, htl]
    · rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_congr_ctx {c₀ c₁ : NestedResCtx GF} (consId : AbsId) :
    ∀ {pids : List AbsId},
      (∀ pid ∈ pids, c₁.remAbsShr pid consId = c₀.remAbsShr pid consId) →
      absChildOutShrInputs (GF := GF) c₀ consId pids =
        absChildOutShrInputs c₁ consId pids
  | [], _ => rfl
  | pid :: pids, h => by
    dsimp only [absChildOutShrInputs]
    rw [h pid List.mem_cons_self,
      absChildOutShrInputs_congr_ctx consId (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_congr_ctx {c₀ c₁ : NestedResCtx GF} (prodId : AbsId) :
    ∀ {cids : List AbsId} {cvs : List DataVal},
      (∀ cid ∈ cids, c₁.edgeChildTys prodId cid = c₀.edgeChildTys prodId cid ∧
        ∀ v, c₁.remAbs prodId cid v = c₀.remAbs prodId cid v) →
      absChildOutOutputs (GF := GF) c₀ prodId cids cvs =
        absChildOutOutputs c₁ prodId cids cvs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | cid :: cids, cvs, h => by
    obtain ⟨hct, hrem⟩ := h cid List.mem_cons_self
    have htl : ∀ cvs', absChildOutOutputs (GF := GF) c₀ prodId cids cvs' =
        absChildOutOutputs c₁ prodId cids cvs' :=
      fun cvs' => absChildOutOutputs_congr_ctx prodId (fun c hc => h c (List.mem_cons_of_mem _ hc))
    dsimp only [absChildOutOutputs]
    rw [hct]
    split
    · rw [hrem, htl]
    · rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_congr_ctx {c₀ c₁ : NestedResCtx GF} (prodId : AbsId) :
    ∀ {cids : List AbsId},
      (∀ cid ∈ cids, c₁.remAbsShr prodId cid = c₀.remAbsShr prodId cid) →
      absChildOutShrOutputs (GF := GF) c₀ prodId cids =
        absChildOutShrOutputs c₁ prodId cids
  | [], _ => rfl
  | cid :: cids, h => by
    dsimp only [absChildOutShrOutputs]
    rw [h cid List.mem_cons_self,
      absChildOutShrOutputs_congr_ctx prodId (fun c hc => h c (List.mem_cons_of_mem _ hc))]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgeSliceAux_congr {ect₀ ect₁ : AbsId → AbsId → List DataTy}
    (prodId consId : AbsId) :
    ∀ (cs : List AbsId) (vs : List DataVal),
      (∀ cid ∈ cs, ect₁ prodId cid = ect₀ prodId cid) →
      edgeSliceAux ect₀ prodId consId cs vs = edgeSliceAux ect₁ prodId consId cs vs
  | [], _, _ => rfl
  | c :: cs, vs, h => by
    dsimp only [edgeSliceAux]
    rw [h c List.mem_cons_self]
    split
    · rfl
    · exact edgeSliceAux_congr prodId consId cs _ (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraOutsEval_congr_ctx {c₀ c₁ : NestedResCtx GF} (prodId : AbsId)
    {extraOuts : List (AbsId × (List DataVal → IProp GF))} {childVals : List DataVal}
    (hcons : c₁.consumers prodId = c₀.consumers prodId)
    (hect : ∀ cid ∈ c₀.consumers prodId, c₁.edgeChildTys prodId cid = c₀.edgeChildTys prodId cid) :
    extraOutsEval (GF := GF) c₀ prodId extraOuts childVals =
      extraOutsEval c₁ prodId extraOuts childVals := by
  induction extraOuts with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [extraOutsEval, List.foldr_cons]
    have hsl : edgeSliceOf c₀ prodId p.1 childVals = edgeSliceOf c₁ prodId p.1 childVals := by
      dsimp only [edgeSliceOf]
      rw [hcons]
      exact edgeSliceAux_congr prodId p.1 (c₀.consumers prodId) childVals hect
    rw [hsl]
    change iprop(_ ∗ extraOutsEval c₀ prodId ps childVals) =
      iprop(_ ∗ extraOutsEval c₁ prodId ps childVals)
    rw [ih]

private theorem regionAbs_childOutSlotData_congr {ect₀ ect₁ : AbsId → AbsId → List DataTy}
    {A : RegionAbs} (h : ∀ pid ∈ A.waitsOn, ect₁ pid A.absId = ect₀ pid A.absId) :
    A.childOutSlotData ect₁ = A.childOutSlotData ect₀ := by
  dsimp only [RegionAbs.childOutSlotData]
  suffices hgen : ∀ (ps : List AbsId), (∀ pid ∈ ps, ect₁ pid A.absId = ect₀ pid A.absId) →
      List.flatMap (fun pid => List.mapIdx (fun idx dty => (SlotKey.childOut pid A.absId idx, dty)) (ect₁ pid A.absId)) ps =
        List.flatMap (fun pid => List.mapIdx (fun idx dty => (SlotKey.childOut pid A.absId idx, dty)) (ect₀ pid A.absId)) ps from
    hgen A.waitsOn h
  intro ps hps
  induction ps with
  | nil => rfl
  | cons pid ps ih =>
    simp only [List.flatMap_cons]
    rw [hps pid List.mem_cons_self, ih fun d hd => hps d (List.mem_cons_of_mem _ hd)]

private theorem regionAbs_allInSlotData_congr {ect₀ ect₁ : AbsId → AbsId → List DataTy}
    {A : RegionAbs} (h : ∀ pid ∈ A.waitsOn, ect₁ pid A.absId = ect₀ pid A.absId) :
    A.allInSlotData ect₁ = A.allInSlotData ect₀ := by
  simp only [RegionAbs.allInSlotData, regionAbs_childOutSlotData_congr h]

private theorem OwnAbsEntryNested.congr_ctx_on {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {c₀ c₁ : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hresBor_bm : ∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
      c₁.resBor ℓ = c₀.resBor ℓ)
    (hresBor_pl : ∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → c₁.resBor ℓ = c₀.resBor ℓ)
    (hresLoan_lm : ∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
      c₁.resLoan ℓ = c₀.resLoan ℓ)
    (hresLoan_pb : ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
      c₁.resLoan ℓ = c₀.resLoan ℓ ∧ c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ)
    (hcons_self : c₁.consumers A.absId = c₀.consumers A.absId)
    (hect_self : ∀ cid ∈ c₀.consumers A.absId, c₁.edgeChildTys A.absId cid = c₀.edgeChildTys A.absId cid)
    (hect_w : ∀ pid ∈ A.waitsOn, c₁.edgeChildTys pid A.absId = c₀.edgeChildTys pid A.absId)
    (hrem_self : ∀ cid ∈ c₀.consumers A.absId, ∀ v, c₁.remAbs A.absId cid v = c₀.remAbs A.absId cid v)
    (hrem_w : ∀ pid ∈ A.waitsOn, ∀ v, c₁.remAbs pid A.absId v = c₀.remAbs pid A.absId v)
    (hremShr_self : ∀ cid ∈ c₀.consumers A.absId, c₁.remAbsShr A.absId cid = c₀.remAbsShr A.absId cid)
    (hremShr_w : ∀ pid ∈ A.waitsOn, c₁.remAbsShr pid A.absId = c₀.remAbsShr pid A.absId) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ c₀ q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ c₁ q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hqreq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, %hfout, Hboth⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback, hqreq, hdisj, hexIn⟩
  iframe Hraw Hpsh Hpmut Hres
  isplitl []; · ipureintro; exact hfout
  have hall_in_eq : A.allInSlotData c₁.edgeChildTys = A.allInSlotData c₀.edgeChildTys :=
    regionAbs_allInSlotData_congr hect_w
  have hexIn_c_eq : ∀ ins, extraInsEval (GF := GF) c₁ A.absId extraIn ins =
      extraInsEval c₀ A.absId extraIn ins :=
    fun ins => (extraInsEval_congr_ctx A.absId (fun p hp => hect_w p.1 (hexIn p hp))).symm
  have hct_self : c₁.childTys A.absId = c₀.childTys A.absId := by
    dsimp only [NestedResCtx.childTys]; rw [hcons_self]
    exact congrArg List.flatten (List.map_congr_left hect_self)
  have hcs_in_eq : absChildOutShrInputs (GF := GF) c₁ A.absId A.waitsOn =
      absChildOutShrInputs c₀ A.absId A.waitsOn :=
    (absChildOutShrInputs_congr_ctx A.absId hremShr_w).symm
  have hcs_out_eq : absChildOutShrOutputs (GF := GF) c₀ A.absId (c₀.consumers A.absId) =
      absChildOutShrOutputs c₁ A.absId (c₁.consumers A.absId) := by
    rw [hcons_self]
    exact absChildOutShrOutputs_congr_ctx A.absId hremShr_self
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    rw [absPendingProjShrInputs_congr_ctx (c₀ := c₁) (c₁ := c₀)
      (fun ℓ τ R hp => (hresBor_pl ℓ τ R hp).symm)]
    irevert Hch_s; rw [hcs_in_eq]; iintro Hch_s
    ihave Hgoal := Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    imod Hgoal with ⟨%ls_out, %hls, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls
    rw [absPendingProjShrOutputs_congr_ctx (c₀ := c₀) (c₁ := c₁)
      (fun ℓ τ R hp => (hresLoan_pb ℓ τ R hp).1)]
    rw [← hcs_out_eq]
    iframe Hshr_out Hpso Hpend_so Hch_so HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
    rw [hall_in_eq] at hlen ⊢
    rw [absPendingProjInputs_congr_ctx (c₀ := c₁) (c₁ := c₀)
      (fun ℓ τ R hp => (hresBor_pl ℓ τ R hp).symm)]
    rw [absChildOutInputs_congr_ctx (c₀ := c₁) (c₁ := c₀) A.absId
      (fun pid hp => ⟨(hect_w pid hp).symm, fun v => (hrem_w pid hp v).symm⟩)]
    rw [hexIn_c_eq]
    irevert Hch_s; rw [hcs_in_eq]; iintro Hch_s
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnd, hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hrem_s, Hshr_out, Hpso, Hextra, Hextra_s⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; rw [hct_self]; exact hout
    iframe HΨ Hpout Hshr_out Hpso Hextra_s
    isplitl [Hbm]
    · iapply (absMutBorrowOutputsNested_congr_ctx (fun p hp hn => hresBor_bm p.1 p.2 hp hn)); iexact Hbm
    isplitl [Hpend_out]
    · rw [← absPendingProjOutputs_congr_ctx (c₀ := c₀) (c₁ := c₁) hresLoan_pb]; iexact Hpend_out
    isplitl [HresLoan]
    · rw [← absNestedLoanResiduals_congr_ctx (c₀ := c₀) (c₁ := c₁) (fun p hp hn => hresLoan_lm p.1 p.2 hp hn)]; iexact HresLoan
    isplitl [Hrem]
    · rw [hcons_self, ← absChildOutOutputs_congr_ctx (c₀ := c₀) (c₁ := c₁) A.absId
        (fun cid hc => ⟨hect_self cid hc, hrem_self cid hc⟩)]
      iexact Hrem
    isplitl [Hrem_s]
    · rw [← hcs_out_eq]; iexact Hrem_s
    · rw [← extraOutsEval_congr_ctx A.absId hcons_self hect_self]; iexact Hextra

theorem OwnAbsListNested.congr_ctx_on_stmt {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {c₀ c₁ : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hresBor_bm : ∀ A ∈ abs, ∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
      c₁.resBor ℓ = c₀.resBor ℓ)
    (hresBor_pl : ∀ A ∈ abs, ∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → c₁.resBor ℓ = c₀.resBor ℓ)
    (hresLoan_lm : ∀ A ∈ abs, ∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
      c₁.resLoan ℓ = c₀.resLoan ℓ)
    (hresLoan_pb : ∀ A ∈ abs, ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
      c₁.resLoan ℓ = c₀.resLoan ℓ ∧ c₁.loanChildSlot? ℓ = c₀.loanChildSlot? ℓ)
    (hcons_self : ∀ A ∈ abs, c₁.consumers A.absId = c₀.consumers A.absId)
    (hect_self : ∀ A ∈ abs, ∀ cid ∈ c₀.consumers A.absId, c₁.edgeChildTys A.absId cid = c₀.edgeChildTys A.absId cid)
    (hect_w : ∀ A ∈ abs, ∀ pid ∈ A.waitsOn, c₁.edgeChildTys pid A.absId = c₀.edgeChildTys pid A.absId)
    (hrem_self : ∀ A ∈ abs, ∀ cid ∈ c₀.consumers A.absId, ∀ v, c₁.remAbs A.absId cid v = c₀.remAbs A.absId cid v)
    (hrem_w : ∀ A ∈ abs, ∀ pid ∈ A.waitsOn, ∀ v, c₁.remAbs pid A.absId v = c₀.remAbs pid A.absId v)
    (hremShr_self : ∀ A ∈ abs, ∀ cid ∈ c₀.consumers A.absId, c₁.remAbsShr A.absId cid = c₀.remAbsShr A.absId cid)
    (hremShr_w : ∀ A ∈ abs, ∀ pid ∈ A.waitsOn, c₁.remAbsShr pid A.absId = c₀.remAbsShr pid A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ c₀ fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ c₁ fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun hk =>
    have hA : _ ∈ abs := List.mem_of_getElem? hk
    OwnAbsEntryNested.congr_ctx_on (hresBor_bm _ hA) (hresBor_pl _ hA) (hresLoan_lm _ hA)
      (hresLoan_pb _ hA) (hcons_self _ hA) (hect_self _ hA) (hect_w _ hA)
      (hrem_self _ hA) (hrem_w _ hA) (hremShr_self _ hA) (hremShr_w _ hA)

def overrideLoanMapN (L : Loan → LLBC.Loan) : List (Loan × LLBC.Loan) → Loan → LLBC.Loan
  | [], ℓ => L ℓ
  | (ℓ', ℓ_pl) :: rest, ℓ => if ℓ == ℓ' then ℓ_pl else overrideLoanMapN L rest ℓ

theorem overrideLoanMapN_mem {L : Loan → LLBC.Loan} :
    ∀ {pairs : List (Loan × LLBC.Loan)}, (pairs.map Prod.fst).Nodup →
      ∀ {p : Loan × LLBC.Loan}, p ∈ pairs → overrideLoanMapN L pairs p.1 = p.2
  | [], _, _, h => by cases h
  | (ℓ', ℓ_pl) :: rest, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [overrideLoanMapN]
    · have hne : p.1 ≠ ℓ' := fun h => hnd.1 ⟨p, hp', h⟩
      simp only [overrideLoanMapN, beq_false_of_ne hne]
      exact overrideLoanMapN_mem hnd.2 hp'

theorem overrideLoanMapN_not_mem {L : Loan → LLBC.Loan} :
    ∀ {pairs : List (Loan × LLBC.Loan)} {ℓ : Loan},
      ℓ ∉ pairs.map Prod.fst → overrideLoanMapN L pairs ℓ = L ℓ
  | [], _, _ => rfl
  | (ℓ', ℓ_pl) :: rest, ℓ, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [overrideLoanMapN, beq_false_of_ne hnot.1]
    exact overrideLoanMapN_not_mem hnot.2

def overrideSymCtxN (S_sym : SymCtx) : List RetSymBLeafN → SymCtx
  | [] => S_sym
  | b :: bs => (overrideSymCtxN S_sym bs).put b.σ b.real

theorem overrideSymCtxN_mem {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeafN}, (bs.map RetSymBLeafN.σ).Nodup →
      ∀ {b : RetSymBLeafN}, b ∈ bs → overrideSymCtxN S_sym bs b.σ = some b.real
  | _ :: _, _, _, .head _ => by simp [overrideSymCtxN, SymCtx.put_self]
  | b₀ :: bs, hnd, b, .tail _ hb => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : b.σ ≠ b₀.σ := fun h => hnd.1 (h ▸ List.mem_map_of_mem hb)
    simp only [overrideSymCtxN, SymCtx.put_ne _ hne]
    exact overrideSymCtxN_mem hnd.2 hb

theorem overrideSymCtxN_not_mem {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeafN} {σ : SymId},
      σ ∉ bs.map RetSymBLeafN.σ → overrideSymCtxN S_sym bs σ = S_sym σ
  | [], _, _ => rfl
  | b :: bs, σ, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [overrideSymCtxN, SymCtx.put_ne _ hnot.1]
    exact overrideSymCtxN_not_mem hnot.2

def dedupLoansN : List Loan → List Loan
  | [] => []
  | ℓ :: ls => if ℓ ∈ dedupLoansN ls then dedupLoansN ls else ℓ :: dedupLoansN ls

theorem mem_dedupLoansN {ℓ : Loan} : ∀ {ls : List Loan}, ℓ ∈ dedupLoansN ls ↔ ℓ ∈ ls
  | [] => Iff.rfl
  | x :: xs => by
    dsimp only [dedupLoansN]
    by_cases h : x ∈ dedupLoansN xs <;> simp only [h, ↓reduceIte, List.mem_cons, mem_dedupLoansN]
    exact ⟨fun hm => .inr hm, fun hm => hm.elim (fun heq => heq ▸ mem_dedupLoansN.mp h) id⟩

theorem nodup_dedupLoansN : ∀ (ls : List Loan), (dedupLoansN ls).Nodup
  | [] => .nil
  | x :: xs => by
    dsimp only [dedupLoansN]
    by_cases h : x ∈ dedupLoansN xs <;> simp only [h, ↓reduceIte]
    · exact nodup_dedupLoansN xs
    · exact List.nodup_cons.mpr ⟨h, nodup_dedupLoansN xs⟩

end NestedCtxCongr

/-! ## Section 2: Amendment E Bridges & `buildNestedAbsList_to_ownAbsList` -/

section NestedCallBridge

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_ent_rawShrTokBag {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {xs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {ls : List Loan},
      ls.Nodup →
      (∀ ℓ, (shrFoldNested xs ℓ).isSome = Bool.true → ℓ ∈ ls) →
      (∀ x ∈ xs, ∃ hv, S x.2.1 = some (x.2.2.2, hv)) →
      shrTokBag (GF := GF) γt L S (shrFoldNested xs) ls ⊢
        rawShrTokBag γt (xs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
  | [], _, _, _, _ => BI.Affine.affine
  | x :: xs, ls, hnd, hcov, hS => by
    have hx_mem : x.2.1 ∈ ls := hcov x.2.1 (by
      rw [shrFoldNested_isSome_iff]; exact ⟨x, List.mem_cons_self, rfl⟩)
    have hcov_tl : ∀ ℓ, (shrFoldNested xs ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ hℓ =>
      hcov ℓ (by
        rw [shrFoldNested_isSome_iff] at hℓ ⊢
        obtain ⟨y, hy, hyℓ⟩ := hℓ
        exact ⟨y, List.mem_cons_of_mem _ hy, hyℓ⟩)
    have hxS : ∃ hv, S x.2.1 = some (x.2.2.2, hv) := hS x List.mem_cons_self
    have htlS : ∀ y ∈ xs, ∃ hv, S y.2.1 = some (y.2.2.2, hv) := fun y hy => hS y (List.mem_cons_of_mem _ hy)
    change shrTokBag (GF := GF) γt L S (FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs)) ls ⊢
      iprop(rawShrTok γt (L x.2.1) x.2.2.1.toShrFrac x.2.2.2 ∗
        rawShrTokBag γt (xs.map fun y => (L y.2.1, y.2.2.1.toShrFrac, y.2.2.2)))
    refine (shrTokBag_add (GF := GF) γt L S _ _ ls).mp.trans ?_
    refine BI.sep_mono ?_ (shrTokBag_ent_rawShrTokBag hnd hcov_tl htlS)
    refine (shrTokBag_single (GF := GF) hx_mem hnd).mp.trans ?_
    dsimp only [optShrTok, rawShrTok]
    iintro ⟨%a_pl, %u, %hv, %hSu, Htok, Haddr⟩
    obtain ⟨hv₀, hSx⟩ := hxS
    rw [hSx] at hSu
    cases hSu
    iexists a_pl; iframe Htok Haddr

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem rawShrTokBag_ent_shrTokBag {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {xs : List (RegionVar × Loan × PosFrac × LLBC.Val)},
      (∀ x ∈ xs, ∃ hv, S x.2.1 = some (x.2.2.2, hv)) →
      rawShrTokBag (GF := GF) γt (xs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        ∃ ls : List Loan,
          ⌜ls.Nodup ∧ ∀ ℓ, (shrFoldNested xs ℓ).isSome = Bool.true → ℓ ∈ ls⌝ ∗
          shrTokBag (GF := GF) γt L S (shrFoldNested xs) ls
  | [], _ => by
    iintro _
    iexists ([] : List Loan)
    isplitl []
    · ipureintro; exact ⟨.nil, fun ℓ h => by simp [shrFoldNested, FracMap.empty] at h⟩
    · exact (shrTokBag_empty (GF := GF) γt L S []).trans .rfl
  | x :: xs, hS => by
    have hxS : ∃ hv, S x.2.1 = some (x.2.2.2, hv) := hS x List.mem_cons_self
    have htlS : ∀ y ∈ xs, ∃ hv, S y.2.1 = some (y.2.2.2, hv) := fun y hy => hS y (List.mem_cons_of_mem _ hy)
    change iprop(rawShrTok γt (L x.2.1) x.2.2.1.toShrFrac x.2.2.2 ∗
      rawShrTokBag γt (xs.map fun y => (L y.2.1, y.2.2.1.toShrFrac, y.2.2.2))) ⊢ _
    iintro ⟨Htok, Hrest⟩
    icases (rawShrTokBag_ent_shrTokBag (γt := γt) (L := L) (S := S) htlS) $$ Hrest with ⟨%ls₀, ⟨%hnd₀, %hcov₀⟩, Hbag₀⟩
    let ls := dedupLoansNested (x.2.1 :: ls₀)
    have hnd : ls.Nodup := dedupLoansNested_nodup _
    have hmem_x : x.2.1 ∈ ls := mem_dedupLoansNested.mpr List.mem_cons_self
    have hsub : ∀ ℓ, ℓ ∈ ls₀ → ℓ ∈ ls := fun ℓ hℓ => mem_dedupLoansNested.mpr (.tail _ hℓ)
    have hnone : ∀ ℓ, ℓ ∈ ls → ¬ℓ ∈ ls₀ → shrFoldNested xs ℓ = none := by
      intro ℓ _ hnot
      cases hf : shrFoldNested xs ℓ with
      | none => rfl
      | some q => exfalso; exact hnot (hcov₀ ℓ (by simp [hf]))
    have hcov : ∀ ℓ, (shrFoldNested (x :: xs) ℓ).isSome = Bool.true → ℓ ∈ ls := by
      intro ℓ hℓ
      rw [shrFoldNested_isSome_iff] at hℓ
      obtain ⟨y, hy, rfl⟩ := hℓ
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hmem_x
      · exact hsub _ (hcov₀ _ (by rw [shrFoldNested_isSome_iff]; exact ⟨y, hy', rfl⟩))
    iexists ls
    isplitl []
    · ipureintro; exact ⟨hnd, hcov⟩
    · have hsf : shrFoldNested (x :: xs) = FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) := rfl
      rw [hsf]
      iapply (shrTokBag_add (GF := GF) γt L S _ _ ls).mpr
      isplitl [Htok]
      · iapply (shrTokBag_single (GF := GF) hmem_x hnd).mpr
        dsimp only [optShrTok, rawShrTok]
        obtain ⟨hv₀, hSx⟩ := hxS
        icases Htok with ⟨%a_pl, Htok', Haddr⟩
        iexists a_pl, x.2.2.2, hv₀
        isplitl []; · ipureintro; exact hSx
        · iframe Htok' Haddr
      · iapply (shrTokBag_subset (GF := GF) hsub hnd₀ hnd hnone).mp
        iexact Hbag₀

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_perm (ctx : NestedResCtx GF) (consId : AbsId)
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {es₁ es₂ : List (AbsId × (List DataVal → IProp GF))},
      es₁.Perm es₂ →
      extraInsEval (GF := GF) ctx consId es₁ inTable ⊣⊢ extraInsEval ctx consId es₂ inTable
  | _, _, .nil => .rfl
  | _, _, .cons p hp => by
    dsimp only [extraInsEval, List.foldr_cons]
    exact BI.sep_congr_right (extraInsEval_perm ctx consId hp)
  | _, _, .swap x y l => by
    dsimp only [extraInsEval, List.foldr_cons]
    exact (BI.sep_assoc.symm.trans (BI.sep_congr_left BI.sep_comm)).trans BI.sep_assoc
  | _, _, .trans h₁ h₂ => (extraInsEval_perm ctx consId h₁).trans (extraInsEval_perm ctx consId h₂)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraOutsEval_perm (ctx : NestedResCtx GF) (prodId : AbsId) {childVals : List DataVal} :
    ∀ {es₁ es₂ : List (AbsId × (List DataVal → IProp GF))},
      es₁.Perm es₂ →
      extraOutsEval (GF := GF) ctx prodId es₁ childVals ⊣⊢ extraOutsEval ctx prodId es₂ childVals
  | _, _, .nil => .rfl
  | _, _, .cons p hp => by
    dsimp only [extraOutsEval, List.foldr_cons]
    exact BI.sep_congr_right (extraOutsEval_perm ctx prodId hp)
  | _, _, .swap x y l => by
    dsimp only [extraOutsEval, List.foldr_cons]
    exact (BI.sep_assoc.symm.trans (BI.sep_congr_left BI.sep_comm)).trans BI.sep_assoc
  | _, _, .trans h₁ h₂ => (extraOutsEval_perm ctx prodId h₁).trans (extraOutsEval_perm ctx prodId h₂)

theorem noNestedMutUnderRegion_llbcLoansAt {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.noNestedMutUnderRegion r = Bool.true →
      ∀ p ∈ llbcLoansAt r τ v, isNestedMutSlot p.2 = Bool.false := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | unsafeCell _ | adt _ | sum _ _ =>
    intro v _ p hp
    cases v <;> simp [llbcLoansAt] at hp
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h p hp
    simp only [Ty.noNestedMutUnderRegion, Bool.and_eq_true] at h
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcLoansAt] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih₀ h.1 p hp
      · exact ih₁ h.2 p hp
    | _ => simp [llbcLoansAt] at hp
  | refMut ρ' τ_in _ =>
    intro v h p hp
    cases v with
    | borrowMut ℓ _ =>
      dsimp only [llbcLoansAt] at hp
      by_cases hρ : (ρ' == r) = Bool.true
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hp
        subst hp
        simp only [Ty.noNestedMutUnderRegion, hρ, ↓reduceIte, Bool.not_eq_true'] at h
        simpa [isNestedMutSlot] using h
      · simp [hρ] at hp
    | _ => simp [llbcLoansAt] at hp

theorem mem_collectNestedOuterRegions_of_nestedMutInnerDataTysForOuter_ne_nil
    {ρ_out r : RegionVar} :
    ∀ {τ : Ty}, τ.nestedMutInnerDataTysForOuter ρ_out r ≠ [] →
      ρ_out ∈ τ.collectNestedOuterRegions r := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | sum _ _ | ref _ _ | unsafeCell _ =>
    intro h; simp [Ty.nestedMutInnerDataTysForOuter] at h
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [Ty.nestedMutInnerDataTysForOuter, ne_eq, List.append_eq_nil_iff, not_and] at h
    simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]
    by_cases h₀ : τ₀.nestedMutInnerDataTysForOuter ρ_out r = []
    · exact .inr (ih₁ (h h₀))
    · exact .inl (ih₀ h₀)
  | refMut ρ' τ_in =>
    intro h
    dsimp only [Ty.nestedMutInnerDataTysForOuter, Ty.collectNestedOuterRegions] at h ⊢
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte] at h ⊢
      by_cases hρ : (ρ' == ρ_out) = Bool.true
      · rw [beq_iff_eq] at hρ; subst hρ
        exact List.mem_eraseDups.mpr (.head _)
      · simp [hρ] at h
    · simp only [Bool.and_eq_true, not_and] at hcond
      rw [ite_eq_right (fun hm => by
        simp only [Bool.and_eq_true] at hm
        exact False.elim (hcond ⟨⟨hm.1.1.1.2, hm.1.1.2⟩, hm.1.2⟩ hm.2))] at h
      exact absurd rfl h

theorem mem_outerRegionsOfInnerTys_of_nestedMutInnerDataTysForOuter_ne_nil
    {paramTys : List Ty} {retTy : Ty} {ρ_out r : RegionVar}
    (hne : retTy.nestedMutInnerDataTysForOuter ρ_out r ≠ []) :
    ρ_out ∈ outerRegionsOfInnerTys paramTys retTy r := by
  dsimp only [outerRegionsOfInnerTys, outerRegionsOfInner]
  exact List.mem_eraseDups.mpr (List.mem_append.mpr
    (.inr (mem_collectNestedOuterRegions_of_nestedMutInnerDataTysForOuter_ne_nil hne)))

theorem nestedChildEraseOk_llbcNestedPendingBorrowsAt {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.nestedChildEraseOk r = Bool.true →
      ∀ p ∈ llbcNestedPendingBorrowsAt r τ v,
        isNestedMutSlot p.2 = Bool.true ∧ p.2.containsRegion r = Bool.true ∧
          giveBackDataTy? [r] p.2 = some (eraseTyData p.2) := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | unsafeCell _ | adt _ | sum _ _ =>
    intro v _ p hp
    cases v <;> simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt] at hp
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h p hp
    simp only [Ty.nestedChildEraseOk, Bool.and_eq_true] at h
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih₀ h.1 p hp
      · exact ih₁ h.2 p hp
    | _ => simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt] at hp
  | refMut ρ' τ_in _ =>
    intro v h p hp
    cases v with
    | borrowMut ℓ _ =>
      dsimp only [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt] at hp
      by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · simp only [hc, ↓reduceIte, List.mem_singleton] at hp
        subst hp
        simp only [Bool.and_eq_true] at hc
        have hnest : isNestedMutSlot τ_in = Bool.true := by
          simp [isNestedMutSlot, hc.1.1.2, Ty.flatMut_imp_nestedMutShapeOk hc.1.2]
        have hcb : (τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true := by
          simp [hc.1.1.2, hc.1.2, hc.2]
        simp only [Ty.nestedChildEraseOk, hcb, ↓reduceIte, beq_iff_eq] at h
        exact ⟨hnest, hc.2, h⟩
      · simp [hc] at hp
    | _ => simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt] at hp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputsNested_of_non_nested {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        ⌜nestedIns = []⌝ ∗ absMutLoanInputs γt L slots hvs := by
  intro slots
  induction slots with
  | nil =>
    intro hvs nestedIns _
    cases hvs with
    | cons _ _ => dsimp only [absMutLoanInputsNested]; exact BI.false_elim
    | nil =>
      cases nestedIns with
      | cons _ _ => dsimp only [absMutLoanInputsNested]; exact BI.false_elim
      | nil =>
        dsimp only [absMutLoanInputsNested, absMutLoanInputs]
        iintro _
        isplitl []
        · ipureintro; rfl
        · ipureintro; trivial
  | cons p rest ih =>
    intro hvs nestedIns hnon
    cases hvs with
    | nil => dsimp only [absMutLoanInputsNested]; exact BI.false_elim
    | cons hv hvs =>
      rcases p with ⟨ℓ, τ⟩
      have hn0 : isNestedMutSlot τ = Bool.false := hnon (ℓ, τ) List.mem_cons_self
      dsimp only [absMutLoanInputsNested, absMutLoanInputs]
      rw [hn0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hatom, Hrest⟩
      icases (ih (fun q hq => hnon q (List.mem_cons_of_mem _ hq))) $$ Hrest with ⟨%rfl, Hrest'⟩
      isplitl []
      · ipureintro; rfl
      · iframe Hatom Hrest'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputsNested_map_loans {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal}
      {nestedIns : List (LLBC.Val × ShrList)},
      List.Forall₂ (fun a b => L a.1 = b.1 ∧ a.2 = b.2) slots₀ slots₁ →
      absMutLoanInputsNested (GF := GF) γt L slots₀ hvs nestedIns =
        absMutLoanInputsNested γt id slots₁ hvs nestedIns := by
  intro slots₀
  induction slots₀ with
  | nil =>
    intro slots₁ hvs nestedIns hfa
    cases hfa
    cases hvs <;> cases nestedIns <;> rfl
  | cons a₀ as₀ ih =>
    intro slots₁ hvs nestedIns hfa
    cases hfa with
    | cons h₀ htl =>
      rcases a₀ with ⟨ℓ₀, τ₀⟩
      rename_i a₁ as₁
      rcases a₁ with ⟨ℓ₁, τ₁⟩
      obtain ⟨hL, rfl⟩ := h₀
      cases hvs with
      | nil => rfl
      | cons hv hvs =>
        dsimp only [absMutLoanInputsNested]
        by_cases hn : isNestedMutSlot τ₀ = Bool.true
        · simp only [hn, ↓reduceIte]
          cases nestedIns with
          | nil => rfl
          | cons ni nis =>
            dsimp only
            rw [hL, ih htl]; rfl
        · have hnf : isNestedMutSlot τ₀ = Bool.false := Bool.eq_false_iff.mpr hn
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, hL, ih htl]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absNestedLoanResiduals_map_loans {c₀ c₁ : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal}
      {nestedIns : List (LLBC.Val × ShrList)},
      List.Forall₂ (fun a b => c₁.resLoan a.1 = c₀.resLoan b.1 ∧ a.2 = b.2) slots₀ slots₁ →
      absNestedLoanResiduals (GF := GF) c₀ slots₁ hvs nestedIns =
        absNestedLoanResiduals c₁ slots₀ hvs nestedIns := by
  intro slots₀
  induction slots₀ with
  | nil =>
    intro slots₁ hvs nestedIns hfa
    cases hfa
    cases hvs <;> cases nestedIns <;> rfl
  | cons a₀ as₀ ih =>
    intro slots₁ hvs nestedIns hfa
    cases hfa with
    | cons h₀ htl =>
      rcases a₀ with ⟨ℓ₀, τ₀⟩
      rename_i a₁ as₁
      rcases a₁ with ⟨ℓ₁, τ₁⟩
      obtain ⟨hR, rfl⟩ := h₀
      cases hvs with
      | nil => rfl
      | cons hv hvs =>
        dsimp only [absNestedLoanResiduals]
        by_cases hn : isNestedMutSlot τ₀ = Bool.true
        · simp only [hn, ↓reduceIte]
          cases nestedIns with
          | nil => rfl
          | cons ni nis =>
            dsimp only
            rw [hR, ih htl]
        · have hnf : isNestedMutSlot τ₀ = Bool.false := Bool.eq_false_iff.mpr hn
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, ih htl]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem concreteAbsMutOutputsNested_to_absMutBorrowOutputsNested
    {γt : LLBC.ThreadId} {L' : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} :
    ∀ {borrowsOut : List (LLBC.Loan × Ty)}
      {slots : List (Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) borrowsOut slots →
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → ctx'.resBor p.1 = resBor (L' p.1)) →
      concreteAbsMutOutputsNested (GF := GF) γt resBor borrowsOut hvs ⊢
        absMutBorrowOutputsNested γt L' ctx' slots hvs := by
  intro borrowsOut
  induction borrowsOut with
  | nil =>
    intro slots hvs hfa _
    cases hfa
    cases hvs with
    | nil => exact .rfl
    | cons _ _ => exact BI.false_elim
  | cons kp kps ih =>
    intro slots hvs hfa hres
    cases hfa with
    | cons h0 htl =>
      rcases kp with ⟨ℓ_pl, τ⟩
      rename_i sl slots'
      rcases sl with ⟨ℓ, τ'⟩
      obtain ⟨hℓ_eq, hτ_eq⟩ := h0
      dsimp only at hℓ_eq hτ_eq
      subst hℓ_eq hτ_eq
      cases hvs with
      | nil => exact @BI.false_elim (IProp GF) _ _
      | cons hv hvs' =>
        have htl_res : ∀ p ∈ slots', isNestedMutSlot p.2 = Bool.true →
            ctx'.resBor p.1 = resBor (L' p.1) :=
          fun p hp => hres p (List.mem_cons_of_mem _ hp)
        dsimp only [concreteAbsMutOutputsNested, absMutBorrowOutputsNested]
        by_cases hnest : isNestedMutSlot τ = Bool.true
        · simp only [hnest, ↓reduceIte]
          have hrb := hres (ℓ, τ) List.mem_cons_self hnest
          iintro ⟨⟨%v_new, %shr_new, Hmut, Hsym, Hrb, %hpure⟩, Hrest⟩
          isplitl [Hmut Hsym Hrb]
          · iexists v_new, shr_new
            rw [hrb]
            iframe Hmut Hsym Hrb
            ipureintro; exact hpure
          · iapply (ih htl htl_res); iexact Hrest
        · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hnest
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          exact BI.sep_mono .rfl (ih htl htl_res)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjInputs_eq_concrete {γt : LLBC.ThreadId} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {L : Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ ps, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ ctx'.resBor ℓ = resBor (L ℓ)) →
      slots = ps.filterMap (fun p => match p with | .pendingProjLoans ℓ τ _ => some (L ℓ, τ) | _ => none) →
      absPendingProjInputs (GF := GF) γt ctx' ps hvs =
        concretePendingProjInputs γt resBor r slots hvs := by
  intro ps
  induction ps with
  | nil =>
    intro slots hvs _ rfl
    cases hvs <;> rfl
  | cons p ps ih =>
    intro slots hvs hp hslots
    obtain ⟨ℓ, τ, rfl, hres⟩ := hp p List.mem_cons_self
    dsimp only [List.filterMap_cons] at hslots
    subst hslots
    have htl := fun hvs' => ih (slots := ps.filterMap _) (hvs := hvs')
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) rfl
    dsimp only [absPendingProjInputs, concretePendingProjInputs]
    have hatom_l : pendingProjLoanAtom (GF := GF) γt ctx' ℓ τ [r] =
        fun hv => pendingProjLoanAtom γt (mkConcreteResCtx resBor (fun _ _ _ _ => iprop(emp))) (L ℓ) τ [r] hv := by
      funext hv; simp [pendingProjLoanAtom, mkConcreteResCtx, hres]
    have hatom_s : pendingProjLoanShrAtom (GF := GF) γt ctx' ℓ τ [r] =
        pendingProjLoanShrAtom γt (mkConcreteResCtx resBor (fun _ _ _ _ => iprop(emp))) (L ℓ) τ [r] := by
      simp [pendingProjLoanShrAtom, mkConcreteResCtx, hres]
    cases giveBackDataTy? [r] τ with
    | none => simp only [hatom_s, htl]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv hvs' => simp only [hatom_l, htl]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrInputs_eq_concrete {γt : LLBC.ThreadId} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {L : Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)},
      (∀ p ∈ ps, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ ctx'.resBor ℓ = resBor (L ℓ)) →
      slots = ps.filterMap (fun p => match p with | .pendingProjLoans ℓ τ _ => some (L ℓ, τ) | _ => none) →
      absPendingProjShrInputs (GF := GF) γt ctx' ps =
        concretePendingProjShrInputs γt resBor r slots := by
  intro ps
  induction ps with
  | nil => intro slots _ rfl; rfl
  | cons p ps ih =>
    intro slots hp rfl
    obtain ⟨ℓ, τ, rfl, hres⟩ := hp p List.mem_cons_self
    dsimp only [List.filterMap_cons, absPendingProjShrInputs, concretePendingProjShrInputs]
    have hatom : pendingProjLoanShrAtom (GF := GF) γt ctx' ℓ τ [r] =
        pendingProjLoanShrAtom γt (mkConcreteResCtx resBor (fun _ _ _ _ => iprop(emp))) (L ℓ) τ [r] := by
      simp [pendingProjLoanShrAtom, mkConcreteResCtx, hres]
    rw [hatom, ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) rfl]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrOutputs_eq_concrete {γt : LLBC.ThreadId} {M : CoPset} {ctx' : NestedResCtx GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)},
      (∀ p ∈ ps, ∃ m_ℓ m_ℓ_pl m_τ, p = .pendingProjBorrows m_ℓ m_τ [r] ∧
        ctx'.resLoan m_ℓ = resLoan m_ℓ_pl) →
      ∀ (hlen : slots.length = ps.length),
      (∀ i (hi : i < ps.length), match ps[i], slots[i]'(by omega) with
        | .pendingProjBorrows m_ℓ m_τ _, (ℓ_pl, τ') =>
            m_τ = τ' ∧ ctx'.resLoan m_ℓ = resLoan ℓ_pl
        | _, _ => False) →
      absPendingProjShrOutputs (GF := GF) γt M ctx' ps =
        concretePendingProjShrOutputs γt M resLoan r slots := by
  intro ps
  induction ps with
  | nil =>
    intro slots _ hlen _
    cases slots with | nil => rfl | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro slots hp hlen hi
    cases slots with
    | nil => simp at hlen
    | cons sl slots =>
      rcases sl with ⟨ℓ_pl, τ'⟩
      obtain ⟨m_ℓ, _, m_τ, rfl, _⟩ := hp p List.mem_cons_self
      have h0 := hi 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      obtain ⟨rfl, hres⟩ := h0
      have hatom : pendingProjBorrowShrAtom (GF := GF) γt M ctx' m_ℓ m_τ [r] =
          pendingProjBorrowShrAtom γt M (mkConcreteResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl m_τ [r] := by
        simp [pendingProjBorrowShrAtom, mkConcreteResCtx, hres]
      dsimp only [absPendingProjShrOutputs, concretePendingProjShrOutputs]
      rw [hatom, ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (Nat.succ.inj hlen)
        (fun i hi' => hi (i + 1) (Nat.succ_lt_succ hi'))]

theorem lookupSlotDataVal_append_of_not_mem (p : SlotKey × DataTy) :
    ∀ (t₀ t₁ : List ((SlotKey × DataTy) × DataVal)),
      (∀ e ∈ t₀, e.1 ≠ p) →
      lookupSlotDataVal (t₀ ++ t₁) p = lookupSlotDataVal t₁ p
  | [], _, _ => rfl
  | (q, dv) :: t₀, t₁, hnot => by
    have hne : q ≠ p := hnot (q, dv) List.mem_cons_self
    dsimp only [lookupSlotDataVal, List.cons_append, List.findSome?_cons]
    rw [beq_false_of_ne hne]
    exact lookupSlotDataVal_append_of_not_mem p t₀ t₁ (fun e he => hnot e (List.mem_cons_of_mem _ he))

theorem lookupSlotDataVal_zip_nodup :
    ∀ {keys : List (SlotKey × DataTy)} {vals : List DataVal},
      keys.Nodup → (hlen : vals.length = keys.length) →
      ∀ (i : Nat) (hi : i < keys.length),
        lookupSlotDataVal (keys.zip vals) keys[i] = vals[i]'(by omega)
  | [], [], _, _, _, hi => by cases hi
  | k :: ks, v :: vs, hnd, hlen, 0, _ => by
    simp [lookupSlotDataVal]
  | k :: ks, v :: vs, hnd, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hne : k ≠ ks[i]'(Nat.lt_of_succ_lt_succ hi) := fun h => hnd.1 (h ▸ List.getElem_mem _)
    dsimp only [List.zip_cons_cons, List.getElem_cons_succ, lookupSlotDataVal, List.findSome?_cons]
    rw [beq_false_of_ne hne]
    exact lookupSlotDataVal_zip_nodup hnd.2 (Nat.succ.inj hlen) i (Nat.lt_of_succ_lt_succ hi)

theorem nodup_mapIdx_childOut (pid cid : AbsId) (tys : List DataTy) :
    (tys.mapIdx fun i t => (SlotKey.childOut pid cid i, t)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  simp only [List.getElem_mapIdx] at heq
  have hslot := congrArg Prod.fst heq
  dsimp only at hslot
  injection hslot with _ _ hk
  omega

theorem mem_childOutSlotData_exists (edgeChildTys : AbsId → AbsId → List DataTy) (consId : AbsId) :
    ∀ (waits : List AbsId) (q : SlotKey × DataTy),
      q ∈ waits.flatMap (fun pid => (edgeChildTys pid consId).mapIdx fun i t => (SlotKey.childOut pid consId i, t)) →
      ∃ pid ∈ waits, ∃ i, q.1 = SlotKey.childOut pid consId i
  | [], _, h => by cases h
  | pid :: waits, q, h => by
    simp only [List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, _, heq⟩ := List.mem_mapIdx.mp h
      exact ⟨pid, List.mem_cons_self, i, by rw [← heq]⟩
    · obtain ⟨p', hp', i, hi⟩ := mem_childOutSlotData_exists edgeChildTys consId waits q h
      exact ⟨p', List.mem_cons_of_mem _ hp', i, hi⟩

private theorem nodup_childOutSlotData (edgeChildTys : AbsId → AbsId → List DataTy) (consId : AbsId) :
    ∀ {waits : List AbsId}, waits.Nodup →
      (waits.flatMap (fun pid => (edgeChildTys pid consId).mapIdx fun i t => (SlotKey.childOut pid consId i, t))).Nodup
  | [], _ => .nil
  | pid :: waits, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_mapIdx_childOut pid consId (edgeChildTys pid consId),
      nodup_childOutSlotData edgeChildTys consId hnd.2, ?_⟩
    intro a ha b hb rfl
    obtain ⟨i, _, hi⟩ := List.mem_mapIdx.mp ha
    obtain ⟨p', hp', j, hj⟩ := mem_childOutSlotData_exists edgeChildTys consId waits a hb
    have h1 := congrArg Prod.fst hi
    dsimp only at h1
    rw [hj] at h1
    injection h1 with hpid _ _
    exact hnd.1 (hpid ▸ hp')

theorem lookupSlotDataVal_zip_nodup_append :
    ∀ {keys : List (SlotKey × DataTy)} {vals : List DataVal}
      (t_rest : List ((SlotKey × DataTy) × DataVal)),
      keys.Nodup → (hlen : vals.length = keys.length) →
      ∀ (i : Nat) (hi : i < keys.length),
        lookupSlotDataVal (keys.zip vals ++ t_rest) keys[i] = vals[i]'(by omega)
  | [], [], _, _, _, _, hi => by cases hi
  | k :: ks, v :: vs, t_rest, hnd, hlen, 0, _ => by
    simp [lookupSlotDataVal]
  | k :: ks, v :: vs, t_rest, hnd, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hne : k ≠ ks[i]'(Nat.lt_of_succ_lt_succ hi) := fun h => hnd.1 (h ▸ List.getElem_mem _)
    dsimp only [List.zip_cons_cons, List.cons_append, List.getElem_cons_succ,
      lookupSlotDataVal, List.findSome?_cons]
    rw [beq_false_of_ne hne]
    exact lookupSlotDataVal_zip_nodup_append t_rest hnd.2 (Nat.succ.inj hlen) i (Nat.lt_of_succ_lt_succ hi)

theorem zip_append_left_split {α β : Type _} {xs₀ xs₁ : List α} {ys : List β}
    (h : xs₀.length ≤ ys.length) :
    (xs₀ ++ xs₁).zip ys = xs₀.zip (ys.take xs₀.length) ++ xs₁.zip (ys.drop xs₀.length) := by
  have hs : ys = ys.take xs₀.length ++ ys.drop xs₀.length := (List.take_append_drop _ _).symm
  have hl : xs₀.length = (ys.take xs₀.length).length := by simp [h]
  calc (xs₀ ++ xs₁).zip ys
      = (xs₀ ++ xs₁).zip (ys.take xs₀.length ++ ys.drop xs₀.length) := by rw [← hs]
    _ = xs₀.zip (ys.take xs₀.length) ++ xs₁.zip (ys.drop xs₀.length) := List.zip_append hl

theorem extractChildVals_head_eq (edgeChildTys : AbsId → AbsId → List DataTy)
    (pid consId : AbsId) (waits_tl : List AbsId)
    (appliedTable : List ((SlotKey × DataTy) × DataVal))
    (hdisj : ∀ e ∈ appliedTable, ∀ i, e.1.1 ≠ SlotKey.childOut pid consId i)
    (pendSlots : List (SlotKey × DataTy))
    (hpend : ∀ p ∈ pendSlots, ∀ i, p.1 ≠ SlotKey.childOut pid consId i)
    (pendIns childIns : List DataVal)
    (hl_p : pendIns.length = pendSlots.length)
    (hl_c : (edgeChildTys pid consId).length ≤ childIns.length) :
    extractChildVals edgeChildTys pid consId
        (appliedTable ++
          (pendSlots ++ ((pid :: waits_tl).flatMap fun c =>
            (edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))).zip (pendIns ++ childIns)) =
      childIns.take (edgeChildTys pid consId).length := by
  let headSlots := (edgeChildTys pid consId).mapIdx fun i t => (SlotKey.childOut pid consId i, t)
  have hnd_h : headSlots.Nodup := nodup_mapIdx_childOut pid consId (edgeChildTys pid consId)
  have hl_h : (childIns.take (edgeChildTys pid consId).length).length = headSlots.length := by
    simp [headSlots, hl_c]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < (edgeChildTys pid consId).length
  · have hzip :
        (pendSlots ++ ((pid :: waits_tl).flatMap fun c =>
            (edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))).zip (pendIns ++ childIns) =
        pendSlots.zip pendIns ++
          (headSlots.zip (childIns.take (edgeChildTys pid consId).length) ++
            ((waits_tl.flatMap fun c => (edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t)).zip
              (childIns.drop (edgeChildTys pid consId).length))) := by
      rw [List.zip_append hl_p.symm, List.flatMap_cons]
      have h2 := zip_append_left_split (xs₀ := headSlots)
        (xs₁ := waits_tl.flatMap fun c => (edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))
        (ys := childIns) (by simp [headSlots, hl_c])
      rw [show headSlots.length = (edgeChildTys pid consId).length from by simp [headSlots]] at h2
      rw [show (List.mapIdx (fun i t => (SlotKey.childOut pid consId i, t)) (edgeChildTys pid consId) ++
          List.flatMap (fun c => List.mapIdx (fun i t => (SlotKey.childOut c consId i, t)) (edgeChildTys c consId)) waits_tl) =
          headSlots ++ waits_tl.flatMap (fun c => (edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t)) from rfl]
      rw [h2]
    have hnot_app : ∀ e ∈ appliedTable, e.1 ≠ (SlotKey.childOut pid consId j, (edgeChildTys pid consId)[j]'hj) :=
      fun e he heq => hdisj e he j (congrArg Prod.fst heq)
    have hnot_pend : ∀ e ∈ pendSlots.zip pendIns, e.1 ≠ (SlotKey.childOut pid consId j, (edgeChildTys pid consId)[j]'hj) :=
      fun e he heq => hpend e.1 (List.of_mem_zip he).1 j (congrArg Prod.fst heq)
    have hlk := lookupSlotDataVal_zip_nodup_append
      ((waits_tl.flatMap fun c => (edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t)).zip
        (childIns.drop (edgeChildTys pid consId).length))
      hnd_h hl_h j (by simpa [headSlots] using hj)
    simp only [extractChildVals, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_take]
    rw [List.getElem?_eq_getElem hj, ite_eq_left hj]
    dsimp only [Option.map_some]
    rw [hzip, lookupSlotDataVal_append_of_not_mem _ _ _ hnot_app,
        lookupSlotDataVal_append_of_not_mem _ _ _ hnot_pend]
    rw [List.getElem?_eq_getElem (by omega : j < childIns.length)]
    simpa [headSlots] using congrArg some hlk
  · simp only [extractChildVals, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_take]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    simp [hj]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem concreteChildEdgesIn_eq_extraInsEval
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    (ctx : NestedResCtx GF) (id_main : RegionVar → AbsId) (consId : AbsId) (r : RegionVar) :
    ∀ {parents : List RegionVar} {appliedTable : List ((SlotKey × DataTy) × DataVal)}
      {pendSlots : List (SlotKey × DataTy)} {pendIns childIns : List DataVal},
      pendIns.length = pendSlots.length →
      (parents.map id_main).Nodup →
      (∀ e ∈ appliedTable, ∀ ρ' ∈ parents, ∀ i, e.1.1 ≠ SlotKey.childOut (id_main ρ') consId i) →
      (∀ p ∈ pendSlots, ∀ ρ' ∈ parents, ∀ i, p.1 ≠ SlotKey.childOut (id_main ρ') consId i) →
      childIns.length = ((parents.map fun ρ' => (ρ', (ctx.edgeChildTys (id_main ρ') consId).length)).map Prod.snd).sum →
      concreteChildEdgesIn (GF := GF) outerChildEdge r
          (parents.map fun ρ' => (ρ', (ctx.edgeChildTys (id_main ρ') consId).length)) childIns =
        extraInsEval ctx consId (parents.map fun ρ' => (id_main ρ', outerChildEdge ρ' r))
          (appliedTable ++
            (pendSlots ++ (parents.map id_main).flatMap
              (fun pid => (ctx.edgeChildTys pid consId).mapIdx fun i t => (SlotKey.childOut pid consId i, t))).zip
              (pendIns ++ childIns)) := by
  intro parents
  induction parents with
  | nil =>
    intro appliedTable pendSlots pendIns childIns _ _ _ _ hlen
    cases childIns with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons ρ' rest ih =>
    intro appliedTable pendSlots pendIns childIns hl_p hnd happ hpend hlen
    rw [List.map_cons, List.nodup_cons] at hnd
    have hle : (ctx.edgeChildTys (id_main ρ') consId).length ≤ childIns.length := by
      simp only [List.map_cons, List.sum_cons] at hlen; omega
    have hmap_cons : List.map id_main (ρ' :: rest) = id_main ρ' :: List.map id_main rest := rfl
    have hmap2 : List.map (fun ρ' => (id_main ρ', outerChildEdge ρ' r)) (ρ' :: rest) =
        (id_main ρ', outerChildEdge ρ' r) :: List.map (fun ρ' => (id_main ρ', outerChildEdge ρ' r)) rest := rfl
    rw [hmap_cons]
    dsimp only [extraInsEval]
    rw [hmap2]
    dsimp only [List.foldr_cons]
    change (if (ctx.edgeChildTys (id_main ρ') consId).length ≤ childIns.length then
        iprop(outerChildEdge ρ' r (childIns.take (ctx.edgeChildTys (id_main ρ') consId).length) ∗
          concreteChildEdgesIn outerChildEdge r
            (rest.map fun x => (x, (ctx.edgeChildTys (id_main x) consId).length))
            (childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length))
      else iprop(False)) = _
    rw [ite_eq_left hle]
    have hhead : extractChildVals ctx.edgeChildTys (id_main ρ') consId
        (appliedTable ++
          (pendSlots ++ ((id_main ρ' :: rest.map id_main).flatMap fun c =>
            (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))).zip (pendIns ++ childIns)) =
        childIns.take (ctx.edgeChildTys (id_main ρ') consId).length :=
      extractChildVals_head_eq ctx.edgeChildTys (id_main ρ') consId (rest.map id_main) appliedTable
        (fun e he i => happ e he ρ' List.mem_cons_self i)
        pendSlots (fun p hp i => hpend p hp ρ' List.mem_cons_self i) pendIns childIns hl_p hle
    rw [hhead]
    let headSlots := (ctx.edgeChildTys (id_main ρ') consId).mapIdx fun i t => (SlotKey.childOut (id_main ρ') consId i, t)
    let appliedTable' := appliedTable ++ (pendSlots.zip pendIns ++ headSlots.zip (childIns.take (ctx.edgeChildTys (id_main ρ') consId).length))
    have happ' : ∀ e ∈ appliedTable', ∀ ρ'' ∈ rest, ∀ i, e.1.1 ≠ SlotKey.childOut (id_main ρ'') consId i := by
      intro e he ρ'' hρ'' i
      rcases List.mem_append.mp he with he_a | he_b
      · exact happ e he_a ρ'' (List.mem_cons_of_mem _ hρ'') i
      · rcases List.mem_append.mp he_b with he_p | he_h
        · exact hpend e.1 (List.of_mem_zip he_p).1 ρ'' (List.mem_cons_of_mem _ hρ'') i
        · have hm := (List.of_mem_zip he_h).1
          obtain ⟨j, _, heqj⟩ := List.mem_mapIdx.mp hm
          intro hbad
          have h1 : e.1.1 = SlotKey.childOut (id_main ρ') consId j := by rw [← heqj]
          rw [h1] at hbad
          injection hbad with heqid _ _
          exact hnd.1 (heqid ▸ List.mem_map_of_mem hρ'')
    have hlen' : (childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length).length =
        ((rest.map fun x => (x, (ctx.edgeChildTys (id_main x) consId).length)).map Prod.snd).sum := by
      simp only [List.map_cons, List.sum_cons] at hlen
      rw [List.length_drop]; omega
    have hih := ih (appliedTable := appliedTable') (pendSlots := []) (pendIns := [])
      (childIns := childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length)
      rfl hnd.2 happ' (fun p hp => by cases hp) hlen'
    have hzip_eq :
        (pendSlots ++ ((id_main ρ' :: rest.map id_main).flatMap fun c =>
            (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))).zip (pendIns ++ childIns) =
        pendSlots.zip pendIns ++
          headSlots.zip (childIns.take (ctx.edgeChildTys (id_main ρ') consId).length) ++
          ((rest.map id_main).flatMap fun c =>
            (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t)).zip
            (childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length) := by
      rw [List.zip_append hl_p.symm, List.flatMap_cons]
      have h2 := zip_append_left_split (xs₀ := headSlots)
        (xs₁ := (List.map id_main rest).flatMap fun c =>
          (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))
        (ys := childIns) (by simp [headSlots, hle])
      rw [show headSlots.length = (ctx.edgeChildTys (id_main ρ') consId).length from by simp [headSlots]] at h2
      rw [show (List.mapIdx (fun i t => (SlotKey.childOut (id_main ρ') consId i, t)) (ctx.edgeChildTys (id_main ρ') consId) ++
          List.flatMap (fun c => List.mapIdx (fun i t => (SlotKey.childOut c consId i, t)) (ctx.edgeChildTys c consId)) (List.map id_main rest)) =
          headSlots ++ (List.map id_main rest).flatMap fun c =>
            (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t) from rfl]
      rw [h2, List.append_assoc]
    have heq_tbl :
        (appliedTable ++
          (pendSlots ++ ((id_main ρ' :: rest.map id_main).flatMap fun c =>
            (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t))).zip (pendIns ++ childIns)) =
        appliedTable' ++
          ((rest.map id_main).flatMap fun c =>
            (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t)).zip
            (childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length) := by
      rw [hzip_eq]
      simp [appliedTable', List.append_assoc]
    rw [heq_tbl]
    have hih' :
        concreteChildEdgesIn (GF := GF) outerChildEdge r
          (rest.map fun x => (x, (ctx.edgeChildTys (id_main x) consId).length))
          (childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length) =
        extraInsEval ctx consId (rest.map fun x => (id_main x, outerChildEdge x r))
          (appliedTable' ++
            ((rest.map id_main).flatMap fun c =>
              (ctx.edgeChildTys c consId).mapIdx fun i t => (SlotKey.childOut c consId i, t)).zip
              (childIns.drop (ctx.edgeChildTys (id_main ρ') consId).length)) := by
      simpa using hih
    change iprop(outerChildEdge ρ' r (childIns.take (ctx.edgeChildTys (id_main ρ') consId).length) ∗
        concreteChildEdgesIn outerChildEdge r _ _) =
      iprop(outerChildEdge ρ' r (childIns.take (ctx.edgeChildTys (id_main ρ') consId).length) ∗
        extraInsEval ctx consId _ _)
    rw [hih']

theorem lookupPendingLoanInVal_zip_childOut (ctx : NestedResCtx GF)
    (appliedTable : List ((SlotKey × DataTy) × DataVal))
    (pendSlots : List (SlotKey × DataTy)) (pendIns : List DataVal)
    (childSlots : List (SlotKey × DataTy)) (childIns : List DataVal)
    (hl_p : pendIns.length = pendSlots.length)
    (hl_c : childIns.length = childSlots.length)
    (hnd_c : childSlots.Nodup)
    (ℓ : Loan) (τ : Ty) (k : Nat) (hk : k < childSlots.length)
    (hslot : ctx.loanChildSlot? ℓ = some childSlots[k].1)
    (htyp : eraseTyData τ = childSlots[k].2)
    (hnot_app : ∀ e ∈ appliedTable, e.1 ≠ (childSlots[k].1, eraseTyData τ))
    (hnot_pend : ∀ p ∈ pendSlots, p ≠ (childSlots[k].1, eraseTyData τ)) :
    lookupPendingLoanInVal ctx
        (appliedTable ++ (pendSlots ++ childSlots).zip (pendIns ++ childIns)) ℓ τ =
      childIns[k]'(by omega) := by
  dsimp only [lookupPendingLoanInVal]
  rw [hslot]
  dsimp only
  have hnot_pend' : ∀ e ∈ pendSlots.zip pendIns, e.1 ≠ (childSlots[k].1, eraseTyData τ) :=
    fun e he => hnot_pend e.1 (List.of_mem_zip he).1
  rw [List.zip_append hl_p.symm]
  rw [lookupSlotDataVal_append_of_not_mem _ _ _ hnot_app,
      lookupSlotDataVal_append_of_not_mem _ _ _ hnot_pend']
  have hpair : (childSlots[k].1, eraseTyData τ) = childSlots[k] := by
    rw [htyp]
  rw [hpair]
  exact lookupSlotDataVal_zip_nodup hnd_c hl_c k hk

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_eq_concrete_aux {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF} {r : RegionVar}
    (inTable : List ((SlotKey × DataTy) × DataVal)) (childIns : List DataVal) :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)} {retHVs : List DataVal} {off : Nat},
      (hlen_s : ps.length = slots.length) →
      (hlen_c : off + ps.length = childIns.length) →
      (∀ i (hi : i < ps.length), match ps[i], slots[i]'(by omega) with
        | .pendingProjBorrows m_ℓ m_τ [r'], (ℓ_pl, τ') =>
            r' = r ∧ m_τ = τ' ∧
            ctx.resLoan m_ℓ = resLoan ℓ_pl ∧
            (∃ dty, giveBackDataTy? [r] m_τ = some dty) ∧
            lookupPendingLoanInVal ctx inTable m_ℓ m_τ = childIns[off + i]'(by omega)
        | _, _ => False) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable ps retHVs =
        concretePendingProjOutputs γt M resLoan r (childIns.drop off) slots retHVs := by
  intro ps
  induction ps with
  | nil =>
    intro slots retHVs off hlen_s hlen_c _
    cases slots with
    | cons _ _ => simp at hlen_s
    | nil =>
      have hdrop : childIns.drop off = [] := List.drop_eq_nil_of_le (by simp at hlen_c; omega)
      rw [hdrop]
      cases retHVs <;> rfl
  | cons p ps ih =>
    intro slots retHVs off hlen_s hlen_c hi
    cases slots with
    | nil => simp at hlen_s
    | cons sl slots =>
      rcases sl with ⟨ℓ_pl, τ'⟩
      have h0 := hi 0 (by simp)
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => cases h0
      | pendingProjBorrows m_ℓ m_τ rs =>
        cases rs with
        | nil => cases h0
        | cons r' rs' =>
          cases rs' with
          | cons _ _ => cases h0
          | nil =>
            obtain ⟨hr_eq, hτ_eq, hres, ⟨dty, hdty⟩, hlk⟩ := h0
            subst hτ_eq
            have hcons : childIns.drop off = childIns[off]'(by simp at hlen_c; omega) :: childIns.drop (off + 1) :=
              List.drop_eq_getElem_cons (by simp at hlen_c; omega)
            rw [hcons]
            dsimp only [absPendingProjOutputs, concretePendingProjOutputs]
            rw [hr_eq, hdty]
            cases retHVs with
            | nil => rfl
            | cons hv_ret retHVs =>
              have hlk' : lookupPendingLoanInVal ctx inTable m_ℓ m_τ = childIns[off]'(by simp at hlen_c; omega) := by
                simpa using hlk
              have hatom : pendingProjBorrowAtom (GF := GF) γt M ctx m_ℓ m_τ [r]
                    (lookupPendingLoanInVal ctx inTable m_ℓ m_τ) hv_ret =
                  pendingProjBorrowAtom γt M (mkConcreteResCtx (fun _ _ _ => iprop(emp)) resLoan)
                    ℓ_pl m_τ [r] (childIns[off]'(by simp at hlen_c; omega)) hv_ret := by
                simp [pendingProjBorrowAtom, mkConcreteResCtx, hres, hlk']
              have htl := ih (slots := slots) (retHVs := retHVs) (off := off + 1)
                (Nat.succ.inj hlen_s) (by simp only [List.length_cons] at hlen_c; omega)
                (fun i hi' => by
                  have hnext := hi (i + 1) (Nat.succ_lt_succ hi')
                  simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnext)
              dsimp only at htl ⊢
              rw [hatom, htl]

theorem val_activeLoansMut_lengths (v : Val) :
    v.activeLoansMutI.length = (activeLoanMutTys v).length ∧
      v.activeLoansMutData.length = (activeLoanMutTys v).length := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.activeLoansMutI, activeLoanMutTys, Val.activeLoansMutData]
  | loanMut _ _ =>
    simp [Val.activeLoansMutI, activeLoanMutTys, Val.activeLoansMutData]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.activeLoansMutI, activeLoanMutTys, Val.activeLoansMutData, ih₀.1, ih₀.2, ih₁.1, ih₁.2]
  | left v _ ih | right v _ ih | loanShr _ v ih | borrowMut _ v ih =>
    simp [Val.activeLoansMutI, activeLoanMutTys, Val.activeLoansMutData, ih.1, ih.2]

theorem val_activeBorrowsMut_lengths (v : Val) :
    v.activeBorrowsMutI.length = (activeBorrowMutTys v).length ∧
      v.activeBorrowsMutData.length = (activeBorrowMutTys v).length := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.activeBorrowsMutI, activeBorrowMutTys, Val.activeBorrowsMutData]
  | borrowMut _ _ =>
    simp [Val.activeBorrowsMutI, activeBorrowMutTys, Val.activeBorrowsMutData]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.activeBorrowsMutI, activeBorrowMutTys, Val.activeBorrowsMutData, ih₀.1, ih₀.2, ih₁.1, ih₁.2]
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp [Val.activeBorrowsMutI, activeBorrowMutTys, Val.activeBorrowsMutData, ih.1, ih.2]

theorem regionAbs_numLoansMut_eq (A : RegionAbs) :
    A.numLoansMut = (regionAbsLoanMutTys A).length := by
  dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, (val_activeLoansMut_lengths v).1, ih]

theorem regionAbs_loansMutData_length (A : RegionAbs) :
    A.loansMutData.length = A.numLoansMut := by
  rw [regionAbs_numLoansMut_eq]
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, (val_activeLoansMut_lengths v).2, ih]

theorem regionAbs_numBorrowsMut_eq (A : RegionAbs) :
    A.numBorrowsMut = (regionAbsBorrowMutTys A).length := by
  dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, (val_activeBorrowsMut_lengths v).1, ih]

theorem regionAbs_borrowsMutData_length (A : RegionAbs) :
    A.borrowsMutData.length = A.numBorrowsMut := by
  rw [regionAbs_numBorrowsMut_eq]
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, (val_activeBorrowsMut_lengths v).2, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrInputs_append_ns {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (ps₀ ps₁ : List AbsProj) :
    absProjShrInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
      absProjShrInputs γt S_sym ps₀ ∗ absProjShrInputs γt S_sym ps₁ := by
  induction ps₀ with
  | nil => exact BI.emp_sep.symm
  | cons p ps₀ ih =>
    cases p with
    | projLoans _ _ _ =>
      dsimp only [List.cons_append, absProjShrInputs]
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_append_here {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (ps₀ ps₁ : List AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
      absProjShrOutputs γt S_sym ps₀ ∗ absProjShrOutputs γt S_sym ps₁ := by
  induction ps₀ with
  | nil => exact BI.emp_sep.symm
  | cons p ps₀ ih =>
    cases p with
    | projBorrows _ _ _ =>
      dsimp only [List.cons_append, absProjShrOutputs]
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrInputs_of_noProjLoans {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {ps : List AbsProj} (hn : ∀ p ∈ ps, p.isProjLoans = Bool.false) :
    absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h0 := hn p List.mem_cons_self
    have htl := ih (fun q hq => hn q (List.mem_cons_of_mem _ hq))
    cases p with
    | projLoans _ _ _ => simp [AbsProj.isProjLoans] at h0
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_of_noProjBorrows {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {ps : List AbsProj} (hn : ∀ p ∈ ps, p.isProjBorrows = Bool.false) :
    absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h0 := hn p List.mem_cons_self
    have htl := ih (fun q hq => hn q (List.mem_cons_of_mem _ hq))
    cases p with
    | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at h0
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProj_of_noPending {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)}
    {ps : List AbsProj} (hn : ∀ p ∈ ps, p.isPending = Bool.false) :
    ps.filterMap AbsProj.pendingProjLoansSlotData? = [] ∧
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] ∧
      absPendingProjInputs (GF := GF) γt ctx ps [] = iprop(emp) ∧
      absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) ∧
      absPendingProjOutputs (GF := GF) γt M ctx inTable ps [] = iprop(emp) ∧
      absPendingProjShrOutputs (GF := GF) γt M ctx ps = iprop(emp) := by
  induction ps with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    have h0 := hn p List.mem_cons_self
    have htl := ih (fun q hq => hn q (List.mem_cons_of_mem _ hq))
    cases p with
    | pendingProjLoans _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h0
    | pendingProjBorrows _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at h0
    | projLoans _ _ _ | projBorrows _ _ _ =>
      exact ⟨by simpa [AbsProj.pendingProjLoansSlotData?] using htl.1,
        by simpa [AbsProj.pendingProjBorrowsSlotData?] using htl.2.1,
        htl.2.2.1, htl.2.2.2.1, htl.2.2.2.2.1, htl.2.2.2.2.2⟩

theorem regionAbs_containsBorrowShrRes_mem_iff (vals : List Val) (ℓ : Loan) :
    (vals.any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
      ∃ v ∈ vals, v.containsBorrowShrRes ℓ = Bool.true := by
  simp [List.any_eq_true]

theorem regionAbs_containsLoanShr_of_mem_vals {A : RegionAbs} {v : Val} {ℓ : Loan}
    (hv : v ∈ A.vals) (hc : v.containsLoanShr ℓ = Bool.true) :
    A.containsLoanShr ℓ = Bool.true := by
  dsimp only [RegionAbs.containsLoanShr]
  rw [List.any_eq_true]
  exact ⟨v, hv, hc⟩

theorem rawShrTokBag_perm_ns {γt : LLBC.ThreadId} :
    ∀ {xs ys : List (LLBC.Loan × ShrFrac × LLBC.Val)},
      xs.Perm ys → rawShrTokBag (GF := GF) γt xs ⊣⊢ rawShrTokBag γt ys
  | _, _, .nil => .rfl
  | _, _, .cons _ h => by dsimp only [rawShrTokBag]; exact BI.sep_congr_right (rawShrTokBag_perm_ns h)
  | _, _, .swap x y l => by
    dsimp only [rawShrTokBag]
    exact (BI.sep_assoc.symm.trans (BI.sep_congr_left BI.sep_comm)).trans BI.sep_assoc
  | _, _, .trans h₁ h₂ => (rawShrTokBag_perm_ns h₁).trans (rawShrTokBag_perm_ns h₂)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_emp (ctx : NestedResCtx GF) (prodId : AbsId) :
    ∀ (cids : List AbsId) (cvs : List DataVal),
      (∀ cid ∈ cids, ∀ v, ctx.remAbs prodId cid v = iprop(emp)) →
      cvs.length = (cids.flatMap (ctx.edgeChildTys prodId)).length →
      (emp : IProp GF) ⊢ absChildOutOutputs ctx prodId cids cvs
  | [], [], _, _ => .rfl
  | [], _ :: _, _, hl => by simp at hl
  | cid :: cids, cvs, hrem, hl => by
    simp only [List.flatMap_cons, List.length_append] at hl
    have hle : (ctx.edgeChildTys prodId cid).length ≤ cvs.length := by omega
    dsimp only [absChildOutOutputs]
    rw [ite_eq_left hle, hrem cid List.mem_cons_self]
    refine BI.sep_emp.mpr.trans (BI.sep_mono .rfl (absChildOutOutputs_emp ctx prodId cids
      (cvs.drop (ctx.edgeChildTys prodId cid).length)
      (fun c hc => hrem c (List.mem_cons_of_mem _ hc))
      (by rw [List.length_drop]; omega)))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_emp (ctx : NestedResCtx GF) (prodId : AbsId) :
    ∀ (cids : List AbsId),
      (∀ cid ∈ cids, ctx.remAbsShr prodId cid = iprop(emp)) →
      (emp : IProp GF) ⊢ absChildOutShrOutputs ctx prodId cids
  | [], _ => .rfl
  | cid :: cids, hrem => by
    dsimp only [absChildOutShrOutputs]
    rw [hrem cid List.mem_cons_self]
    exact BI.sep_emp.mpr.trans (BI.sep_mono .rfl
      (absChildOutShrOutputs_emp ctx prodId cids (fun c hc => hrem c (List.mem_cons_of_mem _ hc))))

private theorem edgeSliceAux_nil (ect : AbsId → AbsId → List DataTy) (prodId consId : AbsId) :
    ∀ cs : List AbsId, edgeSliceAux ect prodId consId cs [] = []
  | [] => rfl
  | _ :: cs => by
    dsimp only [edgeSliceAux]
    split
    · simp
    · simp only [List.drop_nil]; exact edgeSliceAux_nil ect prodId consId cs

private theorem edgeSliceAux_eq_self_of_all_eq
    (ect : AbsId → AbsId → List DataTy) (prodId : AbsId) :
    ∀ {cs : List AbsId} {consId : AbsId} {vs : List DataVal},
      consId ∈ cs →
      (∀ c ∈ cs, ect prodId c = cs.flatMap (ect prodId)) →
      vs.length = (cs.flatMap (ect prodId)).length →
      edgeSliceAux ect prodId consId cs vs = vs
  | [], _, _, hmem, _, _ => by cases hmem
  | c :: cs, consId, vs, hmem, hall, hlen => by
    dsimp only [edgeSliceAux]
    by_cases hceq : c = consId
    · simp only [hceq, beq_self_eq_true, ↓reduceIte]
      have hl : (ect prodId consId).length = vs.length := by
        rw [hlen, ← hceq]; exact congrArg List.length (hall c List.mem_cons_self)
      exact List.take_of_length_le (Nat.le_of_eq hl.symm)
    · have hbf : (c == consId) = Bool.false := beq_false_of_ne hceq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hc_in : consId ∈ cs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hceq)
      have hsub : (ect prodId consId).length ≤ (cs.flatMap (ect prodId)).length := by
        obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hc_in
        rw [hsp, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
        omega
      have h0 := congrArg List.length (hall c List.mem_cons_self)
      have h1 := congrArg List.length (hall consId hmem)
      simp only [List.flatMap_cons, List.length_append] at h0 h1 hlen
      have hlen0 : vs.length = 0 := by omega
      have hvs_nil : vs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hvs_nil
      simpa using edgeSliceAux_nil ect prodId consId cs

theorem concreteAbsInterpOuterNestedG_to_ownAbsEntry
    {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_post : SemEnv Eff}
    {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar} {id_pipe : RegionVar → AbsId}
    {A : RegionAbs} {projs_in projs_out : List AbsProj}
    {ps_dir ps_nest a_out_vals : List Val}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs shrArgs_l shrRets_l : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {loansIn : List (LLBC.Loan × Ty)}
    {projMutIn projShrIn projMutOut projShrOut : List (Ty × LLBC.Val)}
    {b_main : BackClosure Eff} {pureShr : Bool}
    (habs_eq : A.vals = (ps_dir ++ ps_nest) ++ a_out_vals)
    (hprojs_eq : A.projs = projs_in ++ projs_out)
    (hwaits : A.waitsOn = [])
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hback : ρ_post.getBack A.absId = some b_main)
    (hrem_emp : ∀ cid v, ctx'.remAbs A.absId cid v = iprop(emp))
    (hremShr_eq : ∀ ρ_in ∈ waitingInners, ctx'.remAbsShr A.absId (id_pipe ρ_in) = outerChildEdgeShr r ρ_in)
    (hcons_eq : ctx'.consumers A.absId = waitingInners.map id_pipe)
    (hedge_eq : ∀ ρ_in ∈ waitingInners, ctx'.edgeChildTys A.absId (id_pipe ρ_in) = ctx'.childTys A.absId)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hnest_nil : ps_nest.flatMap activeBorrowMutTys = [])
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hmut_res : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ ps_dir ++ ps_nest, activeLoanMutTys v = [])
    (hout_bms_nil : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hresBor : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true →
        ctx'.resBor p.1 = resBor (L' p.1))
    (hpm_in : ∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hpm_out : ∀ hvs, hvs.length = projMutOut.length →
        concreteProjMut (GF := GF) γt r projMutOut hvs ⊢ absProjMutOutputs γt S_sym' projs_in hvs)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn)
    (hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' projs_in)
    (hshrs_perm : (shrTokAt r shrRets_l).Perm
        (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
          shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r shrArgs_l).Perm
        (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, e.ρ = r → ∃ hv, S' e.ℓ_out = some (e.u_pl, hv))
    (hS_in : ∀ x ∈ inShrs, x.1 = r → ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r → A.containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsTopBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) :
    TriplesAddrAgree L' S' (NestedShrTriple A.vals) ∗
      ConcreteAbsInterpOuterNestedG (GF := GF) γt M resBor resLoan outerChildEdge outerChildEdgeShr
        r waitingInners
        loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
        (shrTokAt r shrRets_l) (shrTokAt r shrArgs_l) (ctx'.childTys A.absId).length b_main pureShr ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ_post ctx'
        (shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
        (shrFoldNested (inShrs.filter (fun x => x.1 == r)))
        A (waitingInners.map fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)) [] := by
  let q_req := shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
  let f_out := shrFoldNested (inShrs.filter (fun x => x.1 == r))
  have hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false := by
    intro p hp
    rw [hprojs_eq] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (hno_pl_in p hp).2
    · exact (hno_pb_out p hp).2
  obtain ⟨hp_l_nil, hp_b_nil, hp_in_emp, hp_sin_emp, hp_out_emp, hp_sout_emp⟩ :=
    absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx')
      (inTable := []) hno_pend_all
  have hloans_eq : regionAbsLoanMutTys A = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys]; rw [habs_eq, List.flatMap_append]
    have hnil : (ps_dir ++ ps_nest).flatMap activeLoanMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; exact hin_loans_nil
    rw [hnil, List.nil_append, hmut_out]
  have hbms_eq : regionAbsBorrowMutTys A = ps_dir.flatMap activeBorrowMutTys := by
    dsimp only [regionAbsBorrowMutTys]; rw [habs_eq, List.flatMap_append, List.flatMap_append]
    have hnil : a_out_vals.flatMap activeBorrowMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; exact hout_bms_nil
    rw [hnest_nil, hnil, List.append_nil, List.append_nil]
  have hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn := by
    rw [hloans_eq, hloans_in]
    suffices hgen : ∀ (ms : List RetMutLeafN), (∀ m ∈ ms, L' m.ℓ_out = m.ℓ_pl) →
        List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)) from
      hgen muts hmut_L
    intro ms hL
    induction ms with
    | nil => exact .nil
    | cons m ms ih =>
      by_cases hm : (m.ρ == r) = Bool.true
      · simp only [List.filter_cons, hm, ↓reduceIte, List.map_cons]
        exact .cons ⟨hL m List.mem_cons_self, rfl⟩ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hfa_res : List.Forall₂ (fun a b => ctx'.resLoan a.1 = (mkConcreteResCtx resBor resLoan).resLoan b.1 ∧ a.2 = b.2)
      (regionAbsLoanMutTys A) loansIn := by
    rw [hloans_eq, hloans_in]
    suffices hgen : ∀ (ms : List RetMutLeafN), (∀ m ∈ ms, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl) →
        List.Forall₂ (fun a b => ctx'.resLoan a.1 = (mkConcreteResCtx resBor resLoan).resLoan b.1 ∧ a.2 = b.2)
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)) from
      hgen muts hmut_res
    intro ms hR
    induction ms with
    | nil => exact .nil
    | cons m ms ih =>
      by_cases hm : (m.ρ == r) = Bool.true
      · simp only [List.filter_cons, hm, ↓reduceIte, List.map_cons]
        exact .cons ⟨hR m List.mem_cons_self, rfl⟩ (ih (fun x hx => hR x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hR x (List.mem_cons_of_mem _ hx))
  have hlen_loans : A.numLoansMut = loansIn.length := by
    rw [regionAbs_numLoansMut_eq, hfa_loans.length_eq]
  have hlen_projLoans : A.projLoansData.length = projMutIn.length := by
    have h0 : projs_in.filterMap AbsProj.projLoansSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
          ps.filterMap AbsProj.projLoansSlotData? = [] from
        hgen projs_in (fun p hp => (hno_pl_in p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    dsimp only [RegionAbs.projLoansData]; rw [hprojs_eq, List.filterMap_append, h0, List.nil_append]
    exact hpm_in_len
  have hlen_inSlots : A.numInSlots = loansIn.length + projMutIn.length := by
    dsimp only [RegionAbs.numInSlots, RegionAbs.inSlotData]
    rw [List.length_append, List.length_map, regionAbs_loansMutData_length, hlen_loans, hlen_projLoans]
  have hlen_pendIn : A.pendingProjLoansData.length = 0 := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hp_l_nil]; rfl
  have hlen_childOut : (A.childOutSlotData ctx'.edgeChildTys).length = 0 := by
    dsimp only [RegionAbs.childOutSlotData]; rw [hwaits]; rfl
  have hlen_allIn : (A.allInSlotData ctx'.edgeChildTys).length = loansIn.length + projMutIn.length := by
    dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
    change A.numInSlots + A.pendingProjLoansData.length + (A.childOutSlotData ctx'.edgeChildTys).length = _
    rw [hlen_inSlots, hlen_pendIn, hlen_childOut]; omega
  have hlen_bms : A.numBorrowsMut = borrowsOut.length := by
    rw [regionAbs_numBorrowsMut_eq, hbms_eq, ← hbor_fa.length_eq]
  have hlen_projBors : A.projBorrowsData.length = projMutOut.length := by
    have h0 : projs_out.filterMap AbsProj.projBorrowsSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
          ps.filterMap AbsProj.projBorrowsSlotData? = [] from
        hgen projs_out (fun p hp => (hno_pb_out p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp0
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projBorrowsSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    dsimp only [RegionAbs.projBorrowsData]; rw [hprojs_eq, List.filterMap_append, h0, List.append_nil]
    exact hpm_out_len
  have hlen_outSlots : A.numOutSlots = borrowsOut.length + projMutOut.length := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.outSlotData]
    rw [List.length_append, List.length_map, regionAbs_borrowsMutData_length, hlen_bms, hlen_projBors]
  have hlen_pendOut : A.pendingProjBorrowsData.length = 0 := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hp_b_nil]; rfl
  have hlen_allOut : A.allOutSlotData.length = borrowsOut.length + projMutOut.length := by
    dsimp only [RegionAbs.allOutSlotData]; rw [List.length_append]
    change A.numOutSlots + A.pendingProjBorrowsData.length = _
    rw [hlen_outSlots, hlen_pendOut]; omega
  have hqreq_dom : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true := by
    intro ℓ hℓ
    rw [shrFoldNested_isSome_iff] at hℓ
    obtain ⟨x, hx, rfl⟩ := hℓ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    exact hshrs_mem e he_m (beq_iff_eq.mp he_r)
  have hfout_dom : ∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ := by
    intro ℓ
    apply Bool.eq_iff_iff.mpr
    rw [shrFoldNested_isSome_iff]
    dsimp only [RegionAbs.containsTopBorrowShrRes]
    rw [habs_eq, List.any_append]
    have hout_f : (a_out_vals.any (Val.containsTopBorrowShrRes ℓ)) = Bool.false :=
      Bool.eq_false_iff.mpr fun ht => by
        rw [List.any_eq_true] at ht
        obtain ⟨v, hv, hvc⟩ := ht
        rw [hout_no_bsr v hv ℓ] at hvc
        cases hvc
    rw [hout_f, Bool.or_false, hin_bsr ℓ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
      exact ⟨x, hx_m, beq_iff_eq.mp hx_r, rfl⟩
    · rintro ⟨x, hx, hxr, rfl⟩
      exact ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxr⟩, rfl⟩
  have hmap_shrs :
      ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
          (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) := by
    suffices hgen : ∀ (es : List RetShrLeafN), (∀ e ∈ es, L' e.ℓ_out = e.ℓ_pl) →
        ((es.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
            (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt r (es.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) from
      hgen shrs hshr_L
    intro es hL
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases he : (e.ρ == r) = Bool.true
      · simp only [List.filter_cons, List.map_cons, he, ↓reduceIte, shrTokAt]
        rw [hL e List.mem_cons_self]
        exact congrArg _ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, List.map_cons, he, Bool.false_eq_true, ↓reduceIte, shrTokAt]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hmap_inShrs :
      (inShrs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) := by
    suffices hgen : ∀ (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
        (xs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt r (xs.map fun x => (x.1, L' x.2.1, x.2.2)) from
      hgen inShrs
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : (x.1 == r) = Bool.true
      · simp only [List.filter_cons, List.map_cons, hx, ↓reduceIte, shrTokAt]
        exact congrArg _ ih
      · simp only [List.filter_cons, List.map_cons, hx, Bool.false_eq_true, ↓reduceIte, shrTokAt]
        exact ih
  have hbor_fa' : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (regionAbsBorrowMutTys A) := by
    rw [hbms_eq]
    exact hbor_fa
  have hS_shrs_f : ∀ x ∈ (shrs.filter (fun e => e.ρ == r)).map (fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)),
      ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    exact hS_shrs e he_m (beq_iff_eq.mp he_r)
  have hS_in_f : ∀ x ∈ inShrs.filter (fun x => x.1 == r), ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx
    obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
    exact hS_in x hx_m (beq_iff_eq.mp hx_r)
  have hpm_in' : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs := by
    intro hvs hl
    have h0 : projs_in.filterMap AbsProj.projLoansSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
          ps.filterMap AbsProj.projLoansSlotData? = [] from
        hgen projs_in (fun p hp => (hno_pl_in p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    have hap := (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := projs_in) (ps₁ := projs_out) (hvs₀ := []) (hvs₁ := hvs)
      (congrArg List.length h0).symm).mp
    have hemp_in : (absProjMutInputs (GF := GF) γt S_sym' projs_in []) ⊣⊢ iprop(emp) :=
      (absProjMutInputs_of_noProjLoans (fun p hp => (hno_pl_in p hp).1)).2
    rw [hprojs_eq]
    refine hap.trans ((BI.sep_mono hemp_in.mp (hpm_in hvs hl)).trans BI.emp_sep.mp)
  have hpm_out' : ∀ hvs, hvs.length = projMutOut.length →
      concreteProjMut (GF := GF) γt r projMutOut hvs ⊢ absProjMutOutputs γt S_sym' A.projs hvs := by
    intro hvs hl
    have hap := (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := projs_in) (ps₁ := projs_out) (hvs₀ := hvs) (hvs₁ := []) (hl.trans hpm_out_len.symm)).mpr
    rw [List.append_nil] at hap
    have hemp_out : iprop(emp) ⊢ absProjMutOutputs (GF := GF) γt S_sym' projs_out [] := by
      have hcr : (emp : IProp GF) ⊢ concreteProjMut γt r [] [] := by
        dsimp only [concreteProjMut]; exact BI.true_intro
      exact hcr.trans
        (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows (r := r) (fun p hp => (hno_pb_out p hp).1)).2
    rw [hprojs_eq]
    refine BI.sep_emp.mpr.trans ?_
    refine (BI.sep_mono (hpm_out hvs hl) hemp_out).trans hap
  have hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn := by
    rw [hprojs_eq]
    refine (absProjShrInputs_append_ns projs_in projs_out).mp.trans ?_
    rw [absProjShrInputs_of_noProjLoans (fun p hp => (hno_pl_in p hp).1)]
    exact BI.emp_sep.mp.trans hps_in
  have hps_out' : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym' A.projs := by
    rw [hprojs_eq]
    have hap := (absProjShrOutputs_append_here (GF := GF) (γt := γt) (S_sym := S_sym') projs_in projs_out).mpr
    rw [absProjShrOutputs_of_noProjBorrows (fun p hp => (hno_pb_out p hp).1)] at hap
    exact hps_out.trans (BI.sep_emp.mpr.trans hap)
  have hedges_shr_ent : ∀ (ws : List RegionVar), (∀ ρ_in ∈ ws, ρ_in ∈ waitingInners) →
      ([∗list] ρ_in ∈ ws, outerChildEdgeShr r ρ_in) ⊢
        absChildOutShrOutputs ctx' A.absId (ws.map id_pipe) := by
    intro ws hsub
    induction ws with
    | nil => exact .rfl
    | cons ρ_in rest ih =>
      simp only [List.map_cons, absChildOutShrOutputs]
      rw [hremShr_eq ρ_in (hsub ρ_in List.mem_cons_self)]
      exact BI.sep_mono .rfl (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
  dsimp only [ConcreteAbsInterpOuterNestedG, OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨Htriples, Hconc⟩
  isplitl [Htriples]; · iexact Htriples
  iexists b_main, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback, hqreq_dom, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · exact BI.Affine.affine
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · ipureintro; exact hfout_dom
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure_conc
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr Hraw _ Hpsi _ _ _
    have hq_raw : shrTokBag (GF := GF) γt L' S' q_req ls_in ⊢
        rawShrTokBag γt (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) := by
      rw [← hmap_shrs]
      exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    ihave Hpin := hps_in' $$ Hpsi
    icases Hpin with ⟨Hsym_ret, Hcp_in⟩
    imod Hpure_conc $$ %(hpure hp.1 hp.2) [Hqraw Hsym_ret] Hcp_in with ⟨Hshr_out, Hcp_out, Hedges_shr⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    rw [hp_sout_emp]
    isplitl []; · ipureintro; trivial
    isplitl [Hedges_shr]
    · rw [hcons_eq]; iapply (hedges_shr_ent waitingInners fun _ h => h); iexact Hedges_shr
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun_conc
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_ins, %hnd_in, %hcov_in⟩
      Hwp Hmut Hpmut _ _ _ _ _ _ _ Hshr Hraw _ Hpsi
    rw [hlen_allIn] at hlen_ins
    have hmut_le : loansIn.length ≤ allIns.length := by omega
    have hpm_len : (allIns.drop loansIn.length).length = projMutIn.length := by
      rw [List.length_drop, hlen_ins]; omega
    have hloans_take : allIns.take A.numLoansMut = allIns.take loansIn.length := by
      rw [hlen_loans]
    have hpm_drop : (allIns.drop A.numLoansMut).take A.projLoansData.length = allIns.drop loansIn.length := by
      rw [hlen_loans, hlen_projLoans]
      exact List.take_of_length_le (Nat.le_of_eq hpm_len)
    irevert Hmut Hpmut
    rw [hloans_take, hpm_drop, absMutLoanInputsNested_map_loans hfa_loans]
    iintro Hmut Hpmut
    ihave Hpmut_c := hpm_in' (allIns.drop loansIn.length) hpm_len $$ Hpmut
    have hq_raw : shrTokBag (GF := GF) γt L' S' q_req ls_in ⊢
        rawShrTokBag γt (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) := by
      rw [← hmap_shrs]
      exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    imod Hfun_conc $$ %allIns %nestedIns %Φ_panic %Ψ %hlen_ins Hwp Hmut Hpmut_c [Hqraw Hsym_ret] Hcp_in with
      ⟨%retAllHVs, %hlen_ret, HΨ, Hbm_c, Hpm_c, Hres_c, Hedges, Hedges_shr, Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    iexists retAllHVs, ls_out
    isplitl []
    · ipureintro; exact ⟨by rw [hlen_allOut]; exact hlen_ret, hls_out⟩
    iframe HΨ
    rw [hlen_allOut, hlen_outSlots, hlen_bms]
    have htk_eq : (retAllHVs.take (borrowsOut.length + projMutOut.length)).take
        (borrowsOut.length + projMutOut.length) =
        retAllHVs.take (borrowsOut.length + projMutOut.length) := by
      rw [List.take_take, Nat.min_self]
    rw [htk_eq]
    isplitl [Hbm_c]
    · iapply concreteAbsMutOutputsNested_to_absMutBorrowOutputsNested hbor_fa' hresBor
      iexact Hbm_c
    isplitl [Hpm_c]
    · iapply hpm_out' _ (by
        rw [List.length_drop, List.length_take]
        omega)
      iexact Hpm_c
    isplitl []
    · have hdrop_pend : (retAllHVs.take (borrowsOut.length + projMutOut.length)).drop
          (borrowsOut.length + projMutOut.length) = [] :=
        List.drop_eq_nil_of_le (List.length_take_le _ retAllHVs)
      have hp_out_any := (absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx')
        (inTable := [] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip allIns) hno_pend_all).2.2.2.2.1
      rw [hdrop_pend, hp_out_any]; ipureintro; trivial
    isplitl [Hres_c]
    · irevert Hres_c
      rw [absNestedLoanResiduals_map_loans hfa_res, ← hloans_take]
      iintro Hres_c; iexact Hres_c
    have hcvs_len : (retAllHVs.drop (borrowsOut.length + projMutOut.length)).length =
        (ctx'.childTys A.absId).length := by
      rw [List.length_drop, hlen_ret]; omega
    isplitl []
    · iapply (absChildOutOutputs_emp ctx' A.absId (ctx'.consumers A.absId)
        (retAllHVs.drop (borrowsOut.length + projMutOut.length))
        (fun cid _ => hrem_emp cid) hcvs_len)
      ipureintro; trivial
    isplitl [Hedges_shr]
    · rw [hcons_eq]; iapply (hedges_shr_ent waitingInners fun _ h => h); iexact Hedges_shr
    iframe Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    isplitl [Hedges]
    · have hedges_ent : ∀ (ws : List RegionVar), (∀ ρ_in ∈ ws, ρ_in ∈ waitingInners) →
          ([∗list] ρ_in ∈ ws, outerChildEdge r ρ_in (retAllHVs.drop (borrowsOut.length + projMutOut.length))) ⊢
            extraOutsEval (GF := GF) ctx' A.absId (ws.map fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in))
              (retAllHVs.drop (borrowsOut.length + projMutOut.length)) := by
        intro ws hsub
        induction ws with
        | nil => exact .rfl
        | cons ρ_in rest ih =>
          dsimp only [List.map_cons, extraOutsEval, List.foldr_cons]
          have hslice : edgeSliceOf ctx' A.absId (id_pipe ρ_in)
              (retAllHVs.drop (borrowsOut.length + projMutOut.length)) =
              retAllHVs.drop (borrowsOut.length + projMutOut.length) := by
            dsimp only [edgeSliceOf]
            rw [hcons_eq]
            refine edgeSliceAux_eq_self_of_all_eq ctx'.edgeChildTys A.absId
              (List.mem_map_of_mem (hsub ρ_in List.mem_cons_self))
              (fun cid hcid => ?_) (by simpa [NestedResCtx.childTys, hcons_eq] using hcvs_len)
            obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hcid
            exact (hedge_eq ρ' hρ').trans (by dsimp only [NestedResCtx.childTys]; rw [hcons_eq])
          refine BI.sep_mono ?_ (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          dsimp only
          rw [hslice]
      iapply (hedges_ent waitingInners fun _ h => h); iexact Hedges
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjInputs_append_right_borrows {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₁, ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R) →
      absPendingProjInputs (GF := GF) γt ctx (ps₀ ++ ps₁) hvs =
        absPendingProjInputs γt ctx ps₀ hvs := by
  intro ps₀
  induction ps₀ with
  | nil =>
    intro ps₁ hvs hp
    induction ps₁ with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, R, rfl⟩ := hp p List.mem_cons_self
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | cons p ps₀ ih =>
    intro ps₁ hvs hp
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjInputs]
      cases giveBackDataTy? R τ with
      | none => dsimp only; rw [ih hp]
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => dsimp only; rw [ih hp]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih hp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrInputs_append_right_borrows {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₀ ps₁ : List AbsProj},
      (∀ p ∈ ps₁, ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R) →
      absPendingProjShrInputs (GF := GF) γt ctx (ps₀ ++ ps₁) =
        absPendingProjShrInputs γt ctx ps₀ := by
  intro ps₀
  induction ps₀ with
  | nil =>
    intro ps₁ hp
    induction ps₁ with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, R, rfl⟩ := hp p List.mem_cons_self
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | cons p ps₀ ih =>
    intro ps₁ hp
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjShrInputs]
      rw [ih hp]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih hp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_append_left_loans {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₀, ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₀ ++ ps₁) hvs =
        absPendingProjOutputs γt M ctx inTable ps₁ hvs := by
  intro ps₀
  induction ps₀ with
  | nil => intro _ _ _; rfl
  | cons p ps₀ ih =>
    intro ps₁ hvs hp
    obtain ⟨ℓ, τ, R, rfl⟩ := hp p List.mem_cons_self
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrOutputs_append_left_loans {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} :
    ∀ {ps₀ ps₁ : List AbsProj},
      (∀ p ∈ ps₀, ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R) →
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps₀ ++ ps₁) =
        absPendingProjShrOutputs γt M ctx ps₁ := by
  intro ps₀
  induction ps₀ with
  | nil => intro _ _; rfl
  | cons p ps₀ ih =>
    intro ps₁ hp
    obtain ⟨ℓ, τ, R, rfl⟩ := hp p List.mem_cons_self
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputs_map_loans {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun a b => L a.1 = b.1 ∧ a.2 = b.2) slots₀ slots₁ →
      absMutLoanInputs (GF := GF) γt L slots₀ hvs = absMutLoanInputs γt id slots₁ hvs := by
  intro slots₀
  induction slots₀ with
  | nil => intro slots₁ hvs hfa; cases hfa; cases hvs <;> rfl
  | cons a₀ as₀ ih =>
    intro slots₁ hvs hfa
    cases hfa with
    | cons h0 htl =>
      rcases a₀ with ⟨ℓ₀, τ₀⟩
      rename_i a₁ as₁; rcases a₁ with ⟨ℓ₁, τ₁⟩
      obtain ⟨hL, rfl⟩ := h0
      cases hvs with
      | nil => rfl
      | cons hv hvs =>
        dsimp only [absMutLoanInputs]
        rw [hL, ih htl]; rfl

theorem pendingProjLoansData_append_right_borrows (ps₀ ps₁ : List AbsProj)
    (hp : ∀ p ∈ ps₁, ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R) :
    (ps₀ ++ ps₁).filterMap AbsProj.pendingProjLoansSlotData? =
      ps₀.filterMap AbsProj.pendingProjLoansSlotData? := by
  rw [List.filterMap_append]
  have h1 : ps₁.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
    induction ps₁ with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, R, rfl⟩ := hp p List.mem_cons_self
      simpa [AbsProj.pendingProjLoansSlotData?] using ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  rw [h1, List.append_nil]

theorem pendingProjBorrowsData_append_left_loans (ps₀ ps₁ : List AbsProj)
    (hp : ∀ p ∈ ps₀, ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R) :
    (ps₀ ++ ps₁).filterMap AbsProj.pendingProjBorrowsSlotData? =
      ps₁.filterMap AbsProj.pendingProjBorrowsSlotData? := by
  rw [List.filterMap_append]
  have h0 : ps₀.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
    induction ps₀ with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, R, rfl⟩ := hp p List.mem_cons_self
      simpa [AbsProj.pendingProjBorrowsSlotData?] using ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  rw [h0, List.nil_append]

theorem concreteAbsInterpPipeG_to_ownAbsEntry
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_post : SemEnv Eff}
    {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {outerParents : List RegionVar} {id_main : RegionVar → AbsId}
    {A : RegionAbs} {pipe_in pipe_out : List AbsProj}
    {pendingLoansIn pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {b_pipe : BackClosure Eff} {pureShr : Bool}
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hvals_nil : A.vals = [])
    (hprojs_eq : A.projs = pipe_in ++ pipe_out)
    (hwaits_eq : A.waitsOn = outerParents.map id_main)
    (hwaits_nd : A.waitsOn.Nodup)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hback : ρ_post.getBack A.absId = some b_pipe)
    (hcons_pipe : ctx'.consumers A.absId = [id_main r])
    (hrem_eq : ∀ v, ctx'.remAbs A.absId (id_main r) v = remAbs r v)
    (hremShr_eq : ctx'.remAbsShr A.absId (id_main r) = remAbsShr r)
    (hremShr_in_eq : ∀ ρ' ∈ outerParents, ctx'.remAbsShr (id_main ρ') A.absId = outerChildEdgeShr ρ' r)
    (hpipe_in_wf : ∀ p ∈ pipe_in, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ ctx'.resBor ℓ = resBor (L ℓ))
    (hpipe_in_slots : pendingLoansIn = pipe_in.filterMap
      (fun p => match p with | .pendingProjLoans ℓ τ _ => some (L ℓ, τ) | _ => none))
    (hpipe_out_wf : ∀ p ∈ pipe_out, ∃ m_ℓ m_ℓ_pl m_τ, p = .pendingProjBorrows m_ℓ m_τ [r] ∧
      ctx'.resLoan m_ℓ = resLoan m_ℓ_pl)
    (hpipe_out_len : pendingBorrowsOut.length = pipe_out.length)
    (hpipe_out_match : ∀ i (hi : i < pipe_out.length),
      match pipe_out[i], pendingBorrowsOut[i]'(by omega) with
      | .pendingProjBorrows m_ℓ m_τ _, (ℓ_pl, τ') =>
          m_τ = τ' ∧ ctx'.resLoan m_ℓ = resLoan ℓ_pl ∧
          ∃ dty, giveBackDataTy? [r] m_τ = some dty
      | _, _ => False)
    (hchild_eq : ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum =
      pipe_out.length)
    (hpend_lk : ∀ (appliedTable : List ((SlotKey × DataTy) × DataVal)) (pipeIns : List DataVal),
      (∀ e ∈ appliedTable, ∀ aid ∈ A.waitsOn, ∀ i, e.1.1 ≠ SlotKey.childOut aid A.absId i) →
      (hlen_p : pipeIns.length = (A.allInSlotData ctx'.edgeChildTys).length) →
      ∀ i (hi : i < pipe_out.length),
        match pipe_out[i], pendingBorrowsOut[i]'(by omega) with
        | .pendingProjBorrows m_ℓ m_τ _, _ =>
            lookupPendingLoanInVal ctx' (appliedTable ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns) m_ℓ m_τ =
              (pipeIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length)[i]'(by
                have hall_len : (A.allInSlotData ctx'.edgeChildTys).length =
                    A.inSlotData.length + A.pendingProjLoansData.length +
                      (A.childOutSlotData ctx'.edgeChildTys).length := by
                  simp only [RegionAbs.allInSlotData, List.length_append]
                have hpl := pendingProjLoansData_append_right_borrows pipe_in pipe_out
                  (fun p hp => by obtain ⟨m_ℓ', _, m_τ', hpe, _⟩ := hpipe_out_wf p hp; exact ⟨m_ℓ', m_τ', [r], hpe⟩)
                have hpend_len : A.pendingProjLoansData.length =
                    (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
                  dsimp only [RegionAbs.pendingProjLoansData]
                  rw [hprojs_eq, hpl, hpipe_in_slots]
                  suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r]) →
                      (ps.filterMap AbsProj.pendingProjLoansSlotData?).length =
                        ((ps.filterMap (fun p => match p with | .pendingProjLoans ℓ τ _ => some (L ℓ, τ) | _ => none)).filterMap
                          fun q => giveBackDataTy? [r] q.2).length from
                    hgen pipe_in (fun p hp => by obtain ⟨ℓ, τ, hpe, _⟩ := hpipe_in_wf p hp; exact ⟨ℓ, τ, hpe⟩)
                  intro ps hp
                  induction ps with
                  | nil => rfl
                  | cons p ps ih =>
                    obtain ⟨ℓ, τ, rfl⟩ := hp p List.mem_cons_self
                    simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
                    cases giveBackDataTy? [r] τ with
                    | none => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
                    | some _ =>
                      simp only [Option.map_some, List.length_cons]
                      exact congrArg Nat.succ (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
                have hch_len : (A.childOutSlotData ctx'.edgeChildTys).length =
                    ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum := by
                  dsimp only [RegionAbs.childOutSlotData]; rw [hwaits_eq]
                  suffices hgen : ∀ (ps : List RegionVar),
                      ((ps.map id_main).flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
                        (SlotKey.childOut pid A.absId i, t)).length =
                        ((ps.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum from
                    hgen outerParents
                  intro ps
                  induction ps with
                  | nil => rfl
                  | cons ρ' rest ih =>
                    simp only [List.map_cons, List.flatMap_cons, List.length_append,
                      List.length_mapIdx, List.sum_cons, ih]
                rw [List.length_drop]; omega)
        | _, _ => False)
    (hexIn_perm : extraIn.Perm (outerParents.map fun ρ' => (id_main ρ', outerChildEdge ρ' r))) :
    ConcreteAbsInterpPipeG (GF := GF) γt M resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r
        pendingLoansIn (outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length))
        pendingBorrowsOut (ctx'.childTys A.absId).length b_pipe pureShr ⊢
      OwnAbsEntryNested γt M L S S_sym ρ_post ctx' FracMap.empty FracMap.empty A [] extraIn := by
  have hpipe_in_wf' : ∀ p ∈ pipe_in, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] := fun p hp =>
    by obtain ⟨ℓ, τ, hpe, _⟩ := hpipe_in_wf p hp; exact ⟨ℓ, τ, hpe⟩
  have hpipe_in_wf'' : ∀ p ∈ pipe_in, ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R := fun p hp =>
    by obtain ⟨ℓ, τ, hpe⟩ := hpipe_in_wf' p hp; exact ⟨ℓ, τ, [r], hpe⟩
  have hpipe_out_wf' : ∀ p ∈ pipe_out, ∃ ℓ τ, p = .pendingProjBorrows ℓ τ [r] := fun p hp =>
    by obtain ⟨m_ℓ, _, m_τ, hpe, _⟩ := hpipe_out_wf p hp; exact ⟨m_ℓ, m_τ, hpe⟩
  have hpipe_out_wf'' : ∀ p ∈ pipe_out, ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R := fun p hp =>
    by obtain ⟨ℓ, τ, hpe⟩ := hpipe_out_wf' p hp; exact ⟨ℓ, τ, [r], hpe⟩
  have hno_projs : ∀ p ∈ A.projs, p.isProjLoans = Bool.false ∧ p.isProjBorrows = Bool.false := by
    intro p hp
    rw [hprojs_eq] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨ℓ, τ, rfl⟩ := hpipe_in_wf' p hp; exact ⟨rfl, rfl⟩
    · obtain ⟨ℓ, τ, rfl⟩ := hpipe_out_wf' p hp; exact ⟨rfl, rfl⟩
  have hloans_nil : regionAbsLoanMutTys A = [] := by
    dsimp only [regionAbsLoanMutTys]; rw [hvals_nil]; rfl
  have hbms_nil : regionAbsBorrowMutTys A = [] := by
    dsimp only [regionAbsBorrowMutTys]; rw [hvals_nil]; rfl
  have hnum_loans : A.numLoansMut = 0 := by rw [regionAbs_numLoansMut_eq, hloans_nil]; rfl
  have hnum_bms : A.numBorrowsMut = 0 := by rw [regionAbs_numBorrowsMut_eq, hbms_nil]; rfl
  have hpl_nil : A.projLoansData = [] := by
    dsimp only [RegionAbs.projLoansData]
    suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
        ps.filterMap AbsProj.projLoansSlotData? = [] from
      hgen A.projs (fun p hp => (hno_projs p hp).1)
    intro ps hnp
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp0 := hnp p List.mem_cons_self
      cases p with
      | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
  have hpb_nil : A.projBorrowsData = [] := by
    dsimp only [RegionAbs.projBorrowsData]
    suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
        ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] → True from
      by
        suffices hgen2 : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
            ps.filterMap AbsProj.projBorrowsSlotData? = [] from
          hgen2 A.projs (fun p hp => (hno_projs p hp).2)
        intro ps hnp
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          have hp0 := hnp p List.mem_cons_self
          cases p with
          | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp0
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            simpa [AbsProj.projBorrowsSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    intro _ _ _; trivial
  have hnum_in : A.numInSlots = 0 := by
    dsimp only [RegionAbs.numInSlots, RegionAbs.inSlotData]
    rw [List.length_append, List.length_map, regionAbs_loansMutData_length, hnum_loans, hpl_nil]; rfl
  have hnum_out : A.numOutSlots = 0 := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.outSlotData]
    rw [List.length_append, List.length_map, regionAbs_borrowsMutData_length, hnum_bms, hpb_nil]; rfl
  have hpendIn_len : A.pendingProjLoansData.length =
      (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    dsimp only [RegionAbs.pendingProjLoansData]
    rw [hprojs_eq, pendingProjLoansData_append_right_borrows pipe_in pipe_out hpipe_out_wf'', hpipe_in_slots]
    suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r]) →
        (ps.filterMap AbsProj.pendingProjLoansSlotData?).length =
          ((ps.filterMap (fun p => match p with | .pendingProjLoans ℓ τ _ => some (L ℓ, τ) | _ => none)).filterMap
            fun q => giveBackDataTy? [r] q.2).length from
      hgen pipe_in hpipe_in_wf'
    intro ps hp
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, rfl⟩ := hp p List.mem_cons_self
      simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
      cases giveBackDataTy? [r] τ with
      | none => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      | some _ =>
        simp only [Option.map_some, List.length_cons]
        exact congrArg Nat.succ (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  have hpendOut_len : A.pendingProjBorrowsData.length =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    dsimp only [RegionAbs.pendingProjBorrowsData]
    rw [hprojs_eq, pendingProjBorrowsData_append_left_loans pipe_in pipe_out hpipe_in_wf'']
    suffices hgen : ∀ (ps : List AbsProj) (slots : List (LLBC.Loan × Ty))
        (hlen : slots.length = ps.length),
        (∀ i (hi : i < ps.length), match ps[i], slots[i]'(by omega) with
          | .pendingProjBorrows _ m_τ [r'], (_, τ') => r' = r ∧ m_τ = τ' | _, _ => False) →
        (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).length =
          (slots.filterMap fun q => giveBackDataTy? [r] q.2).length from
      hgen pipe_out pendingBorrowsOut hpipe_out_len (fun i hi => by
        have hm := hpipe_out_match i hi
        cases hp : pipe_out[i] with
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
          rw [hp] at hm; exact False.elim hm
        | pendingProjBorrows m_ℓ m_τ rs =>
          obtain ⟨m_ℓ', _, m_τ', hpe⟩ := hpipe_out_wf _ (hp ▸ List.getElem_mem hi)
          injection hpe.1 with _ _ hrs
          subst hrs
          rw [hp] at hm
          rcases hsn : pendingBorrowsOut[i]'(by omega) with ⟨ℓ_pl, τ'⟩
          rw [hsn] at hm
          exact ⟨rfl, hm.1⟩)
    intro ps
    induction ps with
    | nil => intro slots hlen _; cases slots; rfl; simp at hlen
    | cons p ps ih =>
      intro slots hlen hi
      cases slots with
      | nil => simp at hlen
      | cons sl slots =>
        rcases sl with ⟨ℓ_pl, τ'⟩
        have h0 := hi 0 (by simp)
        cases p with
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => cases h0
        | pendingProjBorrows m_ℓ m_τ rs =>
          cases rs with
          | nil => cases h0
          | cons r' rs' =>
            cases rs' with
            | cons _ _ => cases h0
            | nil =>
              obtain ⟨hr_eq, rfl⟩ := h0
              subst hr_eq
              simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
              have htl := ih slots (Nat.succ.inj hlen) (fun i hi' => hi (i + 1) (Nat.succ_lt_succ hi'))
              cases giveBackDataTy? [r'] m_τ with
              | none => exact htl
              | some _ => simp only [Option.map_some, List.length_cons]; exact congrArg Nat.succ htl
  have hchildOut_len : (A.childOutSlotData ctx'.edgeChildTys).length =
      ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum := by
    dsimp only [RegionAbs.childOutSlotData]; rw [hwaits_eq]
    suffices hgen : ∀ (ps : List RegionVar),
        ((ps.map id_main).flatMap fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t =>
          (SlotKey.childOut pid A.absId i, t)).length =
          ((ps.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum from
      hgen outerParents
    intro ps
    induction ps with
    | nil => rfl
    | cons ρ' rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.length_append, List.length_mapIdx, List.sum_cons, ih]
  have hallIn_len : (A.allInSlotData ctx'.edgeChildTys).length =
      (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length +
        ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum := by
    dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
    change A.numInSlots + A.pendingProjLoansData.length + (A.childOutSlotData ctx'.edgeChildTys).length = _
    rw [hnum_in, hpendIn_len, hchildOut_len, Nat.zero_add]
  have hallOut_len : A.allOutSlotData.length =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    dsimp only [RegionAbs.allOutSlotData]; rw [List.length_append]
    change A.numOutSlots + A.pendingProjBorrowsData.length = _
    rw [hnum_out, hpendOut_len, Nat.zero_add]
  have hexIn_dom : ∀ p ∈ extraIn, p.1 ∈ A.waitsOn := by
    intro p hp
    have hm := hexIn_perm.mem_iff.mp hp
    obtain ⟨ρ', _, rfl⟩ := List.mem_map.mp hm
    rw [hwaits_eq]
    exact List.mem_map_of_mem ‹_›
  have htriples_nil : (⊢ TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals)) := by
    rw [hvals_nil]
    dsimp only [NestedShrTriple, TriplesAddrAgree]
    iintro !> %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s ⟨⟨%z, %hz, _⟩, _⟩ _ _
    cases hz
  have hpend_in_eq : ∀ hvs,
      absPendingProjInputs (GF := GF) γt ctx' A.projs hvs =
        concretePendingProjInputs γt resBor r pendingLoansIn hvs := by
    intro hvs
    rw [hprojs_eq, absPendingProjInputs_append_right_borrows hpipe_out_wf'']
    exact absPendingProjInputs_eq_concrete hpipe_in_wf hpipe_in_slots
  have hpend_sin_eq :
      absPendingProjShrInputs (GF := GF) γt ctx' A.projs =
        concretePendingProjShrInputs γt resBor r pendingLoansIn := by
    rw [hprojs_eq, absPendingProjShrInputs_append_right_borrows hpipe_out_wf'']
    exact absPendingProjShrInputs_eq_concrete hpipe_in_wf hpipe_in_slots
  have hpend_sout_eq :
      absPendingProjShrOutputs (GF := GF) γt M ctx' A.projs =
        concretePendingProjShrOutputs γt M resLoan r pendingBorrowsOut := by
    rw [hprojs_eq, absPendingProjShrOutputs_append_left_loans hpipe_in_wf'']
    exact absPendingProjShrOutputs_eq_concrete hpipe_out_wf hpipe_out_len (fun i hi => by
      have hm := hpipe_out_match i hi
      cases hp : pipe_out[i] with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
        rw [hp] at hm; exact False.elim hm
      | pendingProjBorrows m_ℓ m_τ rs =>
        rcases hsn : pendingBorrowsOut[i]'(by omega) with ⟨ℓ_pl, τ'⟩
        rw [hp, hsn] at hm
        exact ⟨hm.1, hm.2.1⟩)
  have hch_shr_ent : ∀ (ps : List RegionVar), (∀ ρ' ∈ ps, ρ' ∈ outerParents) →
      absChildOutShrInputs ctx' A.absId (ps.map id_main) ⊢
        ([∗list] p ∈ ps.map (fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)),
          outerChildEdgeShr p.1 r) := by
    intro ps hsub
    induction ps with
    | nil => exact .rfl
    | cons ρ' rest ih =>
      simp only [List.map_cons, absChildOutShrInputs]
      rw [hremShr_in_eq ρ' (hsub ρ' List.mem_cons_self)]
      exact BI.sep_mono .rfl (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
  dsimp only [ConcreteAbsInterpPipeG, OwnAbsEntryNested, InterpAbsNested]
  iintro Hconc
  isplitl []
  · exact htriples_nil
  iexists b_pipe, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro
    exact ⟨hback, (fun ℓ h => by simp [FracMap.empty] at h), (fun _ h => by cases h), hexIn_dom⟩
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []
  · ipureintro; intro ℓ; simp only [FracMap.empty, RegionAbs.containsTopBorrowShrRes, hvals_nil]; rfl
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure_conc
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr Hraw _ Hpsi Hpend_si Hch_shr _
    irevert Hpend_si; rw [hpend_sin_eq]; iintro Hpend_si
    irevert Hch_shr; rw [hwaits_eq]; iintro Hch_shr
    ihave Hch_shr_c := (hch_shr_ent outerParents fun _ h => h) $$ Hch_shr
    imod Hpure_conc $$ %(hpure hp.1 hp.2) Hpend_si Hch_shr_c with ⟨Hpend_so, Hrem_shr⟩
    imodintro
    iexists ls_in
    isplitl []; · ipureintro; exact ⟨hnd_in, fun ℓ h => by simp [FracMap.empty] at h⟩
    iframe Hshr
    isplitl [Hpsi]
    · have hno_pb_pipe : ∀ p ∈ A.projs, p.isProjBorrows = Bool.false := fun p hp => (hno_projs p hp).2
      rw [absProjShrOutputs_of_noProjBorrows hno_pb_pipe]; exact BI.Affine.affine
    isplitl [Hpend_so]
    · rw [hpend_sout_eq]; iexact Hpend_so
    isplitl [Hrem_shr]
    · rw [hcons_pipe]; dsimp only [absChildOutShrOutputs]; rw [hremShr_eq]
      iapply BI.sep_emp.mpr; iexact Hrem_shr
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun_conc
    iintro %pipeIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_ins, %hnd_in, %hcov_in⟩
      Hwp Hmut Hpmut Hpend Hch Hch_shr _ _ HexIn _ Hshr Hraw _ Hpsi
    have hlen_ins' : pipeIns.length =
        (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length +
          ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') A.absId).length)).map Prod.snd).sum := by
      rwa [hallIn_len] at hlen_ins
    have htake0 : pipeIns.take A.numLoansMut = [] := by rw [hnum_loans]; rfl
    irevert Hmut; rw [htake0, hloans_nil]
    cases nestedIns with
    | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro Hfalse; iexfalso; iexact Hfalse
    | nil =>
      dsimp only [absMutLoanInputsNested]
      iintro _
      have hpend_take : (pipeIns.drop A.numInSlots).take A.pendingProjLoansData.length =
          pipeIns.take (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
        rw [hnum_in, List.drop_zero, hpendIn_len]
      let nPendIn := (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length
      have hnPend_le : nPendIn ≤ pipeIns.length := by omega
      have hpend_not_ch : ∀ p ∈ A.pendingProjLoansData, ∀ ρ' ∈ outerParents, ∀ i,
          p.1 ≠ SlotKey.childOut (id_main ρ') A.absId i := by
        intro p hp ρ' _ i
        dsimp only [RegionAbs.pendingProjLoansData] at hp
        obtain ⟨q, hq, hqm⟩ := List.mem_filterMap.mp hp
        rw [hprojs_eq] at hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨ℓ, τ, rfl, _⟩ := hpipe_in_wf q hq
          dsimp only [AbsProj.pendingProjLoansSlotData?] at hqm
          cases hgb : giveBackDataTy? [r] τ with
          | none => simp [hgb] at hqm
          | some dty => simp [hgb] at hqm; rw [← hqm]; nofun
        · obtain ⟨m_ℓ, m_τ, rfl⟩ := hpipe_out_wf' q hq
          simp [AbsProj.pendingProjLoansSlotData?] at hqm
      have hce_eq := concreteChildEdgesIn_eq_extraInsEval (GF := GF) (outerChildEdge := outerChildEdge)
        ctx' id_main A.absId r (parents := outerParents) (appliedTable := [])
        (pendSlots := A.pendingProjLoansData) (pendIns := pipeIns.take nPendIn)
        (childIns := pipeIns.drop nPendIn)
        (by rw [List.length_take]; omega)
        (by rw [← hwaits_eq]; exact hwaits_nd) (fun _ h => by cases h) hpend_not_ch
        (by rw [List.length_drop]; omega)
      have htbl_eq :
          ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns) =
            [] ++ (A.pendingProjLoansData ++ (outerParents.map id_main).flatMap
              (fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t => (SlotKey.childOut pid A.absId i, t))).zip
              (pipeIns.take nPendIn ++ pipeIns.drop nPendIn) := by
        have hch_eq : A.childOutSlotData ctx'.edgeChildTys =
            (outerParents.map id_main).flatMap
              (fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t => (SlotKey.childOut pid A.absId i, t)) := by
          dsimp only [RegionAbs.childOutSlotData]; rw [hwaits_eq]
        have hin_nil : A.inSlotData = [] := by
          dsimp only [RegionAbs.inSlotData]
          have hlm : A.loansMutData = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [regionAbs_loansMutData_length, hnum_loans]
          rw [hlm, hpl_nil]; rfl
        have hall_eq : A.allInSlotData ctx'.edgeChildTys =
            A.pendingProjLoansData ++ A.childOutSlotData ctx'.edgeChildTys := by
          dsimp only [RegionAbs.allInSlotData]; rw [hin_nil, List.nil_append]
        rw [hall_eq, hch_eq, List.take_append_drop]
      irevert Hpend HexIn
      rw [hpend_take, hpend_in_eq]
      iintro Hpend HexIn
      ihave HexIn_c := (extraInsEval_perm ctx' A.absId hexIn_perm).mp $$ HexIn
      irevert HexIn_c; rw [htbl_eq, ← hce_eq]; iintro HexIn_c
      irevert Hch_shr; rw [hwaits_eq]; iintro Hch_shr
      ihave Hch_shr_c := (hch_shr_ent outerParents fun _ h => h) $$ Hch_shr
      imod Hfun_conc $$ %pipeIns %Φ_panic %Ψ %hlen_ins' Hwp Hpend HexIn_c Hch_shr_c with
        ⟨%pipeOuts, %hlen_out, HΨ, Hpend_o, Hrem, Hrem_shr⟩
      imodintro
      iexists pipeOuts, ls_in
      isplitl []
      · ipureintro; exact ⟨by rw [hallOut_len]; exact hlen_out, hnd_in, fun ℓ h => by simp [FracMap.empty] at h⟩
      iframe HΨ
      isplitl []
      · rw [hnum_bms, List.take_zero, hbms_nil]
        dsimp only [absMutBorrowOutputsNested]; exact BI.Affine.affine
      isplitl []
      · have hno_pb_pipe : ∀ p ∈ A.projs, p.isProjBorrows = Bool.false := fun p hp => (hno_projs p hp).2
        rw [hnum_out, hnum_bms, List.take_zero, List.drop_zero]
        have hcr : (emp : IProp GF) ⊢ concreteProjMut γt r [] [] := by
          dsimp only [concreteProjMut]; exact BI.true_intro
        exact hcr.trans (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows (r := r) hno_pb_pipe).2
      isplitl [Hpend_o]
      · rw [hallOut_len, hnum_out, List.drop_zero]
        have hpo_eq : absPendingProjOutputs (GF := GF) γt M ctx'
              ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns) A.projs
              (pipeOuts.take (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length) =
            concretePendingProjOutputs γt M resLoan r (pipeIns.drop nPendIn) pendingBorrowsOut
              (pipeOuts.take (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length) := by
          rw [hprojs_eq, absPendingProjOutputs_append_left_loans hpipe_in_wf'']
          refine absPendingProjOutputs_eq_concrete_aux ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns)
            (pipeIns.drop nPendIn) (off := 0) hpipe_out_len.symm
            (by rw [Nat.zero_add, List.length_drop]; omega) (fun i hi => ?_)
          have hm := hpipe_out_match i hi
          have hlk := hpend_lk [] pipeIns (fun _ h => by cases h) hlen_ins i hi
          cases hp : pipe_out[i] with
          | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
            rw [hp] at hm; exact False.elim hm
          | pendingProjBorrows m_ℓ m_τ rs =>
            obtain ⟨m_ℓ', _, m_τ', hpe⟩ := hpipe_out_wf _ (hp ▸ List.getElem_mem hi)
            injection hpe.1 with _ _ hrs
            subst hrs
            rw [hp] at hm hlk
            rcases hsn : pendingBorrowsOut[i]'(by omega) with ⟨ℓ_pl, τ'⟩
            rw [hsn] at hm
            exact ⟨rfl, hm.1, hm.2.1, hm.2.2, by simpa [nPendIn, Nat.zero_add] using hlk⟩
        rw [← htbl_eq, hpo_eq]; iexact Hpend_o
      isplitl []
      · dsimp only [absNestedLoanResiduals]; exact BI.Affine.affine
      isplitl [Hrem]
      · have hchild_len_pipe : (ctx'.edgeChildTys A.absId (id_main r)).length = (ctx'.childTys A.absId).length := by
          dsimp only [NestedResCtx.childTys]; rw [hcons_pipe]; simp
        have hdrop_len : (pipeOuts.drop A.allOutSlotData.length).length =
            (ctx'.edgeChildTys A.absId (id_main r)).length := by
          rw [List.length_drop, hlen_out, hallOut_len, hchild_len_pipe]; omega
        rw [hcons_pipe]
        dsimp only [absChildOutOutputs]
        rw [ite_eq_left (Nat.le_of_eq hdrop_len.symm), List.take_of_length_le (Nat.le_of_eq hdrop_len),
          List.drop_eq_nil_of_le (Nat.le_of_eq hdrop_len), hrem_eq, hallOut_len]
        dsimp only [absChildOutOutputs]
        iapply BI.sep_emp.mpr; iexact Hrem
      isplitl [Hrem_shr]
      · rw [hcons_pipe]; dsimp only [absChildOutShrOutputs]; rw [hremShr_eq]
        iapply BI.sep_emp.mpr; iexact Hrem_shr
      iframe Hshr
      isplitl [Hpsi]
      · have hno_pb_pipe : ∀ p ∈ A.projs, p.isProjBorrows = Bool.false := fun p hp => (hno_projs p hp).2
        rw [absProjShrOutputs_of_noProjBorrows hno_pb_pipe]; exact BI.Affine.affine
      isplitl []
      · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
      · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_append {γt : LLBC.ThreadId} {L' : Loan → LLBC.Loan}
    {ctx' : NestedResCtx GF} :
    ∀ {bms₀ bms₁ : List (Loan × Ty)} {hvs : List DataVal},
      bms₀.length ≤ hvs.length →
      absMutBorrowOutputsNested (GF := GF) γt L' ctx' bms₀ (hvs.take bms₀.length) ∗
        absMutBorrowOutputsNested γt L' ctx' bms₁ (hvs.drop bms₀.length) ⊢
          absMutBorrowOutputsNested γt L' ctx' (bms₀ ++ bms₁) hvs := by
  intro bms₀
  induction bms₀ with
  | nil =>
    intro bms₁ hvs _
    simp only [List.length_nil, List.take_zero, List.drop_zero, List.nil_append,
      absMutBorrowOutputsNested]
    exact BI.emp_sep.mp
  | cons bm bms₀ ih =>
    intro bms₁ hvs hle
    cases hvs with
    | nil => simp at hle
    | cons hv hvs =>
      rcases bm with ⟨ℓ, τ⟩
      simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      dsimp only [absMutBorrowOutputsNested]
      have hih := ih (bms₁ := bms₁) (hvs := hvs) (Nat.le_of_succ_le_succ hle)
      cases isNestedMutSlot τ <;> exact BI.sep_assoc.mp.trans (BI.sep_mono .rfl hih)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem concreteAbsMutOutputs_eq_nested {γt : LLBC.ThreadId}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} :
    ∀ {kps : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      (∀ kp ∈ kps, isNestedMutSlot kp.2 = Bool.false) →
      concreteAbsMutOutputs (GF := GF) γt kps hvs =
        concreteAbsMutOutputsNested γt resBor kps hvs := by
  intro kps
  induction kps with
  | nil => intro hvs _; cases hvs <;> rfl
  | cons kp kps ih =>
    intro hvs hno
    cases hvs with
    | nil => rfl
    | cons hv hvs =>
      rcases kp with ⟨ℓ, τ⟩
      have hf := hno (ℓ, τ) List.mem_cons_self
      dsimp only [concreteAbsMutOutputs, concreteAbsMutOutputsNested]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))]

theorem noNestedMutUnderRegion_llbcBorrowsOutListAtNested {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {llbcs : List LLBC.Val},
      (∀ p ∈ ps, p.2.noNestedMutUnderRegion r = Bool.true) →
      ∀ kp ∈ llbcBorrowsOutListAtNested r ps llbcs,
        isNestedMutSlot kp.2 = Bool.false := by
  intro ps
  induction ps with
  | nil => intro llbcs _ kp hk; simp [llbcBorrowsOutListAtNested] at hk
  | cons p rest ih =>
    intro llbcs hno kp hk
    cases llbcs with
    | nil => simp [llbcBorrowsOutListAtNested] at hk
    | cons v vs =>
      dsimp only [llbcBorrowsOutListAtNested] at hk
      rcases List.mem_append.mp hk with h0 | h1
      · suffices hgen : ∀ (τ : Ty) (v' : LLBC.Val), τ.noNestedMutUnderRegion r = Bool.true →
            ∀ x ∈ llbcBorrowsOutAtNested r τ v', isNestedMutSlot x.2 = Bool.false from
          hgen p.2 v (hno p List.mem_cons_self) kp h0
        intro τ
        induction τ with
        | bool | int | unit | rawPtr _ | ref _ _ | unsafeCell _ | adt _ | sum _ _ =>
          intro v' _ x hx; cases v' <;> simp [llbcBorrowsOutAtNested] at hx
        | pair τ₀ τ₁ ih₀ ih₁ =>
          intro v' ht x hx
          simp only [Ty.noNestedMutUnderRegion, Bool.and_eq_true] at ht
          cases v' with
          | pair v₀ v₁ =>
            dsimp only [llbcBorrowsOutAtNested] at hx
            rcases List.mem_append.mp hx with hx0 | hx1
            · exact ih₀ v₀ ht.1 x hx0
            · exact ih₁ v₁ ht.2 x hx1
          | _ => simp [llbcBorrowsOutAtNested] at hx
        | refMut ρ' τ_in _ =>
          intro v' ht x hx
          cases v' with
          | borrowMut ℓ_pl v_in =>
            dsimp only [llbcBorrowsOutAtNested] at hx
            by_cases hρ : (ρ' == r) = Bool.true
            · simp only [hρ, ↓reduceIte, List.mem_singleton] at hx
              subst hx
              simp only [Ty.noNestedMutUnderRegion, hρ, ↓reduceIte, Bool.not_eq_true'] at ht
              exact ht
            · simp [hρ] at hx
          | _ => simp [llbcBorrowsOutAtNested] at hx
      · exact ih (llbcs := vs) (fun q hq => hno q (List.mem_cons_of_mem _ hq)) kp h1

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem activeBorrowsMutData_eq_map :
    ∀ (v : Val),
      v.activeBorrowsMutData = (activeBorrowMutTys v).map (fun p => (p.1, eraseTyData p.2))
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ => rfl
  | .left v _ | .right v _ | .loanShr _ v => activeBorrowsMutData_eq_map v
  | .pair v₀ v₁ => by
    simp [Val.activeBorrowsMutData, activeBorrowMutTys,
      activeBorrowsMutData_eq_map v₀, activeBorrowsMutData_eq_map v₁]
  | .borrowMut _ _ => rfl

theorem concreteAbsInterpMainNestedG_to_ownAbsEntry
    {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_post : SemEnv Eff}
    {ctx' : NestedResCtx GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {id_pipe : AbsId}
    {A : RegionAbs} {a_out_vals ps_dir ps_nest : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val)}
    {shrRets_l shrArgs_l : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {b_main : BackClosure Eff} {pureShr : Bool}
    (habs_eq : A.vals = (ps_dir ++ ps_nest) ++ a_out_vals)
    (hprojs_eq : A.projs = projs_in ++ projs_out)
    (hwaits : A.waitsOn = [id_pipe])
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hback : ρ_post.getBack A.absId = some b_main)
    (hrem_pipe : ∀ v, ctx'.remAbs id_pipe A.absId v = remAbs r v)
    (hremShr_pipe : ctx'.remAbsShr id_pipe A.absId = remAbsShr r)
    (hcons_main_nil : ctx'.consumers A.absId = [])
    (hchild_main_nil : ctx'.childTys A.absId = [])
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ ps_dir ++ ps_nest, activeLoanMutTys v = [])
    (hout_bms_nil : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false)
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hpm_nest_len : (ps_nest.flatMap activeBorrowMutTys).length = projMutOut_nestConc.length)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        (projMutOut_dir ++ projMutOut_nestSym).length)
    (hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
        concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L' ctx'
            (ps_nest.flatMap activeBorrowMutTys) hvs)
    (hpm_in : ∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hpm_out : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' projs_in hvs)
    (hps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn)
    (hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' projs_in)
    (hshrs_perm : (shrTokAt r shrRets_l).Perm
        (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
          shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r shrArgs_l).Perm
        (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, e.ρ = r → ∃ hv, S' e.ℓ_out = some (e.u_pl, hv))
    (hS_in : ∀ x ∈ inShrs, x.1 = r → ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r → A.containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsTopBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) :
    TriplesAddrAgree L' S' (NestedShrTriple A.vals) ∗
      ConcreteAbsInterpMainNestedG (GF := GF) γt M remAbs remAbsShr r
        loansIn projMutIn projShrIn (ctx'.edgeChildTys id_pipe A.absId).length
        borrowsOut projMutOut projShrOut
        (shrTokAt r shrRets_l) (shrTokAt r shrArgs_l) b_main pureShr ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ_post ctx'
        (shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
        (shrFoldNested (inShrs.filter (fun x => x.1 == r)))
        A [] [] := by
  let q_req := shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
  let f_out := shrFoldNested (inShrs.filter (fun x => x.1 == r))
  have hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false := by
    intro p hp; rw [hprojs_eq] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (hno_pl_in p hp).2
    · exact (hno_pb_out p hp).2
  obtain ⟨hp_l_nil, hp_b_nil, hp_in_emp, hp_sin_emp, hp_out_emp, hp_sout_emp⟩ :=
    absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx') (inTable := []) hno_pend_all
  have hloans_eq : regionAbsLoanMutTys A = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys]; rw [habs_eq, List.flatMap_append]
    have hnil : (ps_dir ++ ps_nest).flatMap activeLoanMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; exact hin_loans_nil
    rw [hnil, List.nil_append, hmut_out]
  have hloans_nn' : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false := by
    intro p hp
    rw [hloans_eq] at hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    exact hloans_nn (m.ℓ_pl, m.τ) (hloans_in ▸ List.mem_map.mpr ⟨m, hm, rfl⟩)
  have hbms_eq : regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys := by
    dsimp only [regionAbsBorrowMutTys]; rw [habs_eq, List.flatMap_append, List.flatMap_append]
    have hnil : a_out_vals.flatMap activeBorrowMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; exact hout_bms_nil
    rw [hnil, List.append_nil]
  have hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn := by
    rw [hloans_eq, hloans_in]
    suffices hgen : ∀ (ms : List RetMutLeafN), (∀ m ∈ ms, L' m.ℓ_out = m.ℓ_pl) →
        List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)) from hgen muts hmut_L
    intro ms hL
    induction ms with
    | nil => exact .nil
    | cons m ms ih =>
      by_cases hm : (m.ρ == r) = Bool.true
      · simp only [List.filter_cons, hm, ↓reduceIte, List.map_cons]
        exact .cons ⟨hL m List.mem_cons_self, rfl⟩ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hlen_loans : A.numLoansMut = loansIn.length := by
    rw [regionAbs_numLoansMut_eq, hfa_loans.length_eq]
  have hlen_projLoans : A.projLoansData.length = projMutIn.length := by
    have h0 : projs_in.filterMap AbsProj.projLoansSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
          ps.filterMap AbsProj.projLoansSlotData? = [] from
        hgen projs_in (fun p hp => (hno_pl_in p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    dsimp only [RegionAbs.projLoansData]; rw [hprojs_eq, List.filterMap_append, h0, List.nil_append]
    exact hpm_in_len
  have hlen_inSlots : A.numInSlots = loansIn.length + projMutIn.length := by
    dsimp only [RegionAbs.numInSlots, RegionAbs.inSlotData]
    rw [List.length_append, List.length_map, regionAbs_loansMutData_length, hlen_loans, hlen_projLoans]
  have hlen_pendIn : A.pendingProjLoansData.length = 0 := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hp_l_nil]; rfl
  have hlen_childOut : (A.childOutSlotData ctx'.edgeChildTys).length = (ctx'.edgeChildTys id_pipe A.absId).length := by
    dsimp only [RegionAbs.childOutSlotData]; rw [hwaits]; simp [List.flatMap_cons, List.flatMap_nil]
  have hlen_allIn : (A.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length := by
    dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
    change A.numInSlots + A.pendingProjLoansData.length + (A.childOutSlotData ctx'.edgeChildTys).length = _
    rw [hlen_inSlots, hlen_pendIn, hlen_childOut]; omega
  have hlen_bms_dir : borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length :=
    hbor_fa.length_eq
  have hlen_bms : A.numBorrowsMut =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length := by
    rw [regionAbs_numBorrowsMut_eq, hbms_eq, List.length_append, hlen_bms_dir]
  have hlen_projBors : A.projBorrowsData.length = (projMutOut_dir ++ projMutOut_nestSym).length := by
    have h0 : projs_out.filterMap AbsProj.projBorrowsSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
          ps.filterMap AbsProj.projBorrowsSlotData? = [] from
        hgen projs_out (fun p hp => (hno_pb_out p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp0
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projBorrowsSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    dsimp only [RegionAbs.projBorrowsData]; rw [hprojs_eq, List.filterMap_append, h0, List.append_nil]
    exact hpm_out_len
  have hlen_outSlots : A.numOutSlots =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projMutOut_dir ++ projMutOut_nestSym).length := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.outSlotData]
    rw [List.length_append, List.length_map, regionAbs_borrowsMutData_length, hlen_bms, hlen_projBors]
  have hlen_pendOut : A.pendingProjBorrowsData.length = 0 := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hp_b_nil]; rfl
  have hlen_allOut : A.allOutSlotData.length = borrowsOut.length + projMutOut.length := by
    dsimp only [RegionAbs.allOutSlotData]; rw [List.length_append]
    change A.numOutSlots + A.pendingProjBorrowsData.length = _
    rw [hlen_outSlots, hlen_pendOut, hpm_out_eq]
    rcases hno_mix_in with h_dir | h_nest
    · rw [h_dir, List.nil_append, List.nil_append, List.length_append, hpm_nest_len]; omega
    · have hns : projMutOut_nestSym = [] := by
        cases projMutOut_nestConc <;> cases projMutOut_nestSym <;> simp at h_nest ⊢
      have hnc : projMutOut_nestConc = [] := by
        cases projMutOut_nestConc <;> simp at h_nest ⊢
      have hnest0 : (ps_nest.flatMap activeBorrowMutTys).length = 0 := by rw [hpm_nest_len, hnc]; rfl
      rw [h_nest, hns, hnest0, List.append_nil]; omega
  have hqreq_dom : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true := by
    intro ℓ hℓ
    rw [shrFoldNested_isSome_iff] at hℓ
    obtain ⟨x, hx, rfl⟩ := hℓ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    exact hshrs_mem e he_m (beq_iff_eq.mp he_r)
  have hfout_dom : ∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ := by
    intro ℓ
    apply Bool.eq_iff_iff.mpr
    rw [shrFoldNested_isSome_iff]
    dsimp only [RegionAbs.containsTopBorrowShrRes]
    rw [habs_eq, List.any_append]
    have hout_f : (a_out_vals.any (Val.containsTopBorrowShrRes ℓ)) = Bool.false :=
      Bool.eq_false_iff.mpr fun ht => by
        rw [List.any_eq_true] at ht
        obtain ⟨v, hv, hvc⟩ := ht
        rw [hout_no_bsr v hv ℓ] at hvc; cases hvc
    rw [hout_f, Bool.or_false, hin_bsr ℓ]
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
      exact ⟨x, hx_m, beq_iff_eq.mp hx_r, rfl⟩
    · rintro ⟨x, hx, hxr, rfl⟩
      exact ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxr⟩, rfl⟩
  have hmap_shrs :
      ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
          (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) := by
    suffices hgen : ∀ (es : List RetShrLeafN), (∀ e ∈ es, L' e.ℓ_out = e.ℓ_pl) →
        ((es.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
            (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt r (es.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) from hgen shrs hshr_L
    intro es hL
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases he : (e.ρ == r) = Bool.true
      · simp only [List.filter_cons, List.map_cons, he, ↓reduceIte, shrTokAt]
        rw [hL e List.mem_cons_self]
        exact congrArg _ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, List.map_cons, he, Bool.false_eq_true, ↓reduceIte, shrTokAt]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hmap_inShrs :
      (inShrs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) := by
    suffices hgen : ∀ (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
        (xs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt r (xs.map fun x => (x.1, L' x.2.1, x.2.2)) from hgen inShrs
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : (x.1 == r) = Bool.true
      · simp only [List.filter_cons, List.map_cons, hx, ↓reduceIte, shrTokAt]; exact congrArg _ ih
      · simp only [List.filter_cons, List.map_cons, hx, Bool.false_eq_true, ↓reduceIte, shrTokAt]; exact ih
  have hbor_fa' : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (ps_dir.flatMap activeBorrowMutTys) :=
    hbor_fa
  have hS_shrs_f : ∀ x ∈ (shrs.filter (fun e => e.ρ == r)).map (fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)),
      ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    exact hS_shrs e he_m (beq_iff_eq.mp he_r)
  have hS_in_f : ∀ x ∈ inShrs.filter (fun x => x.1 == r), ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx; obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
    exact hS_in x hx_m (beq_iff_eq.mp hx_r)
  have hpm_in' : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs := by
    intro hvs hl
    have h0 : projs_in.filterMap AbsProj.projLoansSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
          ps.filterMap AbsProj.projLoansSlotData? = [] from
        hgen projs_in (fun p hp => (hno_pl_in p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    have hap := (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := projs_in) (ps₁ := projs_out) (hvs₀ := []) (hvs₁ := hvs)
      (congrArg List.length h0).symm).mp
    have hemp_in : (absProjMutInputs (GF := GF) γt S_sym' projs_in []) ⊣⊢ iprop(emp) :=
      (absProjMutInputs_of_noProjLoans (fun p hp => (hno_pl_in p hp).1)).2
    rw [hprojs_eq]
    refine hap.trans ((BI.sep_mono hemp_in.mp (hpm_in hvs hl)).trans BI.emp_sep.mp)
  have hpm_out' : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym' A.projs hvs := by
    intro hvs hl
    have hap := (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := projs_in) (ps₁ := projs_out) (hvs₀ := hvs) (hvs₁ := []) (hl.trans hpm_out_len.symm)).mpr
    rw [List.append_nil] at hap
    have hemp_out : iprop(emp) ⊢ absProjMutOutputs (GF := GF) γt S_sym' projs_out [] := by
      have hcr : (emp : IProp GF) ⊢ concreteProjMut γt r [] [] := by
        dsimp only [concreteProjMut]; exact BI.true_intro
      exact hcr.trans
        (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows (r := r) (fun p hp => (hno_pb_out p hp).1)).2
    rw [hprojs_eq]
    refine BI.sep_emp.mpr.trans ?_
    refine (BI.sep_mono (hpm_out hvs hl) hemp_out).trans hap
  have hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn := by
    rw [hprojs_eq]
    refine (absProjShrInputs_append_ns projs_in projs_out).mp.trans ?_
    rw [absProjShrInputs_of_noProjLoans (fun p hp => (hno_pl_in p hp).1)]
    exact BI.emp_sep.mp.trans hps_in
  have hps_out' : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym' A.projs := by
    rw [hprojs_eq]
    have hap := (absProjShrOutputs_append_here (GF := GF) (γt := γt) (S_sym := S_sym') projs_in projs_out).mpr
    rw [absProjShrOutputs_of_noProjBorrows (fun p hp => (hno_pb_out p hp).1)] at hap
    exact hps_out.trans (BI.sep_emp.mpr.trans hap)
  dsimp only [ConcreteAbsInterpMainNestedG, OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨Htriples, Hconc⟩
  isplitl [Htriples]; · iexact Htriples
  iexists b_main, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback, hqreq_dom, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · exact BI.Affine.affine
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · ipureintro; exact hfout_dom
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure_conc
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr Hraw _ Hpsi _ Hch_shr _
    have hch_shr_ext : absChildOutShrInputs ctx' A.absId A.waitsOn =
        iprop(remAbsShr r ∗ emp) := by
      rw [hwaits]; dsimp only [absChildOutShrInputs]; rw [hremShr_pipe]
    irevert Hch_shr; rw [hch_shr_ext]; iintro ⟨HremShr_c, _⟩
    have hq_raw : shrTokBag (GF := GF) γt L' S' q_req ls_in ⊢
        rawShrTokBag γt (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) := by
      rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    imod Hpure_conc $$ %(hpure hp.1 hp.2) [Hqraw Hsym_ret] Hcp_in HremShr_c with ⟨Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    isplitl []
    · rw [hp_sout_emp]; ipureintro; trivial
    isplitl []
    · rw [hcons_main_nil]; dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun_conc
    iintro %mainIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_ins, %hnd_in, %hcov_in⟩
      Hwp Hmut Hpmut Hpend_in Hch Hch_shr _ Hres_in _ _ Hshr Hraw _ Hpsi
    have hlen_ins' : mainIns.length = (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length := by
      rw [← hlen_allIn]; exact hlen_ins
    have hmut_le : loansIn.length ≤ mainIns.length := by omega
    have hn_le : loansIn.length + projMutIn.length ≤ mainIns.length := by omega
    have hloans_take : mainIns.take A.numLoansMut = mainIns.take loansIn.length := by rw [hlen_loans]
    have hpm_drop : (mainIns.drop A.numLoansMut).take A.projLoansData.length =
        (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length := by
      rw [hlen_loans, hlen_projLoans, List.drop_take]; congr 1; omega
    have hpm_len : ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length).length =
        projMutIn.length := by
      rw [List.length_drop, List.length_take]; omega
    have hch_drop : mainIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
        mainIns.drop (loansIn.length + projMutIn.length) := by
      rw [hlen_inSlots, hlen_pendIn, Nat.add_zero]
    irevert Hmut Hpmut Hch
    rw [hloans_take, hpm_drop, hch_drop]
    iintro Hmut Hpmut Hch
    icases (absMutLoanInputsNested_of_non_nested hloans_nn') $$ Hmut with ⟨%rfl, Hmut⟩
    irevert Hmut; rw [absMutLoanInputs_map_loans hfa_loans]; iintro Hmut
    ihave Hpmut_c := hpm_in' ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length)
      hpm_len $$ Hpmut
    have hch_ext : absChildOutInputs ctx' A.absId A.waitsOn (mainIns.drop (loansIn.length + projMutIn.length)) =
        iprop(remAbs r (mainIns.drop (loansIn.length + projMutIn.length)) ∗ emp) := by
      have hlen_dp : (mainIns.drop (loansIn.length + projMutIn.length)).length = (ctx'.edgeChildTys id_pipe A.absId).length := by
        rw [List.length_drop, hlen_ins']; omega
      rw [hwaits]; dsimp only [absChildOutInputs]
      rw [ite_eq_left (Nat.le_of_eq hlen_dp.symm), hrem_pipe, List.take_of_length_le (Nat.le_of_eq hlen_dp),
        List.drop_eq_nil_of_le (Nat.le_of_eq hlen_dp)]; rfl
    have hch_shr_ext : absChildOutShrInputs ctx' A.absId A.waitsOn =
        iprop(remAbsShr r ∗ emp) := by
      rw [hwaits]; dsimp only [absChildOutShrInputs]; rw [hremShr_pipe]
    irevert Hch Hch_shr; rw [hch_ext, hch_shr_ext]; iintro ⟨Hrem_c, _⟩ ⟨HremShr_c, _⟩
    have hq_raw : shrTokBag (GF := GF) γt L' S' q_req ls_in ⊢
        rawShrTokBag γt (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) := by
      rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    imod Hfun_conc $$ %mainIns %Φ_panic %Ψ %hlen_ins' Hwp Hmut Hpmut_c Hrem_c HremShr_c
      [Hqraw Hsym_ret] Hcp_in with ⟨%mainOuts, %hlen_out, HΨ, Hbm_c, Hpm_c, Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    iexists mainOuts, ls_out
    isplitl []
    · ipureintro; exact ⟨by rw [hlen_allOut, hchild_main_nil, List.length_nil, Nat.add_zero]; exact hlen_out, hls_out⟩
    iframe HΨ
    have htk_allOut : mainOuts.take A.allOutSlotData.length = mainOuts :=
      List.take_of_length_le (by rw [hlen_allOut]; omega)
    have hdp_allOut : mainOuts.drop A.allOutSlotData.length = [] :=
      List.drop_eq_nil_of_le (by rw [hlen_allOut]; omega)
    rw [htk_allOut, hdp_allOut, hlen_outSlots, hlen_bms]
    have hbm_all_le : borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length ≤ mainOuts.length := by
      rw [hlen_out, hpm_out_eq]
      rcases hno_mix_in with h | h
      · rw [h, List.nil_append, List.length_append, hpm_nest_len]; omega
      · have hnc : projMutOut_nestConc = [] := by cases projMutOut_nestConc <;> simp at h ⊢
        rw [show (ps_nest.flatMap activeBorrowMutTys).length = 0 from by rw [hpm_nest_len, hnc]; rfl]; omega
    have htk_bms_dir : (mainOuts.take (borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length)).take
        (ps_dir.flatMap activeBorrowMutTys).length = mainOuts.take borrowsOut.length := by
      rw [← hlen_bms_dir, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    have hdp_bms_nest : (mainOuts.take (borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length)).drop
        (ps_dir.flatMap activeBorrowMutTys).length =
        (mainOuts.drop borrowsOut.length).take (ps_nest.flatMap activeBorrowMutTys).length := by
      rw [← hlen_bms_dir, List.drop_take]; congr 1; omega
    have htk_outSlots : mainOuts.take (borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projMutOut_dir ++ projMutOut_nestSym).length) = mainOuts := by
      apply List.take_of_length_le
      rw [hlen_out, hpm_out_eq]
      rcases hno_mix_in with h | h
      · rw [h, List.nil_append, List.nil_append, List.length_append, hpm_nest_len]; omega
      · have hns : projMutOut_nestSym = [] := by cases projMutOut_nestConc <;> cases projMutOut_nestSym <;> simp at h ⊢
        have hnc : projMutOut_nestConc = [] := by cases projMutOut_nestConc <;> simp at h ⊢
        rw [h, hns, show (ps_nest.flatMap activeBorrowMutTys).length = 0 from by rw [hpm_nest_len, hnc]; rfl]
        simp only [List.append_nil, Nat.add_zero]
        omega
    rw [htk_outSlots]
    have hbm_dir_ent : concreteAbsMutOutputs (GF := GF) γt borrowsOut (mainOuts.take borrowsOut.length) ⊢
        absMutBorrowOutputsNested γt L' ctx' (ps_dir.flatMap activeBorrowMutTys)
          (mainOuts.take borrowsOut.length) := by
      rw [concreteAbsMutOutputs_eq_nested (resBor := fun _ _ _ => iprop(emp)) hbor_nn]
      refine concreteAbsMutOutputsNested_to_absMutBorrowOutputsNested hbor_fa' (fun p hp hn => ?_)
      exfalso
      suffices hgen : ∀ {kps : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
          List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) kps sls →
          (∀ kp ∈ kps, isNestedMutSlot kp.2 = Bool.false) →
          p ∈ sls → isNestedMutSlot p.2 = Bool.true → False from
        hgen hbor_fa hbor_nn hp hn
      intro kps sls hfa hnn' hmem hnt
      induction hfa with
      | nil => cases hmem
      | @cons kp sl kps' sls' h0 _ ih =>
        rcases List.mem_cons.mp hmem with rfl | htl
        · have hf := hnn' kp List.mem_cons_self
          rw [h0.2, hnt] at hf; cases hf
        · exact ih (fun q hq => hnn' q (List.mem_cons_of_mem _ hq)) htl
    have hres_emp : absNestedLoanResiduals (GF := GF) ctx' (regionAbsLoanMutTys A)
        (mainIns.take loansIn.length) [] = iprop(emp) := by
      suffices hgen : ∀ (sls : List (Loan × Ty)) (hvs : List DataVal),
          (∀ p ∈ sls, isNestedMutSlot p.2 = Bool.false) →
          hvs.length = sls.length →
          absNestedLoanResiduals (GF := GF) ctx' sls hvs [] = iprop(emp) from
        hgen (regionAbsLoanMutTys A) (mainIns.take loansIn.length) hloans_nn'
          (by rw [List.length_take, ← regionAbs_numLoansMut_eq, hlen_loans]; omega)
      intro sls
      induction sls with
      | nil => intro hvs _ hl; cases hvs with | nil => rfl | cons => simp at hl
      | cons sl sls ih =>
        intro hvs hnn' hl
        cases hvs with
        | nil => simp at hl
        | cons hv hvs =>
          have hn0 := hnn' sl List.mem_cons_self
          dsimp only [absNestedLoanResiduals]
          rw [hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih hvs (fun q hq => hnn' q (List.mem_cons_of_mem _ hq)) (Nat.succ.inj hl)
    have hpend_out_emp : absPendingProjOutputs (GF := GF) γt M ctx'
        ([] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip mainIns) A.projs
        ((mainOuts.drop (borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
          (projMutOut_dir ++ projMutOut_nestSym).length))) = iprop(emp) := by
      have hdp : mainOuts.drop (borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
          (projMutOut_dir ++ projMutOut_nestSym).length) = [] := by
        apply List.drop_eq_nil_of_le
        rw [hlen_out, hpm_out_eq]
        rcases hno_mix_in with h | h
        · rw [h, List.nil_append, List.nil_append, List.length_append, hpm_nest_len]; omega
        · have hns : projMutOut_nestSym = [] := by cases projMutOut_nestConc <;> cases projMutOut_nestSym <;> simp at h ⊢
          have hnc : projMutOut_nestConc = [] := by cases projMutOut_nestConc <;> simp at h ⊢
          rw [h, hns, show (ps_nest.flatMap activeBorrowMutTys).length = 0 from by rw [hpm_nest_len, hnc]; rfl]; omega
      rw [hdp]
      exact (absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx')
        (inTable := [] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip mainIns) hno_pend_all).2.2.2.2.1
    rw [hpend_out_emp, hres_emp, hcons_main_nil]
    rcases hno_mix_in with h_dir | h_nest
    · have hpm_eq' : projMutOut = projMutOut_nestConc ++ projMutOut_nestSym := by
        rw [hpm_out_eq, h_dir, List.nil_append]
      irevert Hpm_c; rw [hpm_eq']; iintro Hpm_c
      icases (concreteProjMut_append (GF := GF) projMutOut_nestConc projMutOut_nestSym _).mp $$ Hpm_c with
        ⟨Hpm_nest, Hpm_sym⟩
      isplitl [Hbm_c Hpm_nest]
      · rw [hbms_eq]
        iapply absMutBorrowOutputsNested_append (bms₀ := ps_dir.flatMap activeBorrowMutTys)
          (bms₁ := ps_nest.flatMap activeBorrowMutTys)
          (by rw [List.length_take, ← hlen_bms_dir]; omega)
        rw [htk_bms_dir, hdp_bms_nest]
        isplitl [Hbm_c]
        · iapply hbm_dir_ent; iexact Hbm_c
        · rw [hpm_nest_len]
          iapply hpm_nest _ (by rw [List.length_take, List.length_drop, hlen_out, hpm_out_eq, h_dir,
            List.nil_append, List.length_append]; omega)
          iexact Hpm_nest
      isplitl [Hpm_sym]
      · have hdp_eq : mainOuts.drop (borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length) =
            (mainOuts.drop borrowsOut.length).drop projMutOut_nestConc.length := by
          rw [List.drop_drop, hpm_nest_len]
        rw [hdp_eq]
        have hlen_sym : ((mainOuts.drop borrowsOut.length).drop projMutOut_nestConc.length).length =
            (projMutOut_dir ++ projMutOut_nestSym).length := by
          rw [h_dir, List.nil_append, List.length_drop, List.length_drop, hlen_out, hpm_out_eq,
            h_dir, List.nil_append, List.length_append]; omega
        have hps_eq : concreteProjMut (GF := GF) γt r projMutOut_nestSym
              ((mainOuts.drop borrowsOut.length).drop projMutOut_nestConc.length) ⊢
            concreteProjMut γt r (projMutOut_dir ++ projMutOut_nestSym)
              ((mainOuts.drop borrowsOut.length).drop projMutOut_nestConc.length) := by
          rw [h_dir, List.nil_append]
        iapply hpm_out' _ hlen_sym; iapply hps_eq; iexact Hpm_sym
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · dsimp only [absChildOutOutputs]; ipureintro; trivial
      isplitl []; · dsimp only [absChildOutShrOutputs]; ipureintro; trivial
      iframe Hshr_bag
      isplitl [Hsym_tok Hcp_out]
      · iapply hps_out'; iframe Hsym_tok Hcp_out
      isplitl []
      · exact BI.Affine.affine
      · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

    · have hns : projMutOut_nestSym = [] := by cases projMutOut_nestConc <;> cases projMutOut_nestSym <;> simp at h_nest ⊢
      have hnc : projMutOut_nestConc = [] := by cases projMutOut_nestConc <;> simp at h_nest ⊢
      have hnest_nil : ps_nest.flatMap activeBorrowMutTys = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [hpm_nest_len, hnc]; rfl
      isplitl [Hbm_c]
      · rw [hbms_eq, hnest_nil, List.append_nil, List.length_nil, Nat.add_zero]
        iapply hbm_dir_ent; iexact Hbm_c
      isplitl [Hpm_c]
      · rw [hnest_nil, List.length_nil, Nat.add_zero]
        have hlen_dir : (mainOuts.drop borrowsOut.length).length =
            (projMutOut_dir ++ projMutOut_nestSym).length := by
          rw [List.length_drop, hlen_out, hpm_out_eq, h_nest, List.append_nil, hns, List.append_nil]; omega
        have hpm_eq' : projMutOut = projMutOut_dir ++ projMutOut_nestSym := by
          rw [hpm_out_eq, h_nest, hns, List.append_nil]
        iapply hpm_out' _ hlen_dir
        irevert Hpm_c; rw [hpm_eq']; iintro Hpm_c
        iexact Hpm_c
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · dsimp only [absChildOutOutputs]; ipureintro; trivial
      isplitl []; · dsimp only [absChildOutShrOutputs]; ipureintro; trivial
      iframe Hshr_bag
      isplitl [Hsym_tok Hcp_out]
      · iapply hps_out'; iframe Hsym_tok Hcp_out
      isplitl []
      · exact BI.Affine.affine
      · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

private theorem concreteAbsInterpMainNestedG_wrap_step
    {γt : LLBC.ThreadId} {M : CoPset}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remTysLen : Nat}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {srcTys tgtTys : List DataTy} {b_main : BackClosure Eff} {pureShr : Bool}
    {mainIns : List DataVal} {Φ_panic : IProp GF} {Ψ : List DataVal → IProp GF}
    (hlen_src : srcTys.length = borrowsOut.length + projMutOut.length)
    (hlen_ins : mainIns.length = (loansIn.length + projMutIn.length) + remTysLen) :
    LeanDev.ITree.Iris.wpMWith M Φ_panic
        ((if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main) mainIns) Ψ ∗
      absMutLoanInputs γt id loansIn (mainIns.take loansIn.length) ∗
      concreteProjMut γt r projMutIn ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length) ∗
      remAbs r (mainIns.drop (loansIn.length + projMutIn.length)) ∗
      remAbsShr r ∗
      rawShrTokBag γt shrIn ∗
      concreteProjShr γt r projShrIn ∗
      ConcreteAbsInterpMainNestedG (GF := GF) γt M remAbs remAbsShr r
        loansIn projMutIn projShrIn remTysLen
        borrowsOut projMutOut projShrOut shrIn shrOut b_main pureShr ⊢ |={M}=>
      ∃ outVals : List DataVal,
        ⌜outVals.length = borrowsOut.length + projMutOut.length⌝ ∗
        Ψ (flattenDataValsToTys srcTys tgtTys outVals) ∗
        concreteAbsMutOutputs γt borrowsOut (outVals.take borrowsOut.length) ∗
        concreteProjMut γt r projMutOut (outVals.drop borrowsOut.length) ∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut := by
  iintro ⟨Hwp, Hmut, Hpmut, Hrem, HremShr, Hshr, Hcp, Hconc⟩
  irevert Hconc; dsimp only [ConcreteAbsInterpMainNestedG]; iintro Hconc
  icases BI.and_elim_r $$ Hconc with Hfun_conc
  by_cases hst : (srcTys == tgtTys) = Bool.true
  · have hst_eq : srcTys = tgtTys := beq_iff_eq.mp hst
    irevert Hwp
    simp only [hst, ↓reduceIte]
    iintro Hwp
    imod Hfun_conc $$ %mainIns %Φ_panic %Ψ %hlen_ins Hwp Hmut Hpmut Hrem HremShr Hshr Hcp with
      ⟨%outVals, %hlen_out, HΨ, Hbm_c, Hpm_c, Hshr_out, Hcp_out⟩
    imodintro
    have hself : flattenDataValsToTys srcTys tgtTys outVals = outVals := by
      rw [← hst_eq]
      exact flattenDataValsToTys_self srcTys outVals (hlen_out.trans hlen_src.symm)
    iexists outVals
    rw [hself]
    isplitl []; · ipureintro; exact hlen_out
    iframe HΨ Hbm_c Hpm_c Hshr_out Hcp_out
  · have hsf : (srcTys == tgtTys) = Bool.false := Bool.eq_false_iff.mpr hst
    irevert Hwp
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, wrapNestedMainBack, LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_bind_eq]
    iintro Hwp
    imod Hfun_conc $$ %mainIns %Φ_panic
      %(fun outVals => LeanDev.ITree.Iris.wpMWith M Φ_panic (.ret (flattenDataValsToTys srcTys tgtTys outVals)) Ψ)
      %hlen_ins Hwp Hmut Hpmut Hrem HremShr Hshr Hcp with
      ⟨%outVals, %hlen_out, HΨ_ret, Hbm_c, Hpm_c, Hshr_out, Hcp_out⟩
    irevert HΨ_ret
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ_ret
    imod HΨ_ret
    imodintro
    iexists outVals
    isplitl []; · ipureintro; exact hlen_out
    iframe HΨ_ret Hbm_c Hpm_c Hshr_out Hcp_out

private theorem tyFlattenTargetMatchList_nil_left {r : RegionVar} {ts : List DataTy}
    (h : TyFlattenTargetMatchList r [] ts) : ts = [] := by
  cases h; rfl

private theorem list_forall2_eraseTyData_eq {L' : Loan → LLBC.Loan} :
    ∀ {kps : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
      List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) kps sls →
      kps.map (fun kp => eraseTyData kp.2) = sls.map (fun sl => eraseTyData sl.2)
  | _, _, .nil => rfl
  | _, _, .cons h _ => by
    simp only [List.map_cons, h.2]
    exact congrArg _ (list_forall2_eraseTyData_eq ‹_›)

private theorem wrap_to_ownAbsEntry_lens
    {hlc : HasLC} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {r : RegionVar} {id_pipe : AbsId}
    {A : RegionAbs} {a_out_vals ps_dir ps_nest : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {muts : List RetMutLeafN}
    (habs_eq : A.vals = (ps_dir ++ ps_nest) ++ a_out_vals)
    (hprojs_eq : A.projs = projs_in ++ projs_out)
    (hwaits : A.waitsOn = [id_pipe])
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ ps_dir ++ ps_nest, activeLoanMutTys v = [])
    (hout_bms_nil : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length) :
    (∀ p ∈ A.projs, p.isPending = Bool.false) ∧
    (∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false) ∧
    (regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys) ∧
    List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn ∧
    A.numLoansMut = loansIn.length ∧
    A.projLoansData.length = projMutIn.length ∧
    A.numInSlots = loansIn.length + projMutIn.length ∧
    A.pendingProjLoansData.length = 0 ∧
    (A.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length ∧
    borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length ∧
    A.numBorrowsMut = borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length ∧
    A.projBorrowsData = projs_in.filterMap AbsProj.projBorrowsSlotData? ∧
    A.pendingProjBorrowsData.length = 0 ∧
    (A.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
    A.allOutSlotData.length =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length ∧
    A.numOutSlots =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length := by
  have hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false := by
    intro p hp; rw [hprojs_eq] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (hno_pl_in p hp).2
    · exact (hno_pb_out p hp).2
  obtain ⟨hp_l_nil, hp_b_nil, _⟩ :=
    absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx') (inTable := []) hno_pend_all
  have hloans_eq : regionAbsLoanMutTys A = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys]; rw [habs_eq, List.flatMap_append]
    have hnil : (ps_dir ++ ps_nest).flatMap activeLoanMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; exact hin_loans_nil
    rw [hnil, List.nil_append, hmut_out]
  have hloans_nn' : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false := by
    intro p hp; rw [hloans_eq] at hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    exact hloans_nn (m.ℓ_pl, m.τ) (hloans_in ▸ List.mem_map.mpr ⟨m, hm, rfl⟩)
  have hbms_eq : regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys := by
    dsimp only [regionAbsBorrowMutTys]; rw [habs_eq, List.flatMap_append, List.flatMap_append]
    have hnil : a_out_vals.flatMap activeBorrowMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; exact hout_bms_nil
    rw [hnil, List.append_nil]
  have hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn := by
    rw [hloans_eq, hloans_in]
    suffices hgen : ∀ (ms : List RetMutLeafN), (∀ m ∈ ms, L' m.ℓ_out = m.ℓ_pl) →
        List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
          ((ms.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)) from hgen muts hmut_L
    intro ms hL
    induction ms with
    | nil => exact .nil
    | cons m ms ih =>
      by_cases hm : (m.ρ == r) = Bool.true
      · simp only [List.filter_cons, hm, ↓reduceIte, List.map_cons]
        exact .cons ⟨hL m List.mem_cons_self, rfl⟩ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hlen_loans : A.numLoansMut = loansIn.length := by
    rw [regionAbs_numLoansMut_eq, hfa_loans.length_eq]
  have hlen_projLoans : A.projLoansData.length = projMutIn.length := by
    have h0 : projs_in.filterMap AbsProj.projLoansSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
          ps.filterMap AbsProj.projLoansSlotData? = [] from
        hgen projs_in (fun p hp => (hno_pl_in p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    dsimp only [RegionAbs.projLoansData]; rw [hprojs_eq, List.filterMap_append, h0, List.nil_append]
    exact hpm_in_len
  have hlen_inSlots : A.numInSlots = loansIn.length + projMutIn.length := by
    dsimp only [RegionAbs.numInSlots, RegionAbs.inSlotData]
    rw [List.length_append, List.length_map, regionAbs_loansMutData_length, hlen_loans, hlen_projLoans]
  have hlen_pendIn : A.pendingProjLoansData.length = 0 := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hp_l_nil]; rfl
  have hlen_childOut : (A.childOutSlotData ctx'.edgeChildTys).length = (ctx'.edgeChildTys id_pipe A.absId).length := by
    dsimp only [RegionAbs.childOutSlotData]; rw [hwaits]; simp [List.flatMap_cons, List.flatMap_nil]
  have hlen_allIn : (A.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length := by
    dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
    change A.numInSlots + A.pendingProjLoansData.length + (A.childOutSlotData ctx'.edgeChildTys).length = _
    rw [hlen_inSlots, hlen_pendIn, hlen_childOut]; omega
  have hlen_bms_dir : borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length :=
    hbor_fa.length_eq
  have hlen_bms : A.numBorrowsMut =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length := by
    rw [regionAbs_numBorrowsMut_eq, hbms_eq, List.length_append, hlen_bms_dir]
  have hpb_out_nil : projs_out.filterMap AbsProj.projBorrowsSlotData? = [] := by
    suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
        ps.filterMap AbsProj.projBorrowsSlotData? = [] from
      hgen projs_out (fun p hp => (hno_pb_out p hp).1)
    intro ps hnp
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp0 := hnp p List.mem_cons_self
      cases p with
      | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp0
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simpa [AbsProj.projBorrowsSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
  have hprojBorrowsData_eq : A.projBorrowsData = projs_in.filterMap AbsProj.projBorrowsSlotData? := by
    dsimp only [RegionAbs.projBorrowsData]; rw [hprojs_eq, List.filterMap_append, hpb_out_nil, List.append_nil]
  have hlen_pendOut : A.pendingProjBorrowsData.length = 0 := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hp_b_nil]; rfl
  have hbm_data_eq : A.borrowsMutData.map Prod.snd =
      (ps_dir.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
      (ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) := by
    dsimp only [RegionAbs.borrowsMutData]
    rw [habs_eq, List.flatMap_append, List.flatMap_append]
    have hnil_out : a_out_vals.flatMap Val.activeBorrowsMutData = [] := by
      rw [List.flatMap_eq_nil_iff]; intro v hv
      rw [activeBorrowsMutData_eq_map, hout_bms_nil v hv]; rfl
    rw [hnil_out, List.append_nil, List.map_append]
    have hmap_fm : ∀ (vs : List Val),
        (vs.flatMap Val.activeBorrowsMutData).map Prod.snd =
          (vs.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) := by
      intro vs
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.flatMap_cons, List.map_append, ih, activeBorrowsMutData_eq_map, List.map_map]
        rfl
    rw [hmap_fm ps_dir, hmap_fm ps_nest]
  have hallOut_tys : A.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
    have hp_b_data_nil : A.pendingProjBorrowsData = [] := by
      dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hp_b_nil]
    rw [RegionAbs.allOutSlotData_of_no_pending hp_b_data_nil]
    dsimp only [RegionAbs.outSlotData]
    rw [List.map_append, List.map_map, hprojBorrowsData_eq]
    have hmap_l : (A.borrowsMutData.map (Prod.snd ∘ fun (x : Loan × DataTy) => (SlotKey.loan x.1, x.2))) =
        A.borrowsMutData.map Prod.snd := by
      simp [Function.comp]
    rw [hmap_l, hbm_data_eq, ← list_forall2_eraseTyData_eq hbor_fa, List.append_assoc]
  have hlen_allOut : A.allOutSlotData.length =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length := by
    have hlen_m := congrArg List.length hallOut_tys
    simpa [List.length_map, List.length_append, Nat.add_assoc] using hlen_m
  have hlen_outSlots : A.numOutSlots =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.outSlotData]
    rw [List.length_append, List.length_map, regionAbs_borrowsMutData_length, hlen_bms, hprojBorrowsData_eq]
  exact ⟨hno_pend_all, hloans_nn', hbms_eq, hfa_loans, hlen_loans, hlen_projLoans,
    hlen_inSlots, hlen_pendIn, hlen_allIn, hlen_bms_dir, hlen_bms, hprojBorrowsData_eq,
    hlen_pendOut, hallOut_tys, hlen_allOut, hlen_outSlots⟩

private theorem wrap_to_ownAbsEntry_shr_facts
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {r : RegionVar}
    {A : RegionAbs} {a_out_vals ps_dir ps_nest : List Val}
    {shrs : List RetShrLeafN} {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (habs_eq : A.vals = (ps_dir ++ ps_nest) ++ a_out_vals)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ shrs, e.ρ = r → ∃ hv, S' e.ℓ_out = some (e.u_pl, hv))
    (hS_in : ∀ x ∈ inShrs, x.1 = r → ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r → A.containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsTopBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) :
    (∀ ℓ, ((shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ℓ).isSome =
        Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, ((shrFoldNested (inShrs.filter (fun x => x.1 == r))) ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
    (((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
        (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
      shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) ∧
    ((inShrs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
      shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2))) ∧
    (∀ x ∈ (shrs.filter (fun e => e.ρ == r)).map (fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)),
      ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) ∧
    (∀ x ∈ inShrs.filter (fun x => x.1 == r), ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) := by
  have hqreq_dom : ∀ ℓ, ((shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map
      fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true := by
    intro ℓ hℓ; rw [shrFoldNested_isSome_iff] at hℓ
    obtain ⟨x, hx, rfl⟩ := hℓ; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    exact hshrs_mem e he_m (beq_iff_eq.mp he_r)
  have hfout_dom : ∀ ℓ, ((shrFoldNested (inShrs.filter (fun x => x.1 == r))) ℓ).isSome =
      A.containsTopBorrowShrRes ℓ := by
    intro ℓ; apply Bool.eq_iff_iff.mpr; rw [shrFoldNested_isSome_iff]
    dsimp only [RegionAbs.containsTopBorrowShrRes]; rw [habs_eq, List.any_append]
    have hout_f : (a_out_vals.any (Val.containsTopBorrowShrRes ℓ)) = Bool.false :=
      Bool.eq_false_iff.mpr fun ht => by
        rw [List.any_eq_true] at ht; obtain ⟨v, hv, hvc⟩ := ht
        rw [hout_no_bsr v hv ℓ] at hvc; cases hvc
    rw [hout_f, Bool.or_false, hin_bsr ℓ]
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
      exact ⟨x, hx_m, beq_iff_eq.mp hx_r, rfl⟩
    · rintro ⟨x, hx, hxr, rfl⟩
      exact ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxr⟩, rfl⟩
  have hmap_shrs :
      ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
          (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) := by
    suffices hgen : ∀ (es : List RetShrLeafN), (∀ e ∈ es, L' e.ℓ_out = e.ℓ_pl) →
        ((es.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
            (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt r (es.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) from hgen shrs hshr_L
    intro es hL
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases he : (e.ρ == r) = Bool.true
      · simp only [List.filter_cons, List.map_cons, he, ↓reduceIte, shrTokAt]
        rw [hL e List.mem_cons_self]
        exact congrArg _ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      · simp only [List.filter_cons, List.map_cons, he, Bool.false_eq_true, ↓reduceIte, shrTokAt]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hmap_inShrs :
      (inShrs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) := by
    suffices hgen : ∀ (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
        (xs.filter (fun x => x.1 == r)).map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt r (xs.map fun x => (x.1, L' x.2.1, x.2.2)) from hgen inShrs
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : (x.1 == r) = Bool.true
      · simp only [List.filter_cons, List.map_cons, hx, ↓reduceIte, shrTokAt]; exact congrArg _ ih
      · simp only [List.filter_cons, List.map_cons, hx, Bool.false_eq_true, ↓reduceIte, shrTokAt]; exact ih
  have hS_shrs_f : ∀ x ∈ (shrs.filter (fun e => e.ρ == r)).map (fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)),
      ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    exact hS_shrs e he_m (beq_iff_eq.mp he_r)
  have hS_in_f : ∀ x ∈ inShrs.filter (fun x => x.1 == r), ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx; obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
    exact hS_in x hx_m (beq_iff_eq.mp hx_r)
  exact ⟨hqreq_dom, hfout_dom, hmap_shrs, hmap_inShrs, hS_shrs_f, hS_in_f⟩

private theorem wrap_to_ownAbsEntry_proj_lifts
    {γt : LLBC.ThreadId} {S_sym' : SymCtx} {r : RegionVar}
    {A : RegionAbs} {projs_in projs_out : List AbsProj}
    {projMutIn projShrIn projShrOut : List (Ty × LLBC.Val)}
    {projMutOut_dir projMutOut_nestSym : List (Ty × LLBC.Val)}
    {symBs : List RetSymBLeafN} {symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hprojs_eq : A.projs = projs_in ++ projs_out)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hfm_sym : TyFlattenTargetMatchList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hpm_in : ∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hpm_out : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' projs_in
            (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn)
    (hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' projs_in) :
    (∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs) ∧
    (∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' A.projs
            (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) ∧
    (absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn) ∧
    (rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' A.projs) := by
  have hpm_in' : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs := by
    intro hvs hl
    have h0 : projs_in.filterMap AbsProj.projLoansSlotData? = [] := by
      suffices hgen : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isProjLoans = Bool.false) →
          ps.filterMap AbsProj.projLoansSlotData? = [] from
        hgen projs_in (fun p hp => (hno_pl_in p hp).1)
      intro ps hnp
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have hp0 := hnp p List.mem_cons_self
        cases p with
        | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp0
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simpa [AbsProj.projLoansSlotData?] using ih (fun q hq => hnp q (List.mem_cons_of_mem _ hq))
    have hap := (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := projs_in) (ps₁ := projs_out) (hvs₀ := []) (hvs₁ := hvs)
      (congrArg List.length h0).symm).mp
    have hemp_in : (absProjMutInputs (GF := GF) γt S_sym' projs_in []) ⊣⊢ iprop(emp) :=
      (absProjMutInputs_of_noProjLoans (fun p hp => (hno_pl_in p hp).1)).2
    rw [hprojs_eq]
    refine hap.trans ((BI.sep_mono hemp_in.mp (hpm_in hvs hl)).trans BI.emp_sep.mp)
  have hpm_out' : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym' A.projs
          (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
            ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := by
    intro hvs hl
    iintro Hc
    icases concreteProjMut_tyMatchesFlatten (hm := hfm_sym) _ hvs $$ Hc with ⟨%hsh, Hc'⟩
    have hmap_ss : ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst).map (giveBackDataTy [r]) =
        (projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1 := by
      rw [List.map_map]; rfl
    have hflat_len : (flattenDataValsToTys
        ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs).length =
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length := by
      rw [← hmap_ss]
      simpa [List.length_map] using FlattenTargetMatchList.flatten_length hsh
    have hap := (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := projs_in) (ps₁ := projs_out)
      (hvs₀ := flattenDataValsToTys
        ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)
      (hvs₁ := []) hflat_len).mpr
    rw [List.append_nil] at hap
    have hemp_out : iprop(emp) ⊢ absProjMutOutputs (GF := GF) γt S_sym' projs_out [] := by
      have hcr : (emp : IProp GF) ⊢ concreteProjMut γt r [] [] := by
        dsimp only [concreteProjMut]; exact BI.true_intro
      exact hcr.trans
        (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows (r := r) (fun p hp => (hno_pb_out p hp).1)).2
    rw [hprojs_eq]
    iapply hap
    isplitl [Hc']
    · iapply hpm_out _ hl; iexact Hc'
    · iapply hemp_out; ipureintro; trivial
  have hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn := by
    rw [hprojs_eq]
    refine (absProjShrInputs_append_ns projs_in projs_out).mp.trans ?_
    rw [absProjShrInputs_of_noProjLoans (fun p hp => (hno_pl_in p hp).1)]
    exact BI.emp_sep.mp.trans hps_in
  have hps_out' : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym' A.projs := by
    rw [hprojs_eq]
    have hap := (absProjShrOutputs_append_here (GF := GF) (γt := γt) (S_sym := S_sym') projs_in projs_out).mpr
    rw [absProjShrOutputs_of_noProjBorrows (fun p hp => (hno_pb_out p hp).1)] at hap
    exact hps_out.trans (BI.sep_emp.mpr.trans hap)
  exact ⟨hpm_in', hpm_out', hps_in', hps_out'⟩

private theorem wrap_to_ownAbsEntry_mut_outputs
    {γt : LLBC.ThreadId} {L' : Loan → LLBC.Loan} {S_sym' : SymCtx} {ctx' : NestedResCtx GF}
    {r : RegionVar} {A : RegionAbs} {ps_dir ps_nest : List Val}
    {projs_in : List AbsProj} {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val)}
    {srcTys : List DataTy} {outVals : List DataVal}
    (hbms_eq : regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys)
    (hsrcTys : srcTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1))
    (hallOut_tys : A.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hlen_allOut : A.allOutSlotData.length =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length)
    (hlen_bms_dir : borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length)
    (hlen_bms : A.numBorrowsMut = borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length)
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false)
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hfm_conc : TyFlattenTargetMatchList r (projMutOut_nestConc.map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hfm_sym : TyFlattenTargetMatchList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
        concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L' ctx'
            (ps_nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (hpm_out' : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' A.projs
            (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hlen_out : outVals.length = borrowsOut.length + projMutOut.length) :
    concreteAbsMutOutputs (GF := GF) γt borrowsOut (outVals.take borrowsOut.length) ∗
      concreteProjMut γt r projMutOut (outVals.drop borrowsOut.length) ⊢
      ∃ mainOuts : List DataVal,
        ⌜flattenDataValsToTys srcTys (A.allOutSlotData.map Prod.snd) outVals = mainOuts ∧
          mainOuts.length = A.allOutSlotData.length⌝ ∗
        absMutBorrowOutputsNested (GF := GF) γt L' ctx' (regionAbsBorrowMutTys A)
          (mainOuts.take A.numBorrowsMut) ∗
        absProjMutOutputs γt S_sym' A.projs (mainOuts.drop A.numBorrowsMut) := by
  iintro ⟨Hbm_c, Hpm_c⟩
  have hbm_dir_ent : concreteAbsMutOutputs (GF := GF) γt borrowsOut (outVals.take borrowsOut.length) ⊢
      absMutBorrowOutputsNested γt L' ctx' (ps_dir.flatMap activeBorrowMutTys)
        (outVals.take borrowsOut.length) := by
    rw [concreteAbsMutOutputs_eq_nested (resBor := fun _ _ _ => iprop(emp)) hbor_nn]
    refine concreteAbsMutOutputsNested_to_absMutBorrowOutputsNested hbor_fa (fun p hp hn => ?_)
    exfalso
    suffices hgen : ∀ {kps : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
        List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) kps sls →
        (∀ kp ∈ kps, isNestedMutSlot kp.2 = Bool.false) →
        p ∈ sls → isNestedMutSlot p.2 = Bool.true → False from
      hgen hbor_fa hbor_nn hp hn
    intro kps sls hfa hnn' hmem hnt
    induction hfa with
    | nil => cases hmem
    | @cons kp sl kps' sls' h0 _ ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hf := hnn' kp List.mem_cons_self; rw [h0.2, hnt] at hf; cases hf
      · exact ih (fun q hq => hnn' q (List.mem_cons_of_mem _ hq)) htl
  have hdir_len : (outVals.take borrowsOut.length).length = borrowsOut.length := by
    rw [List.length_take]; omega
  rcases hno_mix_in with h_dir | h_nest
  · have hpm_eq' : projMutOut = projMutOut_nestConc ++ projMutOut_nestSym := by
      rw [hpm_out_eq, h_dir, List.nil_append]
    irevert Hpm_c; rw [hpm_eq']; iintro Hpm_c
    icases (concreteProjMut_append (GF := GF) projMutOut_nestConc projMutOut_nestSym _).mp $$ Hpm_c with
      ⟨Hpm_conc, Hpm_sym⟩
    let outDir := outVals.take borrowsOut.length
    let outProj := outVals.drop borrowsOut.length
    let outConc := outProj.take projMutOut_nestConc.length
    let outSym := outProj.drop projMutOut_nestConc.length
    have hfm_sym' : TyFlattenTargetMatchList r (projMutOut_nestSym.map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
      simpa [h_dir] using hfm_sym
    icases concreteProjMut_tyMatchesFlatten (hm := hfm_conc) projMutOut_nestConc outConc $$ Hpm_conc with
      ⟨%hshConc, Hpm_conc⟩
    icases concreteProjMut_tyMatchesFlatten (hm := hfm_sym') projMutOut_nestSym outSym $$ Hpm_sym with
      ⟨%hshSym, Hpm_sym⟩
    let flatConc := flattenDataValsToTys
      (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) outConc
    let flatSym := flattenDataValsToTys
      (projMutOut_nestSym.map fun q => giveBackDataTy [r] q.1)
      ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outSym
    have hlen_flatConc : flatConc.length = (ps_nest.flatMap activeBorrowMutTys).length := by
      dsimp only [flatConc]
      have hmap_c : (projMutOut_nestConc.map Prod.fst).map (giveBackDataTy [r]) =
          projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1 := by
        rw [List.map_map]; rfl
      rw [← hmap_c]
      simpa [List.length_map] using FlattenTargetMatchList.flatten_length hshConc
    have hlen_flatSym : flatSym.length = (projs_in.filterMap AbsProj.projBorrowsSlotData?).length := by
      dsimp only [flatSym]
      have hmap_s : (projMutOut_nestSym.map Prod.fst).map (giveBackDataTy [r]) =
          projMutOut_nestSym.map fun q => giveBackDataTy [r] q.1 := by
        rw [List.map_map]; rfl
      rw [← hmap_s]
      simpa [List.length_map] using FlattenTargetMatchList.flatten_length hshSym
    have hsplit_out : outVals = outDir ++ (outConc ++ outSym) := by
      dsimp only [outDir, outConc, outSym, outProj]
      rw [List.take_append_drop, List.take_append_drop]
    have hsrc_split : srcTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
        (projMutOut_nestConc.map (fun q => giveBackDataTy [r] q.1) ++
          projMutOut_nestSym.map (fun q => giveBackDataTy [r] q.1)) := by
      rw [hsrcTys, hpm_eq', List.map_append]
    have hmap_conc_ss : (projMutOut_nestConc.map Prod.fst).map (giveBackDataTy [r]) =
        projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1 := by
      rw [List.map_map]; rfl
    have hmap_sym_ss : (projMutOut_nestSym.map Prod.fst).map (giveBackDataTy [r]) =
        projMutOut_nestSym.map fun q => giveBackDataTy [r] q.1 := by
      rw [List.map_map]; rfl
    have hmain_eq : flattenDataValsToTys srcTys (A.allOutSlotData.map Prod.snd) outVals =
        outDir ++ (flatConc ++ flatSym) := by
      rw [hsplit_out, hsrc_split, hallOut_tys]
      dsimp only [flatConc, flatSym]
      rw [← hmap_conc_ss, ← hmap_sym_ss]
      exact flattenDataValsToTys_mainOut_split (hmConc := hfm_conc.toData) (hmSym := hfm_sym'.toData)
        (by rw [List.length_map]; exact hdir_len) hshConc hshSym
    let mainOuts := outDir ++ (flatConc ++ flatSym)
    have hlen_mainOuts : mainOuts.length = A.allOutSlotData.length := by
      dsimp only [mainOuts]
      rw [List.length_append, List.length_append, hdir_len, hlen_flatConc, hlen_flatSym, hlen_allOut]; omega
    iexists mainOuts
    isplitl []
    · ipureintro; exact ⟨hmain_eq, hlen_mainOuts⟩
    have htk_bm : mainOuts.take A.numBorrowsMut = outDir ++ flatConc := by
      dsimp only [mainOuts]
      rw [hlen_bms, ← List.append_assoc, List.take_left' (by rw [List.length_append, hdir_len, hlen_flatConc])]
    have hdp_bm : mainOuts.drop A.numBorrowsMut = flatSym := by
      dsimp only [mainOuts]
      rw [hlen_bms, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hdir_len, hlen_flatConc])]
    rw [htk_bm, hdp_bm]
    isplitl [Hbm_c Hpm_conc]
    · rw [hbms_eq]
      iapply absMutBorrowOutputsNested_append (bms₀ := ps_dir.flatMap activeBorrowMutTys)
        (bms₁ := ps_nest.flatMap activeBorrowMutTys)
        (by rw [List.length_append, ← hlen_bms_dir]; dsimp only [outDir]; rw [hdir_len]; omega)
      dsimp only [outDir]
      rw [List.take_left' (by rw [hdir_len, hlen_bms_dir]), List.drop_left' (by rw [hdir_len, hlen_bms_dir])]
      isplitl [Hbm_c]
      · iapply hbm_dir_ent; iexact Hbm_c
      · have hlen_oc : outConc.length = projMutOut_nestConc.length := by
          dsimp only [outConc, outProj]
          rw [List.length_take, List.length_drop, hlen_out, hpm_eq', List.length_append]; omega
        iapply hpm_nest outConc hlen_oc; iexact Hpm_conc
    · have hlen_os : outSym.length = (projMutOut_dir ++ projMutOut_nestSym).length := by
        dsimp only [outSym, outProj]
        rw [h_dir, List.nil_append, List.length_drop, List.length_drop, hlen_out, hpm_eq', List.length_append]; omega
      have hflat_rw : flatSym = flattenDataValsToTys
          ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
          ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outSym := by
        simp [flatSym, h_dir]
      rw [hflat_rw]
      iapply hpm_out' outSym hlen_os
      irevert Hpm_sym; rw [h_dir, List.nil_append]; iintro Hpm_sym; iexact Hpm_sym
  · obtain ⟨hnc, hns⟩ := List.append_eq_nil_iff.mp h_nest
    have hnest_nil : ps_nest.flatMap activeBorrowMutTys = [] := by
      have hfm_c' : TyFlattenTargetMatchList r []
          ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) := by
        simpa [hnc] using hfm_conc
      exact List.map_eq_nil_iff.mp (tyFlattenTargetMatchList_nil_left hfm_c')
    have hpm_eq' : projMutOut = projMutOut_dir := by
      rw [hpm_out_eq, h_nest, List.append_nil]
    irevert Hpm_c; rw [hpm_eq']; iintro Hpm_c
    let outDir := outVals.take borrowsOut.length
    let outProj := outVals.drop borrowsOut.length
    have hfm_sym' : TyFlattenTargetMatchList r (projMutOut_dir.map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
      simpa [hns] using hfm_sym
    icases concreteProjMut_tyMatchesFlatten (hm := hfm_sym') projMutOut_dir outProj $$ Hpm_c with
      ⟨%hshDir, Hpm_c⟩
    let flatDir := flattenDataValsToTys
      (projMutOut_dir.map fun q => giveBackDataTy [r] q.1)
      ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outProj
    have hlen_flatDir : flatDir.length = (projs_in.filterMap AbsProj.projBorrowsSlotData?).length := by
      dsimp only [flatDir]
      have hmap_d : (projMutOut_dir.map Prod.fst).map (giveBackDataTy [r]) =
          projMutOut_dir.map fun q => giveBackDataTy [r] q.1 := by
        rw [List.map_map]; rfl
      rw [← hmap_d]
      simpa [List.length_map] using FlattenTargetMatchList.flatten_length hshDir
    have hsplit_out : outVals = outDir ++ outProj := (List.take_append_drop _ _).symm
    have hsrc_split : srcTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
        projMutOut_dir.map (fun q => giveBackDataTy [r] q.1) := by
      rw [hsrcTys, hpm_eq']
    have hmain_eq : flattenDataValsToTys srcTys (A.allOutSlotData.map Prod.snd) outVals =
        outDir ++ flatDir := by
      rw [hsplit_out, hsrc_split, hallOut_tys, hnest_nil, List.map_nil, List.nil_append]
      exact flattenDataValsToTys_append_self_left _ _ _ _ _ (by rw [List.length_map]; exact hdir_len)
    let mainOuts := outDir ++ flatDir
    have hlen_mainOuts : mainOuts.length = A.allOutSlotData.length := by
      dsimp only [mainOuts]
      rw [List.length_append, hdir_len, hlen_flatDir, hlen_allOut, hnest_nil, List.length_nil, Nat.add_zero]
    iexists mainOuts
    isplitl []
    · ipureintro; exact ⟨hmain_eq, hlen_mainOuts⟩
    have htk_bm : mainOuts.take A.numBorrowsMut = outDir := by
      dsimp only [mainOuts]
      rw [hlen_bms, hnest_nil, List.length_nil, Nat.add_zero, List.take_left' hdir_len]
    have hdp_bm : mainOuts.drop A.numBorrowsMut = flatDir := by
      dsimp only [mainOuts]
      rw [hlen_bms, hnest_nil, List.length_nil, Nat.add_zero, List.drop_left' hdir_len]
    rw [htk_bm, hdp_bm]
    isplitl [Hbm_c]
    · rw [hbms_eq, hnest_nil, List.append_nil]
      iapply hbm_dir_ent; iexact Hbm_c
    · have hlen_od : outProj.length = (projMutOut_dir ++ projMutOut_nestSym).length := by
        dsimp only [outProj]
        rw [hns, List.append_nil, List.length_drop, hlen_out, hpm_eq']
        omega
      have hflat_rw : flatDir = flattenDataValsToTys
          ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
          ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outProj := by
        simp [flatDir, hns]
      rw [hflat_rw]
      iapply hpm_out' outProj hlen_od
      irevert Hpm_c; rw [hns, List.append_nil]; iintro Hpm_c; iexact Hpm_c

private theorem wrap_to_ownAbsEntry_res_emp
    {ctx' : NestedResCtx GF} {A : RegionAbs} {loansIn : List (LLBC.Loan × Ty)} {mainIns : List DataVal}
    (hloans_nn' : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hlen_loans : A.numLoansMut = loansIn.length)
    (hlen_loans_le : loansIn.length ≤ mainIns.length) :
    absNestedLoanResiduals (GF := GF) ctx' (regionAbsLoanMutTys A) (mainIns.take loansIn.length) [] =
      iprop(emp) := by
  suffices hgen : ∀ (sls : List (Loan × Ty)) (hvs : List DataVal),
      (∀ p ∈ sls, isNestedMutSlot p.2 = Bool.false) →
      hvs.length = sls.length →
      absNestedLoanResiduals (GF := GF) ctx' sls hvs [] = iprop(emp) from
    hgen (regionAbsLoanMutTys A) (mainIns.take loansIn.length) hloans_nn'
      (by rw [List.length_take, ← regionAbs_numLoansMut_eq, hlen_loans]; omega)
  intro sls
  induction sls with
  | nil => intro hvs _ hl; cases hvs with | nil => rfl | cons => simp at hl
  | cons sl sls ih =>
    intro hvs hnn' hl
    cases hvs with
    | nil => simp at hl
    | cons hv hvs =>
      have hn0 := hnn' sl List.mem_cons_self
      dsimp only [absNestedLoanResiduals]
      rw [hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hvs (fun q hq => hnn' q (List.mem_cons_of_mem _ hq)) (Nat.succ.inj hl)

private theorem wrap_to_ownAbsEntry_core_true
    {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_post : SemEnv Eff}
    {ctx' : NestedResCtx GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {id_pipe : AbsId}
    {A : RegionAbs} {ps_dir ps_nest : List Val}
    {projs_in : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val)}
    {shrs_r inShrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_rets tok_shrs tok_symIn tok_args tok_inShrs tok_symOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {srcTys : List DataTy} {b_main : BackClosure Eff} {pureShr : Bool}
    (hst_eq : srcTys = A.allOutSlotData.map Prod.snd)
    (hwaits : A.waitsOn = [id_pipe])
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hback_t : ρ_post.getBack A.absId = some b_main)
    (hsrcTys : srcTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1))
    (hrem_pipe : ∀ v, ctx'.remAbs id_pipe A.absId v = remAbs r v)
    (hremShr_pipe : ctx'.remAbsShr id_pipe A.absId = remAbsShr r)
    (hcons_main_nil : ctx'.consumers A.absId = [])
    (hchild_main_nil : ctx'.childTys A.absId = [])
    (hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hloans_nn' : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hbms_eq : regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys)
    (hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn)
    (hlen_loans : A.numLoansMut = loansIn.length)
    (hlen_projLoans : A.projLoansData.length = projMutIn.length)
    (hlen_inSlots : A.numInSlots = loansIn.length + projMutIn.length)
    (hlen_pendIn : A.pendingProjLoansData.length = 0)
    (hlen_allIn : (A.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length)
    (hlen_bms_dir : borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length)
    (hlen_bms : A.numBorrowsMut = borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length)
    (hallOut_tys : A.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hlen_allOut : A.allOutSlotData.length =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length)
    (hlen_outSlots : A.numOutSlots =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length)
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false)
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hfm_conc : TyFlattenTargetMatchList r (projMutOut_nestConc.map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hfm_sym : TyFlattenTargetMatchList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
        concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L' ctx'
            (ps_nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (hpm_in' : ∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hpm_out' : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' A.projs
            (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
        rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn)
    (hps_out' : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' A.projs)
    (hp_sout_emp : absPendingProjShrOutputs (GF := GF) γt M ctx' A.projs = iprop(emp))
    (hqreq_dom : ∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hfout_dom : ∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hshrs_perm : tok_rets.Perm (tok_shrs ++ tok_symIn))
    (hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut))
    (hmap_shrs : shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs)
    (hmap_inShrs : inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs)
    (hS_shrs_f : ∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hS_in_f : ∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) :
    TriplesAddrAgree L' S' (NestedShrTriple A.vals) ∗
      ConcreteAbsInterpMainNestedG (GF := GF) γt M remAbs remAbsShr r
        loansIn projMutIn projShrIn (ctx'.edgeChildTys id_pipe A.absId).length
        borrowsOut projMutOut projShrOut
        tok_rets tok_args b_main pureShr ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ_post ctx'
        (shrFoldNested shrs_r) (shrFoldNested inShrs_r) A [] [] := by
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨Htriples, Hconc⟩
  isplitl [Htriples]; · iexact Htriples
  irevert Hconc; dsimp only [ConcreteAbsInterpMainNestedG]; iintro Hconc
  iexists b_main, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback_t, hqreq_dom, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · exact BI.Affine.affine
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · ipureintro; exact hfout_dom
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure_conc
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr Hraw _ Hpsi _ Hch_shr _
    have hch_shr_ext : absChildOutShrInputs ctx' A.absId A.waitsOn =
        iprop(remAbsShr r ∗ emp) := by
      rw [hwaits]; dsimp only [absChildOutShrInputs]; rw [hremShr_pipe]
    irevert Hch_shr; rw [hch_shr_ext]; iintro ⟨HremShr_c, _⟩
    have hq_raw : shrTokBag (GF := GF) γt L' S' (shrFoldNested shrs_r) ls_in ⊢
        rawShrTokBag γt tok_shrs := by
      rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    imod Hpure_conc $$ %(hpure hp.1 hp.2) [Hqraw Hsym_ret] Hcp_in HremShr_c with ⟨Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    isplitl []
    · rw [hp_sout_emp]; ipureintro; trivial
    isplitl []
    · rw [hcons_main_nil]; dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun_conc
    iintro %mainIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_ins, %hnd_in, %hcov_in⟩
      Hwp Hmut Hpmut _ Hch Hch_shr _ _ _ _ Hshr _ _ Hpsi
    have hlen_ins' : mainIns.length = (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length := by
      rw [← hlen_allIn]; exact hlen_ins
    have hloans_take : mainIns.take A.numLoansMut = mainIns.take loansIn.length := by rw [hlen_loans]
    have hpm_drop : (mainIns.drop A.numLoansMut).take A.projLoansData.length =
        (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length := by
      rw [hlen_loans, hlen_projLoans, List.drop_take]; congr 1; omega
    have hpm_len : ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length).length =
        projMutIn.length := by
      rw [List.length_drop, List.length_take]; omega
    have hch_drop : mainIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
        mainIns.drop (loansIn.length + projMutIn.length) := by
      rw [hlen_inSlots, hlen_pendIn, Nat.add_zero]
    irevert Hmut Hpmut Hch
    rw [hloans_take, hpm_drop, hch_drop]
    iintro Hmut Hpmut Hch
    icases (absMutLoanInputsNested_of_non_nested hloans_nn') $$ Hmut with ⟨%rfl, Hmut⟩
    irevert Hmut; rw [absMutLoanInputs_map_loans hfa_loans]; iintro Hmut
    ihave Hpmut_c := hpm_in' ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length)
      hpm_len $$ Hpmut
    have hch_ext : absChildOutInputs ctx' A.absId A.waitsOn (mainIns.drop (loansIn.length + projMutIn.length)) =
        iprop(remAbs r (mainIns.drop (loansIn.length + projMutIn.length)) ∗ emp) := by
      have hlen_dp : (mainIns.drop (loansIn.length + projMutIn.length)).length = (ctx'.edgeChildTys id_pipe A.absId).length := by
        rw [List.length_drop, hlen_ins']; omega
      rw [hwaits]; dsimp only [absChildOutInputs]
      rw [ite_eq_left (Nat.le_of_eq hlen_dp.symm), hrem_pipe, List.take_of_length_le (Nat.le_of_eq hlen_dp),
        List.drop_eq_nil_of_le (Nat.le_of_eq hlen_dp)]; rfl
    have hch_shr_ext : absChildOutShrInputs ctx' A.absId A.waitsOn =
        iprop(remAbsShr r ∗ emp) := by
      rw [hwaits]; dsimp only [absChildOutShrInputs]; rw [hremShr_pipe]
    irevert Hch Hch_shr; rw [hch_ext, hch_shr_ext]; iintro ⟨Hrem_c, _⟩ ⟨HremShr_c, _⟩
    have hq_raw : shrTokBag (GF := GF) γt L' S' (shrFoldNested shrs_r) ls_in ⊢
        rawShrTokBag γt tok_shrs := by
      rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    imod Hfun_conc $$ %mainIns %Φ_panic %Ψ %hlen_ins' Hwp Hmut Hpmut_c Hrem_c HremShr_c
      [Hqraw Hsym_ret] Hcp_in with ⟨%outVals, %hlen_out, HΨ, Hbm_c, Hpm_c, Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    have hlen_src : srcTys.length = borrowsOut.length + projMutOut.length := by
      rw [hsrcTys, List.length_append, List.length_map, List.length_map]
    have hself : flattenDataValsToTys srcTys (A.allOutSlotData.map Prod.snd) outVals = outVals := by
      rw [← hst_eq]; exact flattenDataValsToTys_self srcTys outVals (hlen_out.trans hlen_src.symm)
    have hψ_rw : iprop(Ψ outVals) ⊢
        iprop(Ψ (flattenDataValsToTys srcTys (A.allOutSlotData.map Prod.snd) outVals)) := by
      rw [hself]
    ihave HΨ' := hψ_rw $$ HΨ
    have hres_emp := wrap_to_ownAbsEntry_res_emp (ctx' := ctx') (A := A) (loansIn := loansIn)
      (mainIns := mainIns) hloans_nn' hlen_loans (by omega)
    icases wrap_to_ownAbsEntry_mut_outputs (γt := γt) (L' := L') (S_sym' := S_sym') (ctx' := ctx')
        (r := r) (A := A) hbms_eq hsrcTys hallOut_tys hlen_allOut hlen_bms_dir hlen_bms hbor_fa
        hbor_nn hpm_out_eq hno_mix_in hfm_conc hfm_sym hpm_nest hpm_out' hlen_out $$ [Hbm_c Hpm_c] with
      ⟨%mainOuts, ⟨%hmain_eq, %hlen_mainOuts⟩, Hbm_out, Hpm_out⟩
    · iframe Hbm_c Hpm_c
    irevert HΨ'; rw [hmain_eq]; iintro HΨ'
    iexists mainOuts, ls_out
    isplitl []
    · ipureintro; exact ⟨by rw [hlen_mainOuts, hchild_main_nil, List.length_nil, Nat.add_zero], hls_out⟩
    iframe HΨ'
    have htk_allOut : mainOuts.take A.allOutSlotData.length = mainOuts :=
      List.take_of_length_le (Nat.le_of_eq hlen_mainOuts)
    have hdp_allOut : mainOuts.drop A.allOutSlotData.length = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq hlen_mainOuts)
    have htk_outSlots : mainOuts.take A.numOutSlots = mainOuts := by
      apply List.take_of_length_le; rw [hlen_mainOuts, hlen_allOut, hlen_outSlots]; exact Nat.le_refl _
    have hdp_outSlots : mainOuts.drop A.numOutSlots = [] := by
      apply List.drop_eq_nil_of_le; rw [hlen_mainOuts, hlen_allOut, hlen_outSlots]; exact Nat.le_refl _
    have hpend_out_emp : absPendingProjOutputs (GF := GF) γt M ctx'
        ([] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip mainIns) A.projs
        (mainOuts.drop A.numOutSlots) = iprop(emp) := by
      rw [hdp_outSlots]
      exact (absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx')
        (inTable := [] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip mainIns) hno_pend_all).2.2.2.2.1
    rw [htk_allOut, hdp_allOut, hpend_out_emp, hres_emp, hcons_main_nil, htk_outSlots]
    isplitl [Hbm_out]; · iexact Hbm_out
    isplitl [Hpm_out]; · iexact Hpm_out
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · dsimp only [absChildOutOutputs]; ipureintro; trivial
    isplitl []; · dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    isplitl [Hshr_bag]; · iexact Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    isplitl []
    · exact BI.Affine.affine
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

private theorem wrap_to_ownAbsEntry_core_false
    {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_post : SemEnv Eff}
    {ctx' : NestedResCtx GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {id_pipe : AbsId}
    {A : RegionAbs} {ps_dir ps_nest : List Val}
    {projs_in : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val)}
    {shrs_r inShrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_rets tok_shrs tok_symIn tok_args tok_inShrs tok_symOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {srcTys : List DataTy} {b_main : BackClosure Eff} {pureShr : Bool}
    (hwaits : A.waitsOn = [id_pipe])
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hback_f : ρ_post.getBack A.absId =
      some (wrapNestedMainBack srcTys (A.allOutSlotData.map Prod.snd) b_main))
    (hsrcTys : srcTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1))
    (hrem_pipe : ∀ v, ctx'.remAbs id_pipe A.absId v = remAbs r v)
    (hremShr_pipe : ctx'.remAbsShr id_pipe A.absId = remAbsShr r)
    (hcons_main_nil : ctx'.consumers A.absId = [])
    (hchild_main_nil : ctx'.childTys A.absId = [])
    (hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hloans_nn' : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hbms_eq : regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys)
    (hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn)
    (hlen_loans : A.numLoansMut = loansIn.length)
    (hlen_projLoans : A.projLoansData.length = projMutIn.length)
    (hlen_inSlots : A.numInSlots = loansIn.length + projMutIn.length)
    (hlen_pendIn : A.pendingProjLoansData.length = 0)
    (hlen_allIn : (A.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length)
    (hlen_bms_dir : borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length)
    (hlen_bms : A.numBorrowsMut = borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length)
    (hallOut_tys : A.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hlen_allOut : A.allOutSlotData.length =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length)
    (hlen_outSlots : A.numOutSlots =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (projs_in.filterMap AbsProj.projBorrowsSlotData?).length)
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false)
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hfm_conc : TyFlattenTargetMatchList r (projMutOut_nestConc.map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hfm_sym : TyFlattenTargetMatchList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
        concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L' ctx'
            (ps_nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (hpm_in' : ∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hpm_out' : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' A.projs
            (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
        rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn)
    (hps_out' : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' A.projs)
    (hp_sout_emp : absPendingProjShrOutputs (GF := GF) γt M ctx' A.projs = iprop(emp))
    (hqreq_dom : ∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hfout_dom : ∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hshrs_perm : tok_rets.Perm (tok_shrs ++ tok_symIn))
    (hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut))
    (hmap_shrs : shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs)
    (hmap_inShrs : inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs)
    (hS_shrs_f : ∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hS_in_f : ∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) :
    TriplesAddrAgree L' S' (NestedShrTriple A.vals) ∗
      ConcreteAbsInterpMainNestedG (GF := GF) γt M remAbs remAbsShr r
        loansIn projMutIn projShrIn (ctx'.edgeChildTys id_pipe A.absId).length
        borrowsOut projMutOut projShrOut
        tok_rets tok_args b_main pureShr ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ_post ctx'
        (shrFoldNested shrs_r) (shrFoldNested inShrs_r) A [] [] := by
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨Htriples, Hconc⟩
  isplitl [Htriples]; · iexact Htriples
  irevert Hconc; dsimp only [ConcreteAbsInterpMainNestedG]; iintro Hconc
  iexists (wrapNestedMainBack srcTys (A.allOutSlotData.map Prod.snd) b_main),
    [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback_f, hqreq_dom, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · exact BI.Affine.affine
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · ipureintro; exact hfout_dom
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure_conc
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr Hraw _ Hpsi _ Hch_shr _
    have hch_shr_ext : absChildOutShrInputs ctx' A.absId A.waitsOn =
        iprop(remAbsShr r ∗ emp) := by
      rw [hwaits]; dsimp only [absChildOutShrInputs]; rw [hremShr_pipe]
    irevert Hch_shr; rw [hch_shr_ext]; iintro ⟨HremShr_c, _⟩
    have hq_raw : shrTokBag (GF := GF) γt L' S' (shrFoldNested shrs_r) ls_in ⊢
        rawShrTokBag γt tok_shrs := by
      rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    imod Hpure_conc $$ %(hpure hp.1 hp.2) [Hqraw Hsym_ret] Hcp_in HremShr_c with ⟨Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    isplitl []
    · rw [hp_sout_emp]; ipureintro; trivial
    isplitl []
    · rw [hcons_main_nil]; dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun_conc
    iintro %mainIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_ins, %hnd_in, %hcov_in⟩
      Hwp Hmut Hpmut _ Hch Hch_shr _ _ _ _ Hshr _ _ Hpsi
    have hlen_ins' : mainIns.length = (loansIn.length + projMutIn.length) + (ctx'.edgeChildTys id_pipe A.absId).length := by
      rw [← hlen_allIn]; exact hlen_ins
    have hloans_take : mainIns.take A.numLoansMut = mainIns.take loansIn.length := by rw [hlen_loans]
    have hpm_drop : (mainIns.drop A.numLoansMut).take A.projLoansData.length =
        (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length := by
      rw [hlen_loans, hlen_projLoans, List.drop_take]; congr 1; omega
    have hpm_len : ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length).length =
        projMutIn.length := by
      rw [List.length_drop, List.length_take]; omega
    have hch_drop : mainIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
        mainIns.drop (loansIn.length + projMutIn.length) := by
      rw [hlen_inSlots, hlen_pendIn, Nat.add_zero]
    irevert Hmut Hpmut Hch
    rw [hloans_take, hpm_drop, hch_drop]
    iintro Hmut Hpmut Hch
    icases (absMutLoanInputsNested_of_non_nested hloans_nn') $$ Hmut with ⟨%rfl, Hmut⟩
    irevert Hmut; rw [absMutLoanInputs_map_loans hfa_loans]; iintro Hmut
    ihave Hpmut_c := hpm_in' ((mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length)
      hpm_len $$ Hpmut
    have hch_ext : absChildOutInputs ctx' A.absId A.waitsOn (mainIns.drop (loansIn.length + projMutIn.length)) =
        iprop(remAbs r (mainIns.drop (loansIn.length + projMutIn.length)) ∗ emp) := by
      have hlen_dp : (mainIns.drop (loansIn.length + projMutIn.length)).length = (ctx'.edgeChildTys id_pipe A.absId).length := by
        rw [List.length_drop, hlen_ins']; omega
      rw [hwaits]; dsimp only [absChildOutInputs]
      rw [ite_eq_left (Nat.le_of_eq hlen_dp.symm), hrem_pipe, List.take_of_length_le (Nat.le_of_eq hlen_dp),
        List.drop_eq_nil_of_le (Nat.le_of_eq hlen_dp)]; rfl
    have hch_shr_ext : absChildOutShrInputs ctx' A.absId A.waitsOn =
        iprop(remAbsShr r ∗ emp) := by
      rw [hwaits]; dsimp only [absChildOutShrInputs]; rw [hremShr_pipe]
    irevert Hch Hch_shr; rw [hch_ext, hch_shr_ext]; iintro ⟨Hrem_c, _⟩ ⟨HremShr_c, _⟩
    have hq_raw : shrTokBag (GF := GF) γt L' S' (shrFoldNested shrs_r) ls_in ⊢
        rawShrTokBag γt tok_shrs := by
      rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
    ihave Hqraw := hq_raw $$ Hshr
    icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
    irevert Hwp
    dsimp only [wrapNestedMainBack, LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_bind_eq]
    iintro Hwp
    imod Hfun_conc $$ %mainIns %Φ_panic
      %(fun outVals => LeanDev.ITree.Iris.wpMWith M Φ_panic
        (.ret (flattenDataValsToTys srcTys (A.allOutSlotData.map Prod.snd) outVals)) Ψ)
      %hlen_ins' Hwp Hmut Hpmut_c Hrem_c HremShr_c [Hqraw Hsym_ret] Hcp_in with
      ⟨%outVals, %hlen_out, HΨ_ret, Hbm_c, Hpm_c, Hshr_out, Hcp_out⟩
    · iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
      iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
      iframe Hqraw Hsym_ret
    irevert HΨ_ret; dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_ret]; iintro HΨ_ret
    imod HΨ_ret
    icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
    irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
    imodintro
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
      ⟨%ls_out, %hls_out, Hshr_bag⟩
    have hres_emp := wrap_to_ownAbsEntry_res_emp (ctx' := ctx') (A := A) (loansIn := loansIn)
      (mainIns := mainIns) hloans_nn' hlen_loans (by omega)
    icases wrap_to_ownAbsEntry_mut_outputs (γt := γt) (L' := L') (S_sym' := S_sym') (ctx' := ctx')
        (r := r) (A := A) hbms_eq hsrcTys hallOut_tys hlen_allOut hlen_bms_dir hlen_bms hbor_fa
        hbor_nn hpm_out_eq hno_mix_in hfm_conc hfm_sym hpm_nest hpm_out' hlen_out $$ [Hbm_c Hpm_c] with
      ⟨%mainOuts, ⟨%hmain_eq, %hlen_mainOuts⟩, Hbm_out, Hpm_out⟩
    · iframe Hbm_c Hpm_c
    irevert HΨ_ret; rw [hmain_eq]; iintro HΨ_ret
    iexists mainOuts, ls_out
    isplitl []
    · ipureintro; exact ⟨by rw [hlen_mainOuts, hchild_main_nil, List.length_nil, Nat.add_zero], hls_out⟩
    iframe HΨ_ret
    have htk_allOut : mainOuts.take A.allOutSlotData.length = mainOuts :=
      List.take_of_length_le (Nat.le_of_eq hlen_mainOuts)
    have hdp_allOut : mainOuts.drop A.allOutSlotData.length = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq hlen_mainOuts)
    have htk_outSlots : mainOuts.take A.numOutSlots = mainOuts := by
      apply List.take_of_length_le; rw [hlen_mainOuts, hlen_allOut, hlen_outSlots]; exact Nat.le_refl _
    have hdp_outSlots : mainOuts.drop A.numOutSlots = [] := by
      apply List.drop_eq_nil_of_le; rw [hlen_mainOuts, hlen_allOut, hlen_outSlots]; exact Nat.le_refl _
    have hpend_out_emp : absPendingProjOutputs (GF := GF) γt M ctx'
        ([] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip mainIns) A.projs
        (mainOuts.drop A.numOutSlots) = iprop(emp) := by
      rw [hdp_outSlots]
      exact (absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx')
        (inTable := [] ++ (RegionAbs.allInSlotData ctx'.edgeChildTys A).zip mainIns) hno_pend_all).2.2.2.2.1
    rw [htk_allOut, hdp_allOut, hpend_out_emp, hres_emp, hcons_main_nil, htk_outSlots]
    isplitl [Hbm_out]; · iexact Hbm_out
    isplitl [Hpm_out]; · iexact Hpm_out
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · dsimp only [absChildOutOutputs]; ipureintro; trivial
    isplitl []; · dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    isplitl [Hshr_bag]; · iexact Hshr_bag
    isplitl [Hsym_tok Hcp_out]
    · iapply hps_out'; iframe Hsym_tok Hcp_out
    isplitl []
    · exact BI.Affine.affine
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

structure WrapMainPureHyp {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    (L' : Loan → LLBC.Loan) (S' : ShrCtx) (ρ_post : SemEnv Eff) (ctx' : NestedResCtx GF)
    (r : RegionVar) (id_pipe : AbsId) (A : RegionAbs)
    (a_out_vals ps_dir ps_nest : List Val) (projs_in projs_out : List AbsProj)
    (loansIn : List (LLBC.Loan × Ty)) (projMutIn : List (Ty × LLBC.Val))
    (borrowsOut : List (LLBC.Loan × Ty)) (projMutOut : List (Ty × LLBC.Val))
    (projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val))
    (shrRets_l shrArgs_l : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeafN) (shrs : List RetShrLeafN) (symBs : List RetSymBLeafN)
    (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
    (symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (srcTys : List DataTy) (b_main : BackClosure Eff) (pureShr : Bool) : Prop where
  habs_eq : A.vals = (ps_dir ++ ps_nest) ++ a_out_vals
  hprojs_eq : A.projs = projs_in ++ projs_out
  hwaits : A.waitsOn = [id_pipe]
  hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true
  hback : ρ_post.getBack A.absId = some
    (let tgtTys := A.allOutSlotData.map Prod.snd
     if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main)
  hsrcTys : srcTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
    projMutOut.map (fun q => giveBackDataTy [r] q.1)
  hchild_main_nil : ctx'.childTys A.absId = []
  hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false
  hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false
  hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false
  hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl
  hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl
  hin_loans_nil : ∀ v ∈ ps_dir ++ ps_nest, activeLoanMutTys v = []
  hout_bms_nil : ∀ v ∈ a_out_vals, activeBorrowMutTys v = []
  hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (ps_dir.flatMap activeBorrowMutTys)
  hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false
  hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym)
  hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = []
  hfm_conc : TyFlattenTargetMatchList r (projMutOut_nestConc.map Prod.fst)
      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2)
  hfm_sym : TyFlattenTargetMatchList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
      ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)
  hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length
  hshrs_perm : (shrTokAt r shrRets_l).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
        shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets))
  hall_shrs_perm : (shrTokAt r shrArgs_l).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs)
  hS_shrs : ∀ e ∈ shrs, e.ρ = r → ∃ hv, S' e.ℓ_out = some (e.u_pl, hv)
  hS_in : ∀ x ∈ inShrs, x.1 = r → ∃ hv, S' x.2.1 = some (x.2.2.2, hv)
  hshrs_mem : ∀ e ∈ shrs, e.ρ = r → A.containsLoanShr e.ℓ_out = Bool.true
  hin_bsr : ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsTopBorrowShrRes ℓ) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ
  hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false

structure WrapMainIrisHyp {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L' : Loan → LLBC.Loan) (S_sym' : SymCtx) (ctx' : NestedResCtx GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (r : RegionVar) (id_pipe : AbsId) (A : RegionAbs)
    (ps_nest : List Val) (projs_in projs_out : List AbsProj)
    (projMutIn projShrIn projShrOut : List (Ty × LLBC.Val))
    (projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val))
    (symBs : List RetSymBLeafN) (symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) : Prop where
  hrem_pipe : ∀ v, ctx'.remAbs id_pipe A.absId v = remAbs r v
  hremShr_pipe : ctx'.remAbsShr id_pipe A.absId = remAbsShr r
  hcons_main_nil : ctx'.consumers A.absId = []
  hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L' ctx'
          (ps_nest.flatMap activeBorrowMutTys)
          (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
            ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)
  hpm_in : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut (GF := GF) γt r projMutIn hvs
  hpm_out : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs (GF := GF) γt S_sym' projs_in
          (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
            ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)
  hps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr (GF := GF) γt r projShrIn
  hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr (GF := GF) γt r projShrOut ⊢
      absProjShrOutputs (GF := GF) γt S_sym' projs_in

theorem concreteAbsInterpMainNestedG_wrap_to_ownAbsEntry
    {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_post : SemEnv Eff}
    {ctx' : NestedResCtx GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {id_pipe : AbsId}
    {A : RegionAbs} {a_out_vals ps_dir ps_nest : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val)}
    {shrRets_l shrArgs_l : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {srcTys : List DataTy} {b_main : BackClosure Eff} {pureShr : Bool}
    (hp : WrapMainPureHyp L' S' ρ_post ctx' r id_pipe A a_out_vals ps_dir ps_nest projs_in projs_out
      loansIn projMutIn borrowsOut projMutOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym
      shrRets_l shrArgs_l muts shrs symBs inShrs symShrs srcTys b_main pureShr)
    (hi : WrapMainIrisHyp γt L' S_sym' ctx' remAbs remAbsShr r id_pipe A ps_nest projs_in projs_out
      projMutIn projShrIn projShrOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym
      symBs symShrs) :
    TriplesAddrAgree L' S' (NestedShrTriple A.vals) ∗
      ConcreteAbsInterpMainNestedG (GF := GF) γt M remAbs remAbsShr r
        loansIn projMutIn projShrIn (ctx'.edgeChildTys id_pipe A.absId).length
        borrowsOut projMutOut projShrOut
        (shrTokAt r shrRets_l) (shrTokAt r shrArgs_l) b_main pureShr ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ_post ctx'
        (shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
        (shrFoldNested (inShrs.filter (fun x => x.1 == r)))
        A [] [] := by
  obtain ⟨hno_pend_all, hloans_nn', hbms_eq, hfa_loans, hlen_loans, hlen_projLoans,
    hlen_inSlots, hlen_pendIn, hlen_allIn, hlen_bms_dir, hlen_bms, _,
    _, hallOut_tys, hlen_allOut, hlen_outSlots⟩ :=
    wrap_to_ownAbsEntry_lens (γt := γt) (M := M) (L' := L') (ctx' := ctx') hp.habs_eq hp.hprojs_eq
      hp.hwaits hp.hno_pl_in hp.hno_pb_out hp.hloans_in hp.hloans_nn hp.hmut_out hp.hmut_L
      hp.hin_loans_nil hp.hout_bms_nil hp.hbor_fa hp.hpm_in_len
  obtain ⟨hqreq_dom, hfout_dom, hmap_shrs, hmap_inShrs, hS_shrs_f, hS_in_f⟩ :=
    wrap_to_ownAbsEntry_shr_facts (L' := L') (S' := S') (r := r) hp.habs_eq hp.hshr_L hp.hS_shrs
      hp.hS_in hp.hshrs_mem hp.hin_bsr hp.hout_no_bsr
  obtain ⟨_, _, _, _, _, hp_sout_emp⟩ :=
    absPendingProj_of_noPending (GF := GF) (γt := γt) (M := M) (ctx := ctx') (inTable := []) hno_pend_all
  obtain ⟨hpm_in', hpm_out', hps_in', hps_out'⟩ :=
    wrap_to_ownAbsEntry_proj_lifts (γt := γt) (S_sym' := S_sym') (r := r) (A := A)
      hp.hprojs_eq hp.hno_pl_in hp.hno_pb_out hp.hfm_sym hi.hpm_in hi.hpm_out hi.hps_in hi.hps_out
  have hshrs_perm := hp.hshrs_perm
  have hall_shrs_perm := hp.hall_shrs_perm
  generalize ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) = shrs_r at hqreq_dom hmap_shrs hS_shrs_f ⊢
  generalize (inShrs.filter (fun x => x.1 == r)) = inShrs_r at hfout_dom hmap_inShrs hS_in_f ⊢
  generalize (shrTokAt r shrRets_l) = tok_rets at hshrs_perm ⊢
  generalize (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) = tok_shrs at hshrs_perm hmap_shrs
  generalize (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) = tok_symIn at hps_in' hshrs_perm
  generalize (shrTokAt r shrArgs_l) = tok_args at hall_shrs_perm ⊢
  generalize (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2))) = tok_inShrs at hall_shrs_perm hmap_inShrs
  generalize (shrTokAt r symShrs) = tok_symOut at hps_out' hall_shrs_perm
  by_cases hst : (srcTys == A.allOutSlotData.map Prod.snd) = Bool.true
  · have hback_t : ρ_post.getBack A.absId = some b_main := by
      have hback := hp.hback
      dsimp only at hback
      rw [ite_eq_left hst] at hback
      exact hback
    exact wrap_to_ownAbsEntry_core_true (beq_iff_eq.mp hst) hp.hwaits hp.hpure hback_t hp.hsrcTys
      hi.hrem_pipe hi.hremShr_pipe hi.hcons_main_nil hp.hchild_main_nil hno_pend_all hloans_nn' hbms_eq hfa_loans hlen_loans
      hlen_projLoans hlen_inSlots hlen_pendIn hlen_allIn hlen_bms_dir hlen_bms hallOut_tys
      hlen_allOut hlen_outSlots hp.hbor_fa hp.hbor_nn hp.hpm_out_eq hp.hno_mix_in hp.hfm_conc hp.hfm_sym
      hi.hpm_nest hpm_in' hpm_out' hps_in' hps_out' hp_sout_emp hqreq_dom hfout_dom hshrs_perm
      hall_shrs_perm hmap_shrs hmap_inShrs hS_shrs_f hS_in_f
  · have hback_f : ρ_post.getBack A.absId =
        some (wrapNestedMainBack srcTys (A.allOutSlotData.map Prod.snd) b_main) := by
      have hback := hp.hback
      dsimp only at hback
      rw [ite_eq_right hst] at hback
      exact hback
    exact wrap_to_ownAbsEntry_core_false hp.hwaits hp.hpure hback_f hp.hsrcTys
      hi.hrem_pipe hi.hremShr_pipe hi.hcons_main_nil hp.hchild_main_nil hno_pend_all hloans_nn' hbms_eq hfa_loans hlen_loans
      hlen_projLoans hlen_inSlots hlen_pendIn hlen_allIn hlen_bms_dir hlen_bms hallOut_tys
      hlen_allOut hlen_outSlots hp.hbor_fa hp.hbor_nn hp.hpm_out_eq hp.hno_mix_in hp.hfm_conc hp.hfm_sym
      hi.hpm_nest hpm_in' hpm_out' hps_in' hps_out' hp_sout_emp hqreq_dom hfout_dom hshrs_perm
      hall_shrs_perm hmap_shrs hmap_inShrs hS_shrs_f hS_in_f

theorem valShrTriples_mkSym_false (σ : SymId) (τ : Ty) (ℓs : Loan) (p : LLBC.ValHole) (ℓ : Loan) :
    ¬ valShrTriples (Val.mkSym σ τ) ℓs p ℓ := by
  dsimp only [Val.mkSym]
  cases τ.hasBorrows <;> simp [valShrTriples]

theorem projInput_vals_no_loanMut_no_shr {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      (∀ w ∈ vals, activeLoanMutTys w = [] ∧ ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
      (∀ p ∈ projs, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false) := by
  intro v τ vals projs hpi
  induction hpi with
  | ignore => simp
  | pair _ _ ih0 ih1 =>
    refine ⟨fun w hw => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hw with h | h
      · exact ih0.1 w h
      · exact ih1.1 w h
    · rcases List.mem_append.mp hp with h | h
      · exact ih0.2 p h
      · exact ih1.2 p h
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | shared _ | «mut» _ =>
    simp [activeLoanMutTys, valShrTriples, AbsProj.isProjLoans, AbsProj.isPending,
      AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | sharedOpaque _ _ _ _ _ =>
    refine ⟨fun w hw => ?_, fun p hp => by cases hp⟩
    split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
    subst hw; simp [activeLoanMutTys, valShrTriples]
  | sharedNested _ _ _ _ _ ih =>
    refine ⟨fun w hw => ?_, fun p hp => ih.2 p hp⟩
    rcases List.mem_append.mp hw with hw | hw
    · split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
      subst hw; simp [activeLoanMutTys, valShrTriples]
    · exact ih.1 w hw
  | symProj _ _ _ _ _ =>
    simp [AbsProj.isProjLoans, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]

theorem projInputNested_vals_projs_wf {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      (∀ w ∈ dir ++ nest, activeLoanMutTys w = [] ∧ ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
      (∀ p ∈ projs, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false) := by
  intro allowAny v τ dir nest projs pipe hpi
  induction hpi with
  | base h =>
    have hb := projInput_vals_no_loanMut_no_shr h
    simpa [List.append_nil] using hb
  | pair _ _ ih0 ih1 =>
    refine ⟨fun w hw => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hw with h | h
      · rcases List.mem_append.mp h with h0 | h1
        · exact ih0.1 w (List.mem_append_left _ h0)
        · exact ih1.1 w (List.mem_append_left _ h1)
      · rcases List.mem_append.mp h with h0 | h1
        · exact ih0.1 w (List.mem_append_right _ h0)
        · exact ih1.1 w (List.mem_append_right _ h1)
    · rcases List.mem_append.mp hp with h | h
      · exact ih0.2 p h
      · exact ih1.2 p h
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    refine ⟨fun w hw => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hw with h | h
      · split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h
        subst h; exact ⟨rfl, fun _ _ _ ht => by simp [valShrTriples] at ht⟩
      · split at h
        · cases h
        · exact ih.1 w h
    · split at hp
      · cases hp
      · exact ih.2 p hp
  | symProjInner _ _ _ _ =>
    simp [AbsProj.isProjLoans, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]

theorem projInputsNested_vals_projs_wf {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (∀ w ∈ dir ++ nest, activeLoanMutTys w = [] ∧ ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
      (∀ p ∈ projs, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false) := by
  intro vs τs dir nest projs pipe hpis
  induction hpis with
  | nil => simp
  | cons hh _ ih =>
    have h0 := projInputNested_vals_projs_wf hh
    refine ⟨fun w hw => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hw with h | h
      · rcases List.mem_append.mp h with h1 | h2
        · exact h0.1 w (List.mem_append_left _ h1)
        · exact ih.1 w (List.mem_append_left _ h2)
      · rcases List.mem_append.mp h with h1 | h2
        · exact h0.1 w (List.mem_append_right _ h1)
        · exact ih.1 w (List.mem_append_right _ h2)
    · rcases List.mem_append.mp hp with h | h
      · exact h0.2 p h
      · exact ih.2 p h

theorem val_containsTopBorrowShrRes_eq_containsBorrowShrRes_of_noLoanShr
    {v : Val} (hno : ∀ ℓ', v.containsLoanShr ℓ' = Bool.false) (ℓ : Loan) :
    v.containsTopBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes]
  | loanShr ℓ' v _ =>
    have hc := hno ℓ'
    simp [Val.containsLoanShr] at hc
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    exact ih hno
  | pair v₀ v₁ ih₀ ih₁ =>
    have h0 : ∀ ℓ', v₀.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have hc := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at hc; exact hc.1
    have h1 : ∀ ℓ', v₁.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have hc := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at hc; exact hc.2
    simp [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes, ih₀ h0, ih₁ h1]

theorem projInput_vals_no_loanShr {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      ∀ w ∈ vals, ∀ ℓ', w.containsLoanShr ℓ' = Bool.false := by
  intro v τ vals projs hpi
  induction hpi with
  | ignore | symProj _ _ _ _ _ => simp
  | pair _ _ ih0 ih1 =>
    intro w hw ℓ'
    rcases List.mem_append.mp hw with h | h
    · exact ih0 w h ℓ'
    · exact ih1 w h ℓ'
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | shared _ | «mut» _ => simp [Val.containsLoanShr]
  | sharedOpaque _ _ _ _ _ =>
    intro w hw ℓ'
    split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
    subst hw; simp [Val.containsLoanShr]
  | sharedNested _ _ _ _ _ ih =>
    intro w hw ℓ'
    rcases List.mem_append.mp hw with hw | hw
    · split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
      subst hw; simp [Val.containsLoanShr]
    · exact ih w hw ℓ'

theorem projInputNested_vals_no_loanShr {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      ∀ w ∈ dir ++ nest, ∀ ℓ', w.containsLoanShr ℓ' = Bool.false := by
  intro allowAny v τ dir nest projs pipe hpi
  induction hpi with
  | base h =>
    simpa [List.append_nil] using projInput_vals_no_loanShr h
  | pair _ _ ih0 ih1 =>
    intro w hw ℓ'
    rcases List.mem_append.mp hw with h | h
    · rcases List.mem_append.mp h with h0 | h1
      · exact ih0 w (List.mem_append_left _ h0) ℓ'
      · exact ih1 w (List.mem_append_left _ h1) ℓ'
    · rcases List.mem_append.mp h with h0 | h1
      · exact ih0 w (List.mem_append_right _ h0) ℓ'
      · exact ih1 w (List.mem_append_right _ h1) ℓ'
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro w hw ℓ'
    rcases List.mem_append.mp hw with h | h
    · split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h
      subst h; simp [Val.containsLoanShr]
    · split at h
      · cases h
      · exact ih w h ℓ'
  | symProjInner _ _ _ _ => simp

theorem projInputsNested_vals_no_loanShr {Ω : LLBCSharp.State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      ∀ w ∈ dir ++ nest, ∀ ℓ', w.containsLoanShr ℓ' = Bool.false := by
  intro vs τs dir nest projs pipe hpis
  induction hpis with
  | nil => simp
  | cons hh _ ih =>
    have h0 := projInputNested_vals_no_loanShr hh
    intro w hw ℓ'
    rcases List.mem_append.mp hw with h | h
    · rcases List.mem_append.mp h with h1 | h2
      · exact h0 w (List.mem_append_left _ h1) ℓ'
      · exact ih w (List.mem_append_left _ h2) ℓ'
    · rcases List.mem_append.mp h with h1 | h2
      · exact h0 w (List.mem_append_right _ h1) ℓ'
      · exact ih w (List.mem_append_right _ h2) ℓ'

private theorem list_eq_nil_of_eraseDups_eq_nil {α : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} (h : xs.eraseDups = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hm : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hm; cases hm

theorem list_nodup_filter {α : Type _} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    by_cases hx : p x = Bool.true
    · simp only [List.filter_cons, hx, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, list_nodup_filter p h.2⟩
    · have hxf : p x = Bool.false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte]
      exact list_nodup_filter p h.2

private theorem list_nodup_reverse {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    exact ⟨list_nodup_reverse h.2, by simp, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq; rw [List.mem_reverse] at ha; exact h.1 ha⟩

theorem list_nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  dsimp only [List.eraseDups]
  suffices hgen : ∀ (ys bs : List α), bs.Nodup → (List.eraseDupsBy.loop (· == ·) ys bs).Nodup from
    hgen xs [] .nil
  intro ys
  induction ys with
  | nil =>
    intro bs hb
    simpa [List.eraseDupsBy.loop] using list_nodup_reverse hb
  | cons a ys ih =>
    intro bs hb
    dsimp only [List.eraseDupsBy.loop]
    by_cases hmem : bs.any (a == ·) = Bool.true
    · simp [hmem, ih bs hb]
    · have hf : bs.any (a == ·) = Bool.false := Bool.eq_false_iff.mpr hmem
      simp only [hf]
      exact ih (a :: bs) (List.nodup_cons.mpr ⟨fun ha => hmem (List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩), hb⟩)

theorem collectNestedOuterRegions_empty_of_not_inner {r : RegionVar} {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hr : r ∈ regions) (hnot : (nestedInnerRegionsOf regions paramTys retTy).contains r = Bool.false) :
    (∀ τ ∈ paramTys, τ.collectNestedOuterRegions r = []) ∧ retTy.collectNestedOuterRegions r = [] := by
  have hni : isNestedInnerRegion (paramTys.map (fun τ => ("", τ))) retTy r = Bool.false :=
    Bool.eq_false_iff.mpr fun ht => by
      have hmem : r ∈ nestedInnerRegionsOf regions paramTys retTy := List.mem_filter.mpr ⟨hr, ht⟩
      rw [List.contains_iff_mem.mpr hmem] at hnot; cases hnot
  simp only [isNestedInnerRegion, Bool.not_eq_false', List.isEmpty_iff] at hni
  dsimp only [outerRegionsOfInner] at hni
  have happ := list_eq_nil_of_eraseDups_eq_nil hni
  rcases List.append_eq_nil_iff.mp happ with ⟨hp, hret⟩
  refine ⟨fun τ hτ => ?_, hret⟩
  rw [List.flatMap_eq_nil_iff] at hp
  exact hp ("", τ) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)

theorem llbcNestedSlots_empty_of_collectNestedOuter_empty {r : RegionVar} :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      τ.collectNestedOuterRegions r = [] →
      τ.hasSelfNestedMut = Bool.false →
      τ.nestedMutInnerDataTysAt r = [] ∧
        llbcNestedParamMutSlotsAt r τ v_llbc = [] ∧
        llbcNestedAdtShrSlotsAt r τ v_llbc = [] := by
  intro τ v_llbc hc hs
  induction τ generalizing v_llbc with
  | bool | int | unit | rawPtr _ | adt _ =>
    cases v_llbc <;> simp [Ty.nestedMutInnerDataTysAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt]
  | sum τ₀ τ₁ _ _ =>
    cases v_llbc <;> simp [Ty.nestedMutInnerDataTysAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt]
  | ref _ _ | unsafeCell _ =>
    cases v_llbc <;> simp [Ty.nestedMutInnerDataTysAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt]
  | pair τ₀ τ₁ ih0 ih1 =>
    simp only [Ty.collectNestedOuterRegions] at hc
    have h01 := list_eq_nil_of_eraseDups_eq_nil hc
    rcases List.append_eq_nil_iff.mp h01 with ⟨hc0, hc1⟩
    simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hs
    cases v_llbc with
    | pair v₀ v₁ =>
      obtain ⟨a0, b0, c0⟩ := ih0 v₀ hc0 hs.1
      obtain ⟨a1, b1, c1⟩ := ih1 v₁ hc1 hs.2
      simp [Ty.nestedMutInnerDataTysAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt,
        a0, a1, b0, b1, c0, c1]
    | _ =>
      obtain ⟨a0, _, _⟩ := ih0 (.lit .unit) hc0 hs.1
      obtain ⟨a1, _, _⟩ := ih1 (.lit .unit) hc1 hs.2
      simp [Ty.nestedMutInnerDataTysAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt, a0, a1]
  | refMut ρ' τ_in _ =>
    dsimp only [Ty.collectNestedOuterRegions] at hc
    dsimp only [Ty.hasSelfNestedMut] at hs
    have hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
      Bool.eq_false_iff.mpr fun ht => by
        simp only [ht, ↓reduceIte] at hc
        have : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions r).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
        rw [hc] at this; cases this
    cases v_llbc <;>
      simp [Ty.nestedMutInnerDataTysAt, llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt, hcond]

end NestedCallBridge

end LeanDev.LLBCSharp.IrisWP
