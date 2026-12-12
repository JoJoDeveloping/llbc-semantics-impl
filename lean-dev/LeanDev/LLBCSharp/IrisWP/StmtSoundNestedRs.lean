import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedExec

/-!
# Stage 1b Nested Call Postcondition Assembly (`StmtSoundNestedRs`)

Assembles `funSpecPostNested_rs_to_ownAbsList` over `buildNestedAbsPrefix` and `OwnAbsListNested`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section NestedAbsAssembly

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isStatic_false_of_singleton_ne {A : RegionAbs} {r : RegionVar}
    (hreg : A.regions = [r]) (hne : r ≠ staticRegion) : A.isStatic = Bool.false := by
  cases hs : A.isStatic with
  | false => rfl
  | true =>
    have heq := ((RegionAbs.isStatic_iff A).mp hs).symm.trans hreg
    exact False.elim (hne (List.cons.inj heq).1.symm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem emp_to_extraShrEval :
    ∀ {xs : List (AbsId × IProp GF)}, (∀ p ∈ xs, p.2 = iprop(emp)) →
      (emp : IProp GF) ⊢ extraShrEval xs
  | [], _ => by dsimp only [extraShrEval, List.foldr_nil]; exact BI.entails_refl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have hrec := emp_to_extraShrEval fun q hq => h q (List.mem_cons_of_mem _ hq)
    change (emp : IProp GF) ⊢ iprop(p.2 ∗ extraShrEval ps)
    iintro Hemp
    isplitl []
    · rw [hp]; ipureintro; trivial
    · iapply hrec; iexact Hemp

theorem OwnAbsEntryNested.of_emp_extraShr {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hso : ∀ p ∈ extraShrOuts, p.2 = iprop(emp))
    (hns : A.isStatic = Bool.false) :
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn [] [] ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hpw, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact hpw
  iframe Hraw Hpsh Hpmh Hres
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn
    ihave Hnil_in : extraShrEval (GF := GF) [] $$ [HexShrIn]
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s Hnil_in with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpso Hpend_so Hch_so
    iapply (emp_to_extraShrEval hso); ipureintro; trivial
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hin
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi
    ihave Hnil_in : extraShrEval (GF := GF) [] $$ [HexShrIn]
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hin
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres0 HexIn Hnil_in Hshr Hraw0 Hpsh0 Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hch_out, Hch_so, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out; isplitl []; · ipureintro; exact hout
    iframe HΨ Hkp Hpout Hpend_out HresLoan Hch_out Hch_so Hshr_out Hpso Hextra
    iapply (emp_to_extraShrEval hso); ipureintro; trivial

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_mono_symCtx {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx}
    (hS : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym ps hvs ⊢ absProjMutOutputs (GF := GF) γt S_sym' ps hvs
  | [], hvs => by cases hvs <;> exact BI.entails_refl
  | .projBorrows σ τ R :: ps, hvs => by
    dsimp only [absProjMutOutputs]
    cases giveBackDataTy? R τ with
    | none => exact absProjMutOutputs_mono_symCtx hS ps hvs
    | some _ =>
      cases hvs with
      | nil => exact BI.entails_refl
      | cons _ hvs' =>
        cases hss : S_sym σ with
        | none =>
          dsimp only [projMutAtom]
          rw [hss]
          iintro ⟨HF, _⟩; iexfalso; iexact HF
        | some sr =>
          have hss' : S_sym' σ = some sr := hS σ sr hss
          dsimp only [projMutAtom]
          rw [hss, hss']
          exact BI.sep_mono BI.entails_refl (absProjMutOutputs_mono_symCtx hS ps hvs')
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
    absProjMutOutputs_mono_symCtx hS ps hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_mono_symCtx {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx}
    (hS : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old) :
    ∀ (ps : List AbsProj),
      absProjShrOutputs (GF := GF) γt S_sym ps ⊢ absProjShrOutputs (GF := GF) γt S_sym' ps
  | [] => BI.entails_refl
  | .projBorrows σ _ _ :: ps => by
    dsimp only [absProjShrOutputs]
    cases hss : S_sym σ with
    | none =>
      dsimp only [projShrAtom]
      rw [hss]
      iintro ⟨HF, _⟩; iexfalso; iexact HF
    | some sr =>
      have hss' : S_sym' σ = some sr := hS σ sr hss
      dsimp only [projShrAtom]
      rw [hss, hss']
      exact BI.sep_mono BI.entails_refl (absProjShrOutputs_mono_symCtx hS ps)
  | .projLoans _ _ _ :: ps | .pendingProjLoans _ _ _ :: ps
  | .pendingProjBorrows _ _ _ :: ps =>
    absProjShrOutputs_mono_symCtx hS ps

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsNested_congr_L {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {ctx' : NestedResCtx GF} :
    ∀ (slots : List (Loan × Ty)) (hvs : List DataVal),
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false ∧ L' p.1 = L p.1) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx' slots hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L' ctx' slots hvs
  | [], hvs, _ => by cases hvs <;> exact BI.entails_refl
  | _ :: _, [], _ => BI.entails_refl
  | p :: ps, _ :: hvs', hcond => by
    have h0 := hcond p List.mem_cons_self
    dsimp only [absMutBorrowOutputsNested]
    simp only [h0.1, Bool.false_eq_true, ↓reduceIte, h0.2]
    exact BI.sep_mono BI.entails_refl (absMutBorrowOutputsNested_congr_L ps hvs'
      fun q hq => hcond q (List.mem_cons_of_mem _ hq))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funSpecPostNested_rs_inj_ids {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    (hndR : regions.Nodup) (hndNI : nestedInner.Nodup)
    (hlenA : absIds.length = regions.length) (hlenP : pipeIds.length = nestedInner.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup) :
    let id_main := fun r => lookupRegionAbsId? (absIds.zip regions) r |>.getD 0
    let id_pipe := fun r => lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    (∀ r₁ ∈ regions, ∀ r₂ ∈ regions, id_main r₁ = id_main r₂ → r₁ = r₂) ∧
    (∀ r₁ ∈ nestedInner, ∀ r₂ ∈ nestedInner, id_pipe r₁ = id_pipe r₂ → r₁ = r₂) ∧
    (∀ r₁ ∈ regions, ∀ r₂ ∈ nestedInner, id_main r₁ ≠ id_pipe r₂) := by
  intro id_main id_pipe
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    exact lookupRegionAbsId?_inj_of_nodup hndR (List.nodup_append.mp hnd_ids).1 hlenA hr₁ hr₂ heq
  · intro r₁ hr₁ r₂ hr₂ heq
    exact lookupRegionAbsId?_inj_of_nodup hndNI (List.nodup_append.mp hnd_ids).2.1 hlenP hr₁ hr₂ heq
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨id₁, hid₁, hget₁, _⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hr₁
    obtain ⟨id₂, hid₂, hget₂, _⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr₂
    have heq' : id₁ = id₂ := by simpa [id_main, id_pipe, hget₁, hget₂] using heq
    exact (List.nodup_append.mp hnd_ids).2.2 _ hid₁ _ hid₂ heq'

theorem funSpecPostNested_rs_pipe_one
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {absIds pipeIds : List AbsId} {fd : FunDecl}
    {arg_llbcs : List LLBC.Val}
    {A_out : RegionVar → List Val × List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {bp : BackClosure Eff} {pureShr noPureShr : Bool}
    {pipeChildTys_r : List DataTy}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {newEdges : List (HandoffEdge GF)}
    {r : RegionVar}
    (hr_ni : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hndR : fd.regions.Nodup) (hlenA : absIds.length = fd.regions.length)
    (hinjM : ∀ r₁ ∈ fd.regions, ∀ r₂ ∈ fd.regions,
      (lookupRegionAbsId? (absIds.zip fd.regions) r₁ |>.getD 0) =
      (lookupRegionAbsId? (absIds.zip fd.regions) r₂ |>.getD 0) → r₁ = r₂)
    (houter_ok : ∀ ρ' ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r,
      ρ' ∈ fd.regions ∧ !(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ' = Bool.true)
    (hback_bp : ρ_abs.getBack (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = some bp)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r' ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r' = Bool.true →
        giveBackDataTy? [r'] m.τ = some (eraseTyData m.τ))
    (hL_pipe_in : ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → L' ℓ = L ℓ)
    (hpipe_in_slots_L : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
      (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none))
    (hpipe_in_wf_pure : ∀ p ∈ P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r])
    (hctx_resBor_pipe : ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (L' ℓ))
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_cons_pipe : ctx'.consumers (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) =
      [lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0])
    (hctx_rem_pipe : ∀ v, ctx'.remAbs (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) v = remAbs r v)
    (hctx_remShr_pipe : ctx'.remAbsShr (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = remAbsShr r)
    (hctx_remShr_in_pipe : ∀ ρ' ∈ (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ'),
      ctx'.remAbsShr (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
        (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) =
        outerChildEdgeShr ρ' r)
    (hctx_child_outer : ∀ ρ' ∈ fd.regions,
      ¬ (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ' = Bool.true →
      (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).contains ρ' = Bool.true →
      ctx'.edgeChildTys (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
        (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) =
        fd.outerEdgeDataTysAt ρ' r)
    (hctx_child_pipe : ctx'.childTys (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) =
      fd.remSlotTysFor r)
    (hctx_slot : ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
      let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
      ctx'.loanChildSlot? m.ℓ_out =
        some (SlotKey.childOut (lookupRegionAbsId? (absIds.zip fd.regions) m.ρ |>.getD 0)
          (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) idx))
    (hreq_pipe : fracsReq' (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = FracMap.empty)
    (hout_pipe : fracsOut' (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = FracMap.empty)
    (hedges_out : edgesExtraOuts newEdges (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = [])
    (hedges_in : (edgesExtraIns newEdges (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0)).Perm
      (((outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ')).map
        fun ρ' => ((lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0), outerChildEdge ρ' r)))
    (hedges_shr_out : ∀ p ∈ edgesExtraShrOuts newEdges (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0),
      p.2 = iprop(emp))
    (hr_ns : r ≠ staticRegion) :
    let paramTys := fd.params.map Prod.snd
    let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
    let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
    let aid_m := lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0
    let aid_p := lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    let waits := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
    let A_p : RegionAbs := ⟨aid_p, [r], [], P_in r ++ P_out r, waits, [(aid_m, pipeChildTys_r)], noPureShr⟩
    let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.outerChildDataTysAt ρ').length))
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
      (llbcNestedPendingLoansListAt r fd.params arg_llbcs)
      outerParents
      (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
      (fd.remSlotTysFor r).length
      bp pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_p) (fracsOut' aid_p) A_p
        (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
        (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p) := by
  intro paramTys nestedInner outerOf aid_m aid_p waits A_p outerParents
  let id_main := fun ρ => lookupRegionAbsId? (absIds.zip fd.regions) ρ |>.getD 0
  have hwaits_eq : waits = ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map id_main := by
    dsimp only [waits]
    induction outerOf r with
    | nil => rfl
    | cons ρ' rest ih =>
      by_cases hρ' : ρ' ∈ fd.regions
      · obtain ⟨aid, _, hget, hlk⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hρ'
        simp only [List.filter_cons, List.contains_iff_mem.mpr hρ', ↓reduceIte,
          List.filterMap_cons, List.map_cons, hlk]
        rw [show aid = id_main ρ' from hget.symm]
        exact congrArg (fun tl => id_main ρ' :: tl) ih
      · have hnf : fd.regions.contains ρ' = Bool.false :=
          Bool.eq_false_iff.mpr fun hc => hρ' (List.contains_iff_mem.mp hc)
        have hnone : lookupRegionAbsId? (absIds.zip fd.regions) ρ' = none := by
          have hgen : ∀ (rs : List RegionVar) (ids : List AbsId),
              ρ' ∉ rs → lookupRegionAbsId? (ids.zip rs) ρ' = none := by
            intro rs
            induction rs with
            | nil => intro ids _; cases ids <;> simp [lookupRegionAbsId?]
            | cons r_h rs_t ihr =>
              intro ids hnin
              cases ids with
              | nil => simp [lookupRegionAbsId?]
              | cons id_h ids_t =>
                have hne : (r_h == ρ') = Bool.false :=
                  beq_false_of_ne fun heq => hnin (heq ▸ List.mem_cons_self)
                simp only [List.zip_cons_cons, lookupRegionAbsId?, List.findSome?, hne]
                exact ihr ids_t fun hm => hnin (List.mem_cons_of_mem _ hm)
          exact hgen fd.regions absIds hρ'
        simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte,
          List.filterMap_cons, hnone]
        exact ih
  have hwaits_nd : A_p.waitsOn.Nodup := by
    dsimp only [A_p]; rw [hwaits_eq]
    have hnd_f := list_nodup_filter (fun ρ' => fd.regions.contains ρ')
      (outerRegionsOfInnerTys_nodup paramTys fd.retTy r)
    have hmem_f : ∀ ρ' ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ'), ρ' ∈ fd.regions :=
      fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
    clear hwaits_eq
    revert hnd_f hmem_f
    generalize (outerOf r).filter (fun ρ' => fd.regions.contains ρ') = rs_f
    intro hnd_f hmem_f
    induction rs_f with
    | nil => exact List.nodup_nil
    | cons ρ' tl ih =>
      simp only [List.nodup_cons] at hnd_f
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd_f.2 fun q hq => hmem_f q (List.mem_cons_of_mem _ hq)⟩
      obtain ⟨ρ₂, hρ₂, heq⟩ := List.mem_map.mp hm
      have h_eq := hinjM ρ₂ (hmem_f ρ₂ (List.mem_cons_of_mem _ hρ₂))
        ρ' (hmem_f ρ' List.mem_cons_self) heq
      exact hnd_f.1 (h_eq ▸ hρ₂)
  have hl_pl : llbcNestedPendingLoansListAt r fd.params arg_llbcs =
      (fd.params.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2 := by
    clear hpipe_in_slots_L
    induction fd.params generalizing arg_llbcs with
    | nil => simp [llbcNestedPendingLoansListAt]
    | cons _ _ ih =>
      cases arg_llbcs with
      | nil => simp [llbcNestedPendingLoansListAt]
      | cons _ _ =>
        dsimp only [llbcNestedPendingLoansListAt]
        simp only [List.zip_cons_cons, List.flatMap_cons, ih]
  have hpipe_in_slots : llbcNestedPendingLoansListAt r fd.params arg_llbcs =
      (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ _ => some (L' ℓ, τ) | _ => none) := by
    rw [hl_pl, hpipe_in_slots_L]
    have hpi := hpipe_in_wf_pure
    have hLi := hL_pipe_in
    clear hpipe_in_slots_L
    revert hpi hLi
    generalize P_in r = ps
    intro hpi hLi
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, rfl⟩ := hpi p List.mem_cons_self
      have hleq := hLi (.pendingProjLoans ℓ τ [r]) List.mem_cons_self ℓ τ rfl
      simp only [List.filterMap_cons, hleq]
      congr 1
      exact ih (fun q hq => hpi q (List.mem_cons_of_mem _ hq))
        (fun q hq ℓ' τ' heq => hLi q (List.mem_cons_of_mem _ hq) ℓ' τ' heq)
  let activeMuts := muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)
  have hpipe_out_wf : ∀ p ∈ P_out r, ∃ m_ℓ m_ℓ_pl m_τ,
      p = .pendingProjBorrows m_ℓ m_τ [r] ∧ ctx'.resLoan m_ℓ = resLoan m_ℓ_pl := fun p hp => by
    rw [hb.pipe_eq r] at hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    exact ⟨m.ℓ_out, m.ℓ_pl, m.τ, rfl, hctx_resLoan m (List.mem_filter.mp hm).1⟩
  have hpipe_out_len : (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc).length = (P_out r).length := by
    rw [hb.pipe_llbc r, hb.pipe_eq r, List.length_map, List.length_map]
  have hpipe_out_match : ∀ i (hi : i < (P_out r).length),
      match (P_out r)[i], (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)[i]'(by omega) with
      | .pendingProjBorrows m_ℓ m_τ _, (ℓ_pl, τ') =>
          m_τ = τ' ∧ ctx'.resLoan m_ℓ = resLoan ℓ_pl ∧ ∃ dty, giveBackDataTy? [r] m_τ = some dty
      | _, _ => False := fun i hi => by
    have hi_am : i < activeMuts.length := by simpa [hb.pipe_eq r] using hi
    have hget_po : (P_out r)[i] = AbsProj.pendingProjBorrows activeMuts[i].ℓ_out activeMuts[i].τ [r] := by
      dsimp only [activeMuts]; simp [hb.pipe_eq r]
    have hget_pb : (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)[i]'(by omega) =
        (activeMuts[i].ℓ_pl, activeMuts[i].τ) := by
      dsimp only [activeMuts]; simp [hb.pipe_llbc r]
    rw [hget_po, hget_pb]
    have hm_am := List.mem_filter.mp (List.getElem_mem hi_am)
    simp only [Bool.and_eq_true] at hm_am
    exact ⟨rfl, hctx_resLoan _ hm_am.1, _, hmut_gb r hr_ni _ hm_am.1 hm_am.2.1 hm_am.2.2⟩
  have hchild_outer_r : ∀ ρ' ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ'),
      ctx'.edgeChildTys (id_main ρ') aid_p = fd.outerEdgeDataTysAt ρ' r := fun ρ' hρ' =>
    have ⟨hρ'_o, hρ'_r⟩ := List.mem_filter.mp hρ'
    hctx_child_outer ρ' (by simpa using hρ'_r) (by simpa using (houter_ok ρ' hρ'_o).2)
      (List.contains_iff_mem.mpr hρ'_o)
  have hchild_eq : ((((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') aid_p).length)).map Prod.snd).sum = (P_out r).length := by
    rw [hb.pipe_eq r, List.length_map]
    exact pipe_out_length_eq_outerChildSum fd hws2 hret_regs hret_child hmut_reg hmut_noself
      hmut_gb hb.outer_child_tys_eq ctx' id_main hr_ni (aid := aid_p) hchild_outer_r
  have hpend_len_eq : ((P_in r).filterMap AbsProj.pendingProjLoansSlotData?).length =
      ((llbcNestedPendingLoansListAt r fd.params arg_llbcs).filterMap fun p => giveBackDataTy? [r] p.2).length := by
    rw [hl_pl, hpipe_in_slots_L]
    have hpi := hpipe_in_wf_pure
    clear hpipe_in_slots_L
    revert hpi
    generalize P_in r = ps
    intro hpi
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨ℓ, τ, rfl⟩ := hpi p List.mem_cons_self
      simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
      cases giveBackDataTy? [r] τ with
      | none => exact ih (fun q hq => hpi q (List.mem_cons_of_mem _ hq))
      | some _ =>
        simp only [Option.map_some, List.length_cons]
        exact congrArg Nat.succ (ih (fun q hq => hpi q (List.mem_cons_of_mem _ hq)))
  have hpend_lk := pipe_lookupPendingLoanInVal_eq fd hws2 hret_regs hret_child hmut_reg hmut_noself
    hmut_gb hb.outer_child_tys_eq ctx' id_main hr_ni aid_p hchild_outer_r hctx_slot
    hpipe_in_wf_pure hpend_len_eq (hb.pipe_eq r) (hb.pipe_llbc r)
  have hpipe_ent := concreteAbsInterpPipeG_to_ownAbsEntry (GF := GF) (γt := γt) (M := E) (L := L')
    (S := S') (S_sym := S_sym') (ρ_post := ρ_abs) (ctx' := ctx')
    (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs) (outerChildEdge := outerChildEdge)
    (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr)
    (r := r) (outerParents := (outerOf r).filter (fun ρ' => fd.regions.contains ρ')) (id_main := id_main)
    (A := A_p) (pipe_in := P_in r) (pipe_out := P_out r)
    (pendingLoansIn := llbcNestedPendingLoansListAt r fd.params arg_llbcs)
    (pendingBorrowsOut := llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
    (b_pipe := bp) (pureShr := pureShr) (extraIn := edgesExtraIns newEdges aid_p)
    rfl rfl hwaits_eq hwaits_nd hpure hback_bp hctx_cons_pipe hctx_rem_pipe hctx_remShr_pipe hctx_remShr_in_pipe
    (fun p hp => by obtain ⟨ℓ, τ, rfl⟩ := hpipe_in_wf_pure p hp; exact ⟨ℓ, τ, rfl, hctx_resBor_pipe _ hp ℓ τ rfl⟩)
    hpipe_in_slots hpipe_out_wf hpipe_out_len hpipe_out_match
    hchild_eq
    (fun tbl pIns hna hlen i hi => by
      have hslot_eq : RegionAbs.allInSlotData ctx'.edgeChildTys
          (RegionAbs.mk aid_p [r] [] (P_in r ++ P_out r)
            (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map id_main) [] Bool.false) =
          RegionAbs.allInSlotData ctx'.edgeChildTys A_p := by
        simp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData,
          RegionAbs.projLoansData, RegionAbs.pendingProjLoansData, RegionAbs.childOutSlotData, A_p]
        rw [hwaits_eq]
      have h := hpend_lk tbl pIns
        (fun e he aid_w hwa j => hna e he aid_w (show aid_w ∈ A_p.waitsOn from by dsimp only [A_p]; rw [hwaits_eq]; exact hwa) j)
        (by rw [hslot_eq]; exact hlen) i hi
      cases hp : (P_out r)[i] <;> simp only [hp] at h ⊢ <;> try exact h
      exact (congrArg (fun s => lookupPendingLoanInVal ctx' (tbl ++ s.zip pIns) _ _) hslot_eq).symm.trans h)
    hedges_in
    (isStatic_false_of_singleton_ne rfl hr_ns)
  have hchild_tys_eq : (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') aid_p).length)) = outerParents := by
    apply List.map_congr_left; intro ρ' hρ'; rw [hchild_outer_r ρ' hρ']
    have hρ'_f := List.mem_filter.mp hρ'
    dsimp only [FunDecl.outerEdgeDataTysAt]
    rw [outActiveParent_unique_dataTys fd hws2 hret_regs hr_ni hρ'_f.1 (by simpa using hρ'_f.2)]
  have hrem_len : (ctx'.childTys aid_p).length = (fd.remSlotTysFor r).length := by rw [hctx_child_pipe]
  rw [hreq_pipe, hout_pipe, hedges_out, ← hchild_tys_eq, ← hrem_len]
  exact hpipe_ent.trans (OwnAbsEntryNested.of_emp_extraShr hedges_shr_out (isStatic_false_of_singleton_ne rfl hr_ns))


omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funSpecPostNested_rs_mainNest_prep
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val} {r : RegionVar}
    (hr_ni : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hslots_split : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) :
    (∀ p ∈ llbcLoansAt r fd.retTy v_ret_llbc, isNestedMutSlot p.2 = Bool.false) ∧
    (∀ kp ∈ llbcBorrowsOutListAtNested r fd.params arg_llbcs,
      isNestedMutSlot kp.2 = Bool.false) ∧
    (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∨
      (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
       ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) = []) ∧
    (llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∨
      llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = []) := by
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  have hrc := List.all_eq_true.mp hret_child _ hr_ni
  simp only [Bool.and_eq_true] at hrc
  have hloans_nn : ∀ p ∈ llbcLoansAt r fd.retTy v_ret_llbc, isNestedMutSlot p.2 = Bool.false :=
    noNestedMutUnderRegion_llbcLoansAt hrc.1.2
  have hbor_nn : ∀ kp ∈ llbcBorrowsOutListAtNested r fd.params arg_llbcs,
      isNestedMutSlot kp.2 = Bool.false := fun kp hkp =>
    noNestedMutUnderRegion_llbcBorrowsOutListAtNested (by
      intro q hq; exact List.all_eq_true.mp hrc.1.1.1.2 q.2 (List.mem_map_of_mem hq)) kp hkp
  have hne_ni : nestedInner ≠ [] := fun h => by change r ∈ nestedInner at hr_ni; rw [h] at hr_ni; cases hr_ni
  have hp_dm := wellShapedNested2Sig_param_directMut hne_ni hws2 hr_ni
  have hr_dm := wellShapedNested2Sig_ret_directMut hne_ni hws2 hr_ni
  refine ⟨hloans_nn, hbor_nn, ?_, ?_⟩
  · rcases hp_dm with hp_empty | hp_nomay
    · refine .inr ?_
      have hfm : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro q hq
        refine llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil ?_
        exact List.flatMap_eq_nil_iff.mp (List.isEmpty_iff.mp hp_empty) q.1.2
          (List.mem_map_of_mem (List.of_mem_zip hq).1)
      rw [hslots_split] at hfm; exact hfm
    · refine .inl ?_
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      refine llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false ?_
      exact hp_nomay q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1)
  · rcases hr_dm with hr_empty | hr_nomay
    · exact .inr (llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil (List.isEmpty_iff.mp hr_empty))
    · exact .inl (llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false hr_nomay)

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funSpecPostNested_rs_mainOut_slots_nil
    {Ω : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {A_in_projs P_in : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {r : RegionVar}
    (hr : r ∈ fd.regions)
    (hnf : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.false)
    (hpin : ProjInputsNested Ω r argVals (fd.params.map Prod.snd)
      (A_in_dir r) (A_in_nest r) (A_in_projs r) (P_in r))
    (hslots_split : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) :
    (A_in_nest r).flatMap activeBorrowMutTys = [] ∧
    ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] ∧
    llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∧
    llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc = [] ∧
    ((fd.params.zip arg_llbcs).flatMap fun q =>
      adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
      ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) := by
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  have hr_ni : r ∉ nestedInner := fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hnf)
  have hout_r := outerRegionsOfInnerTys_eq_nil_of_not_inner hr hr_ni
  have hnest_pipe_nil := projInputsNested_nest_empty_of_not_inner hout_r.1 hpin
  have hnest_nil : (A_in_nest r).flatMap activeBorrowMutTys = [] := by rw [hnest_pipe_nil.1]; rfl
  have hpm_sym_zero : (fd.params.zip (argVals.zip arg_llbcs)).flatMap
      (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] := by
    have hfm : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      refine llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil ?_
      exact nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil
        (hout_r.1 q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1))
    rw [hslots_split, List.append_eq_nil_iff] at hfm
    exact hfm.2
  have hret_nest_mut_nil : llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = [] :=
    llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil
      (nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil hout_r.2)
  have hret_nest_adt_nil : llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc = [] :=
    llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil hout_r.2
  have hparam_nest_adt_nil : ((fd.params.zip arg_llbcs).flatMap fun q =>
      adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
      ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) := by
    suffices hgen : ∀ l : List ((Var × Ty) × LLBC.Val), (∀ q ∈ l, q.1.2 ∈ paramTys) →
        (l.flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
          (l.flatMap fun q => adtShrSlotsAt r q.1.2 q.2) from
      hgen _ fun q hq => List.mem_map_of_mem (List.of_mem_zip hq).1
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      have hnil := llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil (v := q.2)
        (hout_r.1 q.1.2 (hl q List.mem_cons_self))
      simp only [List.flatMap_cons, hnil, List.append_nil,
        ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))]
  exact ⟨hnest_nil, hpm_sym_zero, hret_nest_mut_nil, hret_nest_adt_nil, hparam_nest_adt_nil⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funSpecPostNested_rs_mainOut_resBor_m
    {L' : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {r : RegionVar}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    (hA_in_val : (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hnest_nil : (A_in_nest r).flatMap activeBorrowMutTys = [])
    (hout_no_bms : ∀ v ∈ (A_out r).1, activeBorrowMutTys v = [])
    (hctx_resBor_dir : ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true →
      ctx'.resBor p.1 = resBor (L' p.1)) :
    ∀ aid_m (edgeOutTys : List (AbsId × List DataTy)) (noPureShr : Bool),
      ∀ p ∈ regionAbsBorrowMutTys
          ⟨aid_m, [r], (A_in r).1 ++ (A_out r).1, (A_in r).2 ++ (A_out r).2, [], edgeOutTys, noPureShr⟩,
        isNestedMutSlot p.2 = Bool.true →
        ctx'.resBor p.1 = resBor (L' p.1) := fun _aid_m _edgeOutTys _noPureShr p hp hnm => by
  dsimp only [regionAbsBorrowMutTys] at hp
  rw [hA_in_val, List.flatMap_append, List.flatMap_append] at hp
  rcases List.mem_append.mp hp with hp_in | hp_out
  · rcases List.mem_append.mp hp_in with hp_dir | hp_nest
    · exact hctx_resBor_dir p hp_dir hnm
    · rw [hnest_nil] at hp_nest; cases hp_nest
  · obtain ⟨w, hw, hp_w⟩ := List.mem_flatMap.mp hp_out
    rw [hout_no_bms w hw] at hp_w; cases hp_w

theorem funSpecPostNested_rs_mainNest_one
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m aid_p remLen : AbsId}
    {a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym projShrOut : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr noPureShr : Bool}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {extraOutM : List (AbsId × (List DataVal → IProp GF))}
    {extraInM : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutM extraShrInM : List (AbsId × IProp GF)}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (a_in_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false)
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hpm_nest_len : (a_in_nest.flatMap activeBorrowMutTys).length = projMutOut_nestConc.length)
    (hpm_nest_wf : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false)
    (hL_nest : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
      (projMutOut_dir ++ projMutOut_nestSym).length)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (harg_pm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx' (a_in_nest.flatMap activeBorrowMutTys) hvs)
    (hpm_in : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (harg_pm_out : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym projs_in hvs)
    (hret_ps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r projShrIn)
    (harg_ps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r projShrOut ⊢ absProjShrOutputs γt S_sym projs_in)
    (hS_sym_old : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old)
    (hctx_rem_pipe : ∀ v, ctx'.remAbs aid_p aid_m v = remAbs r v)
    (hctx_remShr_pipe : ctx'.remAbsShr aid_p aid_m = remAbsShr r)
    (hctx_cons_main_nil : ctx'.consumers aid_m = [])
    (hctx_child_main_in : ctx'.childTys aid_m = [])
    (hrem_len : (ctx'.edgeChildTys aid_p aid_m).length = remLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = [])
    (hedges_in : extraInM = [])
    (hedges_shr_out : ∀ p ∈ extraShrOutM, p.2 = iprop(emp))
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] ((a_in_dir ++ a_in_nest) ++ a_out_vals) (projs_in ++ projs_out) [aid_p] [] noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ (a_in_dir ++ a_in_nest) ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hr_ns : r ≠ staticRegion) :
    let A_m : RegionAbs := ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [aid_p], [], noPureShr⟩
    ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
      loansIn projMutIn projShrIn remLen
      borrowsOut projMutOut projShrOut
      (shrTokAt r shrRets) (shrTokAt r allShrs)
      bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m
        extraOutM extraInM extraShrOutM extraShrInM := by
  intro A_m
  subst hreq_main hout_main hedges_out hedges_in hrem_len
  have hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L' ctx'
          (a_in_nest.flatMap activeBorrowMutTys) hvs := fun hvs hlen => by
    refine (harg_pm_nest hvs hlen).trans (absMutBorrowOutputsNested_congr_L _ hvs fun p hp => ?_)
    exact ⟨hpm_nest_wf p hp, hL_nest p hp⟩
  have hpm_out : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym' projs_in hvs := fun hvs hlen =>
    (harg_pm_out hvs hlen).trans (absProjMutOutputs_mono_symCtx hS_sym_old projs_in hvs)
  have hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r projShrOut ⊢ absProjShrOutputs γt S_sym' projs_in :=
    harg_ps_out.trans (absProjShrOutputs_mono_symCtx hS_sym_old projs_in)
  have hmn_ent := concreteAbsInterpMainNestedG_to_ownAbsEntry (GF := GF) (γt := γt) (M := E)
    (L' := L') (S' := S') (S_sym' := S_sym') (ρ_post := ρ_abs) (ctx' := ctx')
    (remAbs := remAbs) (remAbsShr := remAbsShr) (r := r) (id_pipe := aid_p) (A := A_m)
    (a_out_vals := a_out_vals) (ps_dir := a_in_dir) (ps_nest := a_in_nest)
    (projs_in := projs_in) (projs_out := projs_out)
    (loansIn := loansIn) (projMutIn := projMutIn) (projShrIn := projShrIn)
    (borrowsOut := borrowsOut) (projMutOut := projMutOut) (projShrOut := projShrOut)
    (projMutOut_dir := projMutOut_dir) (projMutOut_nestConc := projMutOut_nestConc) (projMutOut_nestSym := projMutOut_nestSym)
    (shrRets_l := shrRets) (shrArgs_l := allShrs)
    (muts := muts) (shrs := shrs) (symBs := symBs) (inShrs := inShrs) (symShrs := symShrs)
    (b_main := bm) (pureShr := pureShr)
    rfl rfl rfl hpure hback_bm
    hctx_rem_pipe hctx_remShr_pipe hctx_cons_main_nil hctx_child_main_in hno_pl_in hno_pb_out hloans_in
    hloans_nn hmut_out hmut_L hshr_L hin_loans_nil hout_no_bms hbor_fa hbor_nn
    hpm_out_eq hno_mix_in hpm_nest_len hpm_out_len hpm_nest
    hpm_in hpm_in_len hpm_out hret_ps_in hps_out hshrs_perm hall_shrs_perm
    (fun e he _ => ⟨e.hv, hS_shrs e he⟩) (fun x hx _ => hS_in x hx) hshrs_mem hin_bsr hout_no_bsr
    (isStatic_false_of_singleton_ne rfl hr_ns)
  have htri : (emp : IProp GF) ⊢ TriplesAddrAgree L' S' (NestedShrTriple A_m.vals) :=
    triplesAddrAgree_empty_of_no_triples (GF := GF) (L' := L') (S' := S') hno_triples
  exact (BI.entails_trans BI.emp_sep.2 (BI.entails_trans (BI.sep_mono htri BI.entails_refl) hmn_ent)).trans
    (OwnAbsEntryNested.of_emp_extraShr hedges_shr_out (isStatic_false_of_singleton_ne rfl hr_ns))

theorem funSpecPostNested_rs_mainOut_one
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m childLen : AbsId} {waitingInners : List RegionVar} {id_pipe : RegionVar → AbsId}
    {a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr noPureShr : Bool}
    {edgeOutTysM : List (AbsId × List DataTy)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {extraOutM : List (AbsId × (List DataVal → IProp GF))}
    {extraInM : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutM extraShrInM : List (AbsId × IProp GF)}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hnest_nil : a_in_nest.flatMap activeBorrowMutTys = [])
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (a_in_dir.flatMap activeBorrowMutTys))
    (hresBor_m : ∀ p ∈ regionAbsBorrowMutTys
        ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [], edgeOutTysM, noPureShr⟩,
      isNestedMutSlot p.2 = Bool.true →
      ctx'.resBor p.1 = resBor (L' p.1))
    (hpm_in : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (harg_pm_out : ∀ hvs, hvs.length = projMutOut.length →
      concreteProjMut (GF := GF) γt r projMutOut hvs ⊢ absProjMutOutputs γt S_sym projs_in hvs)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗ concreteProjShr γt r projShrIn)
    (harg_ps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym projs_in)
    (hS_sym_old : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old)
    (hctx_rem_main : ∀ cid v, ctx'.remAbs aid_m cid v = iprop(emp))
    (hctx_remShr_main : ∀ ρ_in ∈ waitingInners, ctx'.remAbsShr aid_m (id_pipe ρ_in) = outerChildEdgeShr r ρ_in)
    (hctx_cons_main : ctx'.consumers aid_m = waitingInners.map id_pipe)
    (hctx_edge_main : ∀ ρ_in ∈ waitingInners, ctx'.edgeChildTys aid_m (id_pipe ρ_in) = ctx'.childTys aid_m)
    (hchild_len : (ctx'.childTys aid_m).length = childLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = waitingInners.map (fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)))
    (hedges_in : extraInM = [])
    (hedges_shr_out : ∀ p ∈ extraShrOutM, p.2 = iprop(emp))
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] ((a_in_dir ++ a_in_nest) ++ a_out_vals) (projs_in ++ projs_out) [] edgeOutTysM noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ (a_in_dir ++ a_in_nest) ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hr_ns : r ≠ staticRegion) :
    let A_m : RegionAbs := ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [], edgeOutTysM, noPureShr⟩
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
      loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
      (shrTokAt r shrRets) (shrTokAt r allShrs) childLen bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m
        extraOutM extraInM extraShrOutM extraShrInM := by
  intro A_m
  subst hreq_main hout_main hedges_out hedges_in hchild_len
  have hpm_out : ∀ hvs, hvs.length = projMutOut.length →
      concreteProjMut (GF := GF) γt r projMutOut hvs ⊢ absProjMutOutputs γt S_sym' projs_in hvs := fun hvs hlen =>
    (harg_pm_out hvs hlen).trans (absProjMutOutputs_mono_symCtx hS_sym_old projs_in hvs)
  have hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym' projs_in :=
    harg_ps_out.trans (absProjShrOutputs_mono_symCtx hS_sym_old projs_in)
  have hon_ent := concreteAbsInterpOuterNestedG_to_ownAbsEntry (GF := GF) (γt := γt) (M := E)
    (L' := L') (S' := S') (S_sym' := S_sym') (ρ_post := ρ_abs) (ctx' := ctx')
    (resBor := resBor) (resLoan := resLoan) (outerChildEdge := outerChildEdge)
    (outerChildEdgeShr := outerChildEdgeShr)
    (r := r) (waitingInners := waitingInners) (id_pipe := id_pipe) (A := A_m)
    (projs_in := projs_in) (projs_out := projs_out)
    (ps_dir := a_in_dir) (ps_nest := a_in_nest) (a_out_vals := a_out_vals)
    (muts := muts) (shrs := shrs) (symBs := symBs) (inShrs := inShrs) (symShrs := symShrs)
    (shrArgs_l := allShrs) (shrRets_l := shrRets)
    (borrowsOut := borrowsOut) (loansIn := loansIn) (projMutIn := projMutIn) (projShrIn := projShrIn)
    (projMutOut := projMutOut) (projShrOut := projShrOut)
    (b_main := bm) (pureShr := pureShr)
    rfl rfl rfl hpure hback_bm
    hctx_rem_main hctx_remShr_main hctx_cons_main hctx_edge_main hno_pl_in hno_pb_out hnest_nil hloans_in
    hmut_out hmut_L hctx_resLoan hshr_L hin_loans_nil hout_no_bms
    hbor_fa hresBor_m hpm_in hpm_in_len hpm_out hpm_out_len hps_in hps_out
    hshrs_perm hall_shrs_perm (fun e he _ => ⟨e.hv, hS_shrs e he⟩) (fun x hx _ => hS_in x hx)
    hshrs_mem hin_bsr hout_no_bsr
    (isStatic_false_of_singleton_ne rfl hr_ns)
  have htri : (emp : IProp GF) ⊢ TriplesAddrAgree L' S' (NestedShrTriple A_m.vals) :=
    triplesAddrAgree_empty_of_no_triples (GF := GF) (L' := L') (S' := S') hno_triples
  exact (BI.entails_trans BI.emp_sep.2 (BI.entails_trans (BI.sep_mono htri BI.entails_refl) hon_ent)).trans
    (OwnAbsEntryNested.of_emp_extraShr hedges_shr_out (isStatic_false_of_singleton_ne rfl hr_ns))

theorem to_ownAbsList_pipe_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {absIds pipeIds : List AbsId} {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {P_in P_out : RegionVar → List AbsProj} {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {A_out : RegionVar → List Val × List AbsProj}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bp : BackClosure Eff} {pureShr noPureShr : Bool}
    {pipeChildTys_r : List DataTy}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {nestedInner : List RegionVar} {outerOf : RegionVar → List RegionVar}
    {newEdges : List (HandoffEdge GF)} {r : RegionVar}
    (hnested_eq : nestedInner = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (houterOf_eq : outerOf = outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
    (hr_ni : r ∈ nestedInner)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hndR : fd.regions.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hinjM : ∀ r₁ ∈ fd.regions, ∀ r₂ ∈ fd.regions,
      (lookupRegionAbsId? (absIds.zip fd.regions) r₁ |>.getD 0) =
      (lookupRegionAbsId? (absIds.zip fd.regions) r₂ |>.getD 0) → r₁ = r₂)
    (houter_ok : ∀ ρ' ∈ outerOf r, ρ' ∈ fd.regions ∧ !nestedInner.contains ρ' = Bool.true)
    (hback_bp : ρ_abs.getBack (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = some bp)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r' ∈ nestedInner, ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r' = Bool.true → giveBackDataTy? [r'] m.τ = some (eraseTyData m.τ))
    (hL_pipe_in : ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → L' ℓ = L ℓ)
    (hpipe_in_slots_L : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
      (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none))
    (hpipe_in_wf : ∀ p ∈ P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r])
    (hctx_resBor_pipe : ∀ p ∈ P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (L' ℓ))
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_cons_pipe : ctx'.consumers (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) =
      [lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0])
    (hctx_rem_pipe : ∀ v, ctx'.remAbs (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) v = remAbs r v)
    (hctx_remShr_pipe : ctx'.remAbsShr (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0) = remAbsShr r)
    (hctx_remShr_in_pipe : ∀ ρ' ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ'),
      ctx'.remAbsShr (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = outerChildEdgeShr ρ' r)
    (hctx_child_outer : ∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      (outerOf r).contains ρ' = Bool.true →
      ctx'.edgeChildTys (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0)
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) =
        fd.outerEdgeDataTysAt ρ' r)
    (hctx_child_pipe : ctx'.childTys (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = fd.remSlotTysFor r)
    (hctx_slot : ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
      let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
      ctx'.loanChildSlot? m.ℓ_out =
        some (SlotKey.childOut (lookupRegionAbsId? (absIds.zip fd.regions) m.ρ |>.getD 0)
          (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) idx))
    (hreq_pipe : fracsReq' (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = FracMap.empty)
    (hout_pipe : fracsOut' (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = FracMap.empty)
    (hedges_out : edgesExtraOuts newEdges (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = [])
    (hedges_in : (edgesExtraIns newEdges (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)).Perm
      (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
        fun ρ' => ((lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0), outerChildEdge ρ' r)))
    (hedges_shr_out : ∀ p ∈ edgesExtraShrOuts newEdges (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0),
      p.2 = iprop(emp))
    (hr_ns : r ≠ staticRegion) :
    let aid_m := lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0
    let aid_p := lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    let waits := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
    let A_p : RegionAbs := ⟨aid_p, [r], [], P_in r ++ P_out r, waits, [(aid_m, pipeChildTys_r)], noPureShr⟩
    let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.outerChildDataTysAt ρ').length))
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
      (llbcNestedPendingLoansListAt r fd.params arg_llbcs)
      outerParents
      (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
      (fd.remSlotTysFor r).length
      bp pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_p) (fracsOut' aid_p) A_p
        (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
        (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p) := by
  subst hnested_eq houterOf_eq
  exact funSpecPostNested_rs_pipe_one hr_ni hpure hws2 hret_child hret_regs hndR hlenA hinjM
    houter_ok hback_bp hb hmut_reg hmut_noself hmut_gb hL_pipe_in hpipe_in_slots_L hpipe_in_wf
    hctx_resBor_pipe hctx_resLoan hctx_cons_pipe hctx_rem_pipe hctx_remShr_pipe hctx_remShr_in_pipe
    hctx_child_outer hctx_child_pipe hctx_slot
    hreq_pipe hout_pipe hedges_out hedges_in hedges_shr_out hr_ns

theorem to_ownAbsList_mainNest_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m aid_p remLen : AbsId}
    {a_in_vals a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutInDir projMutInNest projShrInDir projShrInNest : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOutDir projMutOutNestConc projMutOutNestSym projMutOutNest : List (Ty × LLBC.Val)}
    {projShrOutDir projShrOutNest : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr noPureShr : Bool}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {extraOutM extraInM : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutM extraShrInM : List (AbsId × IProp GF)}
    (hA_r : a_in_vals = a_in_dir ++ a_in_nest)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (a_in_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOut, isNestedMutSlot kp.2 = Bool.false)
    (hslots_split : projMutOutNest = projMutOutNestConc ++ projMutOutNestSym)
    (hno_mix_in : projMutOutDir = [] ∨ projMutOutNest = [])
    (hno_mix_out : projMutInDir = [] ∨ projMutInNest = [])
    (hpm_nest_len : (a_in_nest.flatMap activeBorrowMutTys).length = projMutOutNestConc.length)
    (hpm_nest_wf : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false)
    (hL_nest : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
      (projMutOutDir ++ projMutOutNestSym).length)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length =
      (projMutInDir ++ projMutInNest).length)
    (harg_pm_nest : ∀ hvs, hvs.length = projMutOutNestConc.length →
      concreteProjMut (GF := GF) γt r projMutOutNestConc hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx' (a_in_nest.flatMap activeBorrowMutTys) hvs)
    (hret_pm_in : (projMutInDir = [] ∨ projMutInNest = []) →
      ∀ hvs, hvs.length = (projMutInDir ++ projMutInNest).length →
      absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r (projMutInDir ++ projMutInNest) hvs)
    (harg_pm_out : ∀ hvs, hvs.length = (projMutOutDir ++ projMutOutNestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOutDir ++ projMutOutNestSym) hvs ⊢
        absProjMutOutputs γt S_sym projs_in hvs)
    (hret_ps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (projShrInDir ++ projShrInNest))
    (harg_ps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r (projShrOutDir ++ projShrOutNest) ⊢ absProjShrOutputs γt S_sym projs_in)
    (hS_sym_old : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old)
    (hctx_rem_pipe : ∀ v, ctx'.remAbs aid_p aid_m v = remAbs r v)
    (hctx_remShr_pipe : ctx'.remAbsShr aid_p aid_m = remAbsShr r)
    (hctx_cons_main_nil : ctx'.consumers aid_m = [])
    (hctx_child_main_in : ctx'.childTys aid_m = [])
    (hrem_len : (ctx'.edgeChildTys aid_p aid_m).length = remLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = []) (hedges_in : extraInM = [])
    (hedges_shr_out : ∀ p ∈ extraShrOutM, p.2 = iprop(emp))
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] (a_in_vals ++ a_out_vals) (projs_in ++ projs_out) [aid_p] [] noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ a_in_vals ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hr_ns : r ≠ staticRegion) :
    let A_m : RegionAbs := ⟨aid_m, [r], a_in_vals ++ a_out_vals, projs_in ++ projs_out, [aid_p], [], noPureShr⟩
    ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
      loansIn (projMutInDir ++ projMutInNest) (projShrInDir ++ projShrInNest) remLen
      borrowsOut (projMutOutDir ++ projMutOutNest) (projShrOutDir ++ projShrOutNest)
      (shrTokAt r shrRets) (shrTokAt r allShrs) bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m
        extraOutM extraInM extraShrOutM extraShrInM := by
  subst hA_r
  exact funSpecPostNested_rs_mainNest_one hpure hback_bm hno_pl_in hno_pb_out hloans_in hloans_nn
    hmut_out hmut_L hshr_L hin_loans_nil hout_no_bms hbor_fa hbor_nn
    (congrArg (projMutOutDir ++ ·) hslots_split) (by rw [← hslots_split]; exact hno_mix_in)
    hpm_nest_len hpm_nest_wf hL_nest hpm_out_len hpm_in_len harg_pm_nest
    (fun hvs hlen => hret_pm_in hno_mix_out hvs hlen) harg_pm_out hret_ps_in harg_ps_out
    hS_sym_old hctx_rem_pipe hctx_remShr_pipe hctx_cons_main_nil hctx_child_main_in hrem_len hreq_main hout_main
    hedges_out hedges_in hedges_shr_out hshrs_perm hall_shrs_perm hS_shrs hS_in hshrs_mem hin_bsr hout_no_bsr
    hno_triples hr_ns

theorem to_ownAbsList_mainOut_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m childLen : AbsId} {waitingInners : List RegionVar} {id_pipe : RegionVar → AbsId}
    {a_in_vals a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutInDir projMutInNest projShrInDir projShrInNest : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOutDir projMutOutNestSym : List (Ty × LLBC.Val)}
    {projShrOutDir projShrOutNest : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr noPureShr : Bool}
    {edgeOutTysM : List (AbsId × List DataTy)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {extraOutM extraInM : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutM extraShrInM : List (AbsId × IProp GF)}
    (hA_r : a_in_vals = a_in_dir ++ a_in_nest)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false)
    (hnest_nil : a_in_nest.flatMap activeBorrowMutTys = [])
    (hpm_sym_zero : projMutOutNestSym = [])
    (hret_nest_mut_nil : projMutInNest = [])
    (hret_nest_adt_nil : projShrInNest = [])
    (hparam_nest_adt_nil : projShrOutNest = [])
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut (a_in_dir.flatMap activeBorrowMutTys))
    (hctx_resBor_dir : ∀ p ∈ a_in_dir.flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true →
      ctx'.resBor p.1 = resBor (L' p.1))
    (hpm_out_len_orig : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
      (projMutOutDir ++ projMutOutNestSym).length)
    (hpm_in_len_orig : (projs_out.filterMap AbsProj.projLoansSlotData?).length =
      (projMutInDir ++ projMutInNest).length)
    (hret_pm_in : (projMutInDir = [] ∨ projMutInNest = []) →
      ∀ hvs, hvs.length = (projMutInDir ++ projMutInNest).length →
      absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r (projMutInDir ++ projMutInNest) hvs)
    (harg_pm_out : ∀ hvs, hvs.length = (projMutOutDir ++ projMutOutNestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOutDir ++ projMutOutNestSym) hvs ⊢
        absProjMutOutputs γt S_sym projs_in hvs)
    (hret_ps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r (projShrInDir ++ projShrInNest))
    (harg_ps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r (projShrOutDir ++ projShrOutNest) ⊢ absProjShrOutputs γt S_sym projs_in)
    (hS_sym_old : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old)
    (hctx_rem_main : ∀ cid v, ctx'.remAbs aid_m cid v = iprop(emp))
    (hctx_remShr_main : ∀ ρ_in ∈ waitingInners, ctx'.remAbsShr aid_m (id_pipe ρ_in) = outerChildEdgeShr r ρ_in)
    (hctx_cons_main : ctx'.consumers aid_m = waitingInners.map id_pipe)
    (hctx_edge_main : ∀ ρ_in ∈ waitingInners, ctx'.edgeChildTys aid_m (id_pipe ρ_in) = ctx'.childTys aid_m)
    (hchild_len : (ctx'.childTys aid_m).length = childLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = waitingInners.map (fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)))
    (hedges_in : extraInM = [])
    (hedges_shr_out : ∀ p ∈ extraShrOutM, p.2 = iprop(emp))
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] (a_in_vals ++ a_out_vals) (projs_in ++ projs_out) [] edgeOutTysM noPureShr).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ a_in_vals ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hr_ns : r ≠ staticRegion) :
    let A_m : RegionAbs := ⟨aid_m, [r], a_in_vals ++ a_out_vals, projs_in ++ projs_out, [], edgeOutTysM, noPureShr⟩
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
      loansIn projMutInDir projShrInDir borrowsOut projMutOutDir projShrOutDir
      (shrTokAt r shrRets) (shrTokAt r allShrs) childLen bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m
        extraOutM extraInM extraShrOutM extraShrInM := by
  subst hA_r hpm_sym_zero hret_nest_mut_nil hret_nest_adt_nil hparam_nest_adt_nil
  rw [List.append_nil] at hpm_out_len_orig hpm_in_len_orig
  have hpm_in : ∀ hvs, hvs.length = projMutInDir.length →
      absProjMutInputs (GF := GF) γt S_sym' projs_out hvs ⊢ concreteProjMut γt r projMutInDir hvs := fun hvs hlen => by
    have h := hret_pm_in (.inr rfl) hvs (by rw [List.append_nil]; exact hlen)
    rw [List.append_nil] at h; exact h
  have hpm_out : ∀ hvs, hvs.length = projMutOutDir.length →
      concreteProjMut (GF := GF) γt r projMutOutDir hvs ⊢ absProjMutOutputs γt S_sym projs_in hvs := fun hvs hlen => by
    have h := harg_pm_out hvs (by rw [List.append_nil]; exact hlen)
    rw [List.append_nil] at h; exact h
  have hps_in : absProjShrInputs (GF := GF) γt S_sym' projs_out ⊢
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
        concreteProjShr γt r projShrInDir := by
    rw [List.append_nil] at hret_ps_in; exact hret_ps_in
  have hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r projShrOutDir ⊢
      absProjShrOutputs γt S_sym projs_in := by
    rw [List.append_nil] at harg_ps_out; exact harg_ps_out
  have hresBor_m : ∀ p ∈ regionAbsBorrowMutTys
      ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [], edgeOutTysM, noPureShr⟩,
      isNestedMutSlot p.2 = Bool.true →
      ctx'.resBor p.1 = resBor (L' p.1) := by
    let A_in' : RegionVar → List Val × List AbsProj := fun _ => (a_in_dir ++ a_in_nest, projs_in)
    let A_out' : RegionVar → List Val × List AbsProj := fun _ => (a_out_vals, projs_out)
    exact funSpecPostNested_rs_mainOut_resBor_m (A_in := A_in') (A_out := A_out')
      (A_in_dir := fun _ => a_in_dir) (A_in_nest := fun _ => a_in_nest)
      rfl hnest_nil hout_no_bms hctx_resBor_dir aid_m edgeOutTysM noPureShr
  exact funSpecPostNested_rs_mainOut_one hpure hback_bm hno_pl_in hno_pb_out hnest_nil
    hloans_in hmut_out hmut_L hctx_resLoan hshr_L hin_loans_nil hout_no_bms
    hbor_fa hresBor_m hpm_in hpm_in_len_orig hpm_out hpm_out_len_orig hps_in hps_out
    hS_sym_old hctx_rem_main hctx_remShr_main hctx_cons_main hctx_edge_main hchild_len
    hreq_main hout_main hedges_out hedges_in hedges_shr_out
    hshrs_perm hall_shrs_perm hS_shrs hS_in hshrs_mem hin_bsr hout_no_bsr hno_triples hr_ns

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valShrNodes_false_of_noLoanShr :
    ∀ {v : Val}, (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) → ∀ ℓ p, ¬ valShrNodes v ℓ p := by
  intro v hno ℓ p
  induction v generalizing p with
  | loanShr ℓ₀ _ _ =>
    have h := hno ℓ₀; simp [Val.containsLoanShr] at h
  | pair a b iha ihb =>
    have ha : ∀ ℓ', a.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.1
    have hb : ∀ ℓ', b.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.2
    rintro (⟨q, _, hq⟩ | ⟨q, _, hq⟩)
    · exact iha ha q hq
    · exact ihb hb q hq
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rintro ⟨q, _, hq⟩
    exact ih hno q hq
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [valShrNodes]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valShrTriples_false_of_noLoanShr :
    ∀ {v : Val}, (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) → ∀ ℓs p ℓ, ¬ valShrTriples v ℓs p ℓ := by
  intro v hno ℓs p ℓ
  induction v with
  | loanShr ℓ₀ _ _ =>
    have h := hno ℓ₀; simp [Val.containsLoanShr] at h
  | pair a b iha ihb =>
    have ha : ∀ ℓ', a.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.1
    have hb : ∀ ℓ', b.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.2
    rintro (h | h)
    · exact iha ha h
    · exact ihb hb h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih hno
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [valShrTriples]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_activeBorrowMutTys_nil {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv → activeBorrowMutTys v = []
  | _, _, _, _, .sym _ _ _ _ _ => rfl
  | _, _, _, _, .pair h₀ h₁ => by
    simp [activeBorrowMutTys, retUnfoldedValMatch_activeBorrowMutTys_nil h₀,
      retUnfoldedValMatch_activeBorrowMutTys_nil h₁]
  | _, _, _, _, .borrowShr _ => rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem to_ownAbsList_pure_facts
    {L L' : Loan → LLBC.Loan} {_S_sym _S_sym' : SymCtx}
    {absIds pipeIds : List AbsId} {fd : FunDecl}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val} {P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {nestedInner : List RegionVar} {outerOf : RegionVar → List RegionVar}
    {borrowsOutOf : RegionVar → List (LLBC.Loan × Ty)}
    (hnested_eq : nestedInner = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (houterOf_eq : outerOf = outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hL_in : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hL_inShrs : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1)
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hno_triples_in : ∀ r ∈ fd.regions, ∀ w ∈ A_in_dir r ++ A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hbor_fa_orig : ∀ r ∈ fd.regions, List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
      (borrowsOutOf r) ((A_in_dir r).flatMap activeBorrowMutTys)) :
    let id_main := fun r => lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0
    let id_pipe := fun r => lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    (∀ r ∈ nestedInner, r ∈ fd.regions) ∧
    (∀ r ∈ nestedInner, ∀ ρ' ∈ outerOf r, ρ' ∈ fd.regions ∧ !nestedInner.contains ρ' = Bool.true) ∧
    (∀ r, (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets))) ∧
    (∀ r, r ≠ staticRegion → (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs)) ∧
    (∀ r, ∀ v ∈ (A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) ∧
    (∀ r, ∀ v ∈ (A_out r).1, activeBorrowMutTys v = []) ∧
    (∀ r, ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false) ∧
    (∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1 ++ (A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
    (∀ r ∈ fd.regions, ∀ e ∈ shrs, e.ρ = r →
      ∀ edgeOutTys noPureShr,
        (RegionAbs.mk (id_main r) [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2)
          (if nestedInner.contains r then [id_pipe r] else []) edgeOutTys noPureShr).containsLoanShr e.ℓ_out = Bool.true) ∧
    (∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false) ∧
    (∀ r ∈ nestedInner, ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      giveBackDataTy? [r] m.τ = some (eraseTyData m.τ)) ∧
    (∀ r ∈ fd.regions, List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      (borrowsOutOf r) ((A_in_dir r).flatMap activeBorrowMutTys)) := by
  intro id_main id_pipe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; rw [hnested_eq] at hr; exact (List.mem_filter.mp hr).1
  · intro r hr ρ' hρ'
    have hr' : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := hnested_eq ▸ hr
    have hne_ni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] :=
      fun h => by rw [h] at hr'; cases hr'
    have hρ'' : ρ' ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r := houterOf_eq ▸ hρ'
    have hp := wellShapedNested2Sig_outer_closed hne_ni hws2 hr' ρ' hρ''
    exact ⟨List.contains_iff_mem.mp hp.1, by rw [hnested_eq, hp.2]; rfl⟩
  · intro r
    have hp := ((hb.shrRets_perm.filter (fun x => x.1 == r)).map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)))
    simpa [shrTokAt, List.filter_append, List.map_append] using hp
  · intro r hr_ns
    have hin_eq : inShrs.map (fun x => (x.1, L' x.2.1, x.2.2)) = inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) := by
      apply List.map_congr_left; intro x hx; rw [hL_inShrs x hx]
    rw [hin_eq]
    have hfilt_eq : (allShrs.filter (·.1 != staticRegion)).filter (fun x => x.1 == r) =
        allShrs.filter (fun x => x.1 == r) := by
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hxr : (x.1 == r) = Bool.true
      · have hx_ne : (x.1 != staticRegion) = Bool.true :=
          bne_iff_ne.mpr ((beq_iff_eq.mp hxr).symm ▸ hr_ns)
        simp [hxr, hx_ne]
      · simp [Bool.eq_false_iff.mpr hxr]
    have hp := ((hperm_all.filter (fun x => x.1 == r)).map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)))
    rw [hfilt_eq] at hp
    simpa [shrTokAt, List.filter_append, List.map_append] using hp
  · intro r v hv ℓ
    rcases (hb.out_mem r v).mp hv with ⟨e, _, _, rfl⟩ | ⟨m, _, _, rfl⟩ <;> rfl
  · intro r v hv
    rcases (hb.out_mem r v).mp hv with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · have hm := hb.shr_match e he
      by_cases hu : e.isUnfolded = Bool.true
      · simp only [hu, ↓reduceIte] at hm
        simp [activeBorrowMutTys, retUnfoldedValMatch_activeBorrowMutTys_nil hm.2.2.2.2]
      · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte] at hm
        rw [hm.1]; dsimp only [activeBorrowMutTys, Val.mkSym]; cases e.τ.hasBorrows <;> rfl
    · rfl
  · intro r p hp
    obtain ⟨σ_p, τ_p, rfl, _⟩ := hb.out_projs_wf r p hp
    exact ⟨rfl, rfl⟩
  · intro r hr w hw ℓs p ℓ
    rcases List.mem_append.mp hw with hw_in | hw_out
    · rw [hA_in_vals r hr] at hw_in
      exact hno_triples_in r hr w hw_in ℓs p ℓ
    · rcases (hb.out_mem r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · have hm := hb.shr_match e he
        by_cases hu : e.isUnfolded = Bool.true
        · simp only [hu, ↓reduceIte] at hm
          have hno := hm.2.2.2.2.valProps.1
          rintro (⟨_, hn⟩ | ht)
          · exact valShrNodes_false_of_noLoanShr hno ℓ p hn
          · exact valShrTriples_false_of_noLoanShr hno ℓs p ℓ ht
        · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte] at hm
          rw [hm.1]; exact valShrTriples_loanShr_mkSym_false e.ℓ_out e.σ e.τ ℓs p ℓ
      · exact valShrTriples_loanMut_false m.ℓ_out m.τ ℓs p ℓ
  · intro r _ e he heρ _ _
    refine regionAbs_containsLoanShr_of_mem_vals (List.mem_append_right _
      ((hb.out_mem r (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he, heρ, rfl⟩))) ?_
    simp [Val.containsLoanShr]
  · intro m hm hnm
    have hmw := hb.mut_wf m hm
    simp only [hnm, ↓reduceIte] at hmw
    exact hmw.2.2.2.1
  · intro r hr m hm hnm hcr
    have hr' : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := hnested_eq ▸ hr
    have hrc := List.all_eq_true.mp hret_child _ hr'
    simp only [Bool.and_eq_true] at hrc
    have hm_in : (m.ℓ_pl, m.τ) ∈ llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc := by
      rw [hb.pipe_llbc r]
      exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [hnm, hcr]⟩, rfl⟩
    exact (nestedChildEraseOk_llbcNestedPendingLoansAt hrc.1.1.2 (m.ℓ_pl, m.τ) hm_in).2.2
  · intro r hr
    suffices hgen : ∀ (kps : List (LLBC.Loan × Ty)) (sls : List (Loan × Ty)),
        List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) kps sls →
        (∀ sl ∈ sls, L' sl.1 = L sl.1) →
        List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) kps sls from
      hgen _ _ (hbor_fa_orig r hr) (hL_in r hr)
    intro kps sls hfa hL_s
    induction hfa with
    | nil => exact .nil
    | @cons kp sl kps sls hhead htail ih =>
      exact .cons ⟨hhead.1.trans (hL_s sl List.mem_cons_self).symm, hhead.2⟩
        (ih (fun sl' hsl' => hL_s sl' (List.mem_cons_of_mem _ hsl')))

end NestedAbsAssembly

end LeanDev.LLBCSharp.IrisWP
