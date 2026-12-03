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
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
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
  | .pendingProjBorrows _ _ _ :: ps | .keyPres _ _ _ :: ps =>
    absProjShrOutputs_mono_symCtx hS ps

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKPNested_congr_LS {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S_sym S_sym' : SymCtx} {ctx' : NestedResCtx GF}
    {projs : List AbsProj} :
    ∀ (slots : List (Loan × Ty)) (hvs : List DataVal),
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false ∧
        absProjKeyPresFor? p.1 projs = none ∧ L' p.1 = L p.1) →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx' projs slots hvs ⊢
        absMutBorrowOutputsWithKPNested (GF := GF) γt L' S_sym' ctx' projs slots hvs
  | [], hvs, _ => by cases hvs <;> exact BI.entails_refl
  | _ :: _, [], _ => BI.entails_refl
  | p :: ps, _ :: hvs', hcond => by
    have h0 := hcond p List.mem_cons_self
    dsimp only [absMutBorrowOutputsWithKPNested]
    rw [h0.2.1]
    simp only [h0.1, Bool.false_eq_true, ↓reduceIte, h0.2.2]
    exact BI.sep_mono BI.entails_refl (absMutBorrowOutputsWithKPNested_congr_LS ps hvs'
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
    {bp : BackClosure Eff} {pureShr : Bool}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {newEdges : List (HandoffEdge GF)}
    {r : RegionVar}
    (hr_ni : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → pureShr = Bool.true)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy fd.paramKeyPreserving = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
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
    (hctx_rem_pipe : ∀ v, ctx'.remAbs (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) v = remAbs r v)
    (hctx_child_outer : ∀ ρ' ∈ fd.regions,
      ¬ (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ' = Bool.true →
      ctx'.childTys (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0) = fd.outerChildDataTysAt ρ')
    (hctx_child_pipe : ctx'.childTys (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) =
      fd.remSlotTysFor r)
    (hctx_slot : ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
      let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
      ctx'.loanChildSlot? m.ℓ_out =
        some (SlotKey.childOut (lookupRegionAbsId? (absIds.zip fd.regions) m.ρ |>.getD 0) idx))
    (hreq_pipe : fracsReq' (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = FracMap.empty)
    (hout_pipe : fracsOut' (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = FracMap.empty)
    (hedges_out : edgesExtraOuts newEdges (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0) = [])
    (hedges_in : (edgesExtraIns newEdges (lookupRegionAbsId? (pipeIds.zip (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)) r |>.getD 0)).Perm
      (((outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ')).map
        fun ρ' => ((lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0), outerChildEdge ρ' r))) :
    let paramTys := fd.params.map Prod.snd
    let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
    let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
    let aid_p := lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    let waits := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
    let A_p : RegionAbs := ⟨aid_p, [r], [], P_in r ++ P_out r, waits, []⟩
    let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.outerChildDataTysAt ρ').length))
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge r
      (llbcNestedPendingLoansListAt r fd.params arg_llbcs)
      outerParents
      (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
      (fd.remSlotTysFor r).length
      bp pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_p) (fracsOut' aid_p) A_p
        (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p) := by
  intro paramTys nestedInner outerOf aid_p waits A_p outerParents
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
      ctx'.childTys (id_main ρ') = fd.outerChildDataTysAt ρ' := fun ρ' hρ' =>
    have ⟨hρ'_o, hρ'_r⟩ := List.mem_filter.mp hρ'
    hctx_child_outer ρ' (by simpa using hρ'_r) (by simpa using (houter_ok ρ' hρ'_o).2)
  have hchild_eq : ((((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      fun ρ' => (ρ', (ctx'.childTys (id_main ρ')).length)).map Prod.snd).sum = (P_out r).length := by
    rw [hb.pipe_eq r, List.length_map]
    exact pipe_out_length_eq_outerChildSum fd hws2 hret_regs hret_child hmut_reg hmut_noself
      hmut_gb hb.outer_child_tys_eq ctx' id_main hr_ni hchild_outer_r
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
    hmut_gb hb.outer_child_tys_eq ctx' id_main hr_ni hchild_outer_r hctx_slot aid_p
    hpipe_in_wf_pure hpend_len_eq (hb.pipe_eq r) (hb.pipe_llbc r)
  have hpipe_ent := concreteAbsInterpPipeG_to_ownAbsEntry (GF := GF) (γt := γt) (M := E) (L := L')
    (S := S') (S_sym := S_sym') (ρ_post := ρ_abs) (ctx' := ctx')
    (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs) (outerChildEdge := outerChildEdge)
    (r := r) (outerParents := (outerOf r).filter (fun ρ' => fd.regions.contains ρ')) (id_main := id_main)
    (A := A_p) (pipe_in := P_in r) (pipe_out := P_out r)
    (pendingLoansIn := llbcNestedPendingLoansListAt r fd.params arg_llbcs)
    (pendingBorrowsOut := llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
    (b_pipe := bp) (pureShr := pureShr) (extraIn := edgesExtraIns newEdges aid_p)
    rfl rfl hwaits_eq hwaits_nd hpure hback_bp hctx_rem_pipe
    (fun p hp => by obtain ⟨ℓ, τ, rfl⟩ := hpipe_in_wf_pure p hp; exact ⟨ℓ, τ, rfl, hctx_resBor_pipe _ hp ℓ τ rfl⟩)
    hpipe_in_slots hpipe_out_wf hpipe_out_len hpipe_out_match
    (by simpa [List.map_map] using hchild_eq)
    (fun tbl pIns hna hlen i hi => by
      have hA_eq : RegionAbs.mk aid_p [r] [] (P_in r ++ P_out r)
          (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map id_main) [] = A_p := by
        dsimp only [A_p]; rw [hwaits_eq]
      have hslot_eq : RegionAbs.allInSlotData ctx'.childTys
          (RegionAbs.mk aid_p [r] [] (P_in r ++ P_out r)
            (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map id_main) []) =
          RegionAbs.allInSlotData ctx'.childTys A_p :=
        congrArg (RegionAbs.allInSlotData ctx'.childTys) hA_eq
      have h := hpend_lk tbl pIns
        (fun e he aid_w hwa j => hna e he aid_w (hA_eq ▸ hwa) j)
        (by rw [← hA_eq] at hlen; exact hlen) i hi
      cases hp : (P_out r)[i] <;> simp only [hp] at h ⊢ <;> try exact h
      exact (congrArg (fun s => lookupPendingLoanInVal ctx' (tbl ++ s.zip pIns) _ _) hslot_eq).symm.trans h)
    hedges_in
  have hchild_tys_eq : (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      fun ρ' => (ρ', (ctx'.childTys (id_main ρ')).length)) = outerParents := by
    apply List.map_congr_left; intro ρ' hρ'; rw [hchild_outer_r ρ' hρ']
  have hrem_len : (ctx'.childTys aid_p).length = (fd.remSlotTysFor r).length := by rw [hctx_child_pipe]
  rw [hreq_pipe, hout_pipe, hedges_out, ← hchild_tys_eq, ← hrem_len]
  exact hpipe_ent


theorem absProjKeyPresFor?_append_no_kp (ℓ : Loan) :
    ∀ (ps₁ ps₂ : List AbsProj), (∀ p ∈ ps₂, p.isKeyPres = Bool.false) →
      absProjKeyPresFor? ℓ (ps₁ ++ ps₂) = absProjKeyPresFor? ℓ ps₁
  | [], [], _ => rfl
  | [], p :: ps₂, hkp => by
    have hp := hkp p List.mem_cons_self
    cases p with
    | keyPres _ _ _ => cases hp
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjKeyPresFor?_append_no_kp ℓ [] ps₂ fun q hq => hkp q (List.mem_cons_of_mem _ hq)
  | p :: ps₁, ps₂, hkp => by
    have ih := absProjKeyPresFor?_append_no_kp ℓ ps₁ ps₂ hkp
    cases p with
    | keyPres ℓ' _ _ =>
      dsimp only [List.cons_append, absProjKeyPresFor?]
      by_cases hbeq : (ℓ' == ℓ) = Bool.true <;> simp [hbeq, ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funSpecPostNested_rs_mainNest_prep
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val} {r : RegionVar}
    (hr_ni : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy fd.paramKeyPreserving = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hslots_split : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) :
    (∀ p ∈ llbcLoansAt r fd.retTy v_ret_llbc, isNestedMutSlot p.2 = Bool.false) ∧
    (∀ kp ∈ llbcBorrowsOutKPListAtNested r fd.paramKeyPreserving 0 fd.params arg_llbcs,
      kp.2.2 = none → isNestedMutSlot kp.2.1 = Bool.false) ∧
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
  have hbor_nn : ∀ kp ∈ llbcBorrowsOutKPListAtNested r fd.paramKeyPreserving 0 fd.params arg_llbcs,
      kp.2.2 = none → isNestedMutSlot kp.2.1 = Bool.false := fun kp hkp _ =>
    noNestedMutUnderRegion_llbcBorrowsOutKPListAtNested (by
      intro q hq; exact List.all_eq_true.mp hrc.1.1.1.2 q.2 (List.mem_map_of_mem hq)) kp hkp
  have hws' := hws2
  have hne_ni : nestedInner.isEmpty = Bool.false := by
    cases hni : nestedInner with
    | nil => change r ∈ nestedInner at hr_ni; rw [hni] at hr_ni; cases hr_ni
    | cons _ _ => rfl
  dsimp only [wellShapedNested2Sig] at hws'
  rw [show nestedInnerRegionsOf fd.regions paramTys fd.retTy = nestedInner from rfl, hne_ni] at hws'
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hws'
  have hinner_r := (List.all_eq_true.mp hws'.1.2 _ hr_ni)
  simp only [Bool.and_eq_true] at hinner_r
  refine ⟨hloans_nn, hbor_nn, ?_, ?_⟩
  · rcases Bool.or_eq_true_iff.mp hinner_r.1.1.2 with hp_empty | hp_nomay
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
      have hn := List.all_eq_true.mp hp_nomay q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1)
      simpa using hn
  · rcases Bool.or_eq_true_iff.mp hinner_r.1.2 with hr_empty | hr_nomay
    · exact .inr (llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil (List.isEmpty_iff.mp hr_empty))
    · exact .inl (llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (by simpa using hr_nomay))

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funSpecPostNested_rs_mainOut_slots_nil
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {A_in_projs P_in : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {r : RegionVar}
    (hr : r ∈ fd.regions)
    (hnf : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.false)
    (hpin : ProjInputsNested r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd)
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
      isNestedMutSlot p.2 = Bool.true → absProjKeyPresFor? p.1 ((A_in r).2 ++ (A_out r).2) = none →
      ctx'.resBor p.1 = resBor (L' p.1)) :
    ∀ aid_m, ∀ p ∈ regionAbsBorrowMutTys
        ⟨aid_m, [r], (A_in r).1 ++ (A_out r).1, (A_in r).2 ++ (A_out r).2, [], []⟩,
      isNestedMutSlot p.2 = Bool.true →
      absProjKeyPresFor? p.1 ((A_in r).2 ++ (A_out r).2) = none →
      ctx'.resBor p.1 = resBor (L' p.1) := fun _aid_m p hp hnm hkp => by
  dsimp only [regionAbsBorrowMutTys] at hp
  rw [hA_in_val, List.flatMap_append, List.flatMap_append] at hp
  rcases List.mem_append.mp hp with hp_in | hp_out
  · rcases List.mem_append.mp hp_in with hp_dir | hp_nest
    · exact hctx_resBor_dir p hp_dir hnm hkp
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
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym projShrOut : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr : Bool}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {extraOutM : List (AbsId × (List DataVal → IProp GF))}
    {extraInM : List (AbsId × (List DataVal → IProp GF))}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false ∧ p.isKeyPres = Bool.false)
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl =>
      kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 projs_in = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
            S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      borrowsOutKP (a_in_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOutKP, kp.2.2 = none → isNestedMutSlot kp.2.1 = Bool.false)
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hpm_nest_len : (a_in_nest.flatMap activeBorrowMutTys).length = projMutOut_nestConc.length)
    (hpm_nest_wf : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.false ∧ absProjKeyPresFor? p.1 projs_in = none)
    (hL_nest : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
      (projMutOut_dir ++ projMutOut_nestSym).length)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (harg_pm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx' (projs_in ++ projs_out)
          (a_in_nest.flatMap activeBorrowMutTys) hvs)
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
    (hctx_rem_pipe : ∀ v, ctx'.remAbs aid_p v = remAbs r v)
    (hctx_rem_main : ∀ v, ctx'.remAbs aid_m v = iprop(emp))
    (hctx_child_main_in : ctx'.childTys aid_m = [])
    (hrem_len : (ctx'.childTys aid_p).length = remLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = [])
    (hedges_in : extraInM = [])
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] ((a_in_dir ++ a_in_nest) ++ a_out_vals) (projs_in ++ projs_out) [aid_p] []).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ (a_in_dir ++ a_in_nest) ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    let A_m : RegionAbs := ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [aid_p], []⟩
    ConcreteAbsInterpMainNestedG γt E remAbs r
      loansIn projMutIn projShrIn remLen
      borrowsOutKP projMutOut projShrOut
      (shrTokAt r shrRets) (shrTokAt r allShrs)
      bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m extraOutM extraInM := by
  intro A_m
  subst hreq_main hout_main hedges_out hedges_in hrem_len
  have hpm_nest : ∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsWithKPNested (GF := GF) γt L' S_sym' ctx' (projs_in ++ projs_out)
          (a_in_nest.flatMap activeBorrowMutTys) hvs := fun hvs hlen => by
    refine (harg_pm_nest hvs hlen).trans (absMutBorrowOutputsWithKPNested_congr_LS _ hvs fun p hp => ?_)
    have hsub := hpm_nest_wf p hp
    have hkp_eq : absProjKeyPresFor? p.1 (projs_in ++ projs_out) = none := by
      rw [absProjKeyPresFor?_append_no_kp p.1 projs_in projs_out fun q hq => (hno_pb_out q hq).2.2]
      exact hsub.2
    exact ⟨hsub.1, hkp_eq, hL_nest p hp⟩
  have hpm_out : ∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym' projs_in hvs := fun hvs hlen =>
    (harg_pm_out hvs hlen).trans (absProjMutOutputs_mono_symCtx hS_sym_old projs_in hvs)
  have hps_out : rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr γt r projShrOut ⊢ absProjShrOutputs γt S_sym' projs_in :=
    harg_ps_out.trans (absProjShrOutputs_mono_symCtx hS_sym_old projs_in)
  have hmn_ent := concreteAbsInterpMainNestedG_to_ownAbsEntry (GF := GF) (γt := γt) (M := E)
    (L' := L') (S' := S') (S_sym' := S_sym') (ρ_post := ρ_abs) (ctx' := ctx')
    (remAbs := remAbs) (r := r) (id_pipe := aid_p) (A := A_m)
    (a_out_vals := a_out_vals) (ps_dir := a_in_dir) (ps_nest := a_in_nest)
    (projs_in := projs_in) (projs_out := projs_out)
    (loansIn := loansIn) (projMutIn := projMutIn) (projShrIn := projShrIn)
    (borrowsOutKP := borrowsOutKP) (projMutOut := projMutOut) (projShrOut := projShrOut)
    (projMutOut_dir := projMutOut_dir) (projMutOut_nestConc := projMutOut_nestConc) (projMutOut_nestSym := projMutOut_nestSym)
    (shrRets_l := shrRets) (shrArgs_l := allShrs)
    (muts := muts) (shrs := shrs) (symBs := symBs) (inShrs := inShrs) (symShrs := symShrs)
    (b_main := bm) (pureShr := pureShr)
    rfl rfl rfl hpure hback_bm
    hctx_rem_pipe hctx_rem_main hctx_child_main_in hno_pl_in hno_pb_out hloans_in
    hloans_nn hmut_out hmut_L hshr_L hin_loans_nil hout_no_bms hbor_fa hbor_nn
    hpm_out_eq hno_mix_in hpm_nest_len hpm_out_len hpm_nest
    hpm_in hpm_in_len hpm_out hret_ps_in hps_out hshrs_perm hall_shrs_perm
    (fun e he _ => ⟨e.hv, hS_shrs e he⟩) (fun x hx _ => hS_in x hx) hshrs_mem hin_bsr hout_no_bsr
  have htri : (emp : IProp GF) ⊢ TriplesAddrAgree L' S' (NestedShrTriple A_m.vals) :=
    triplesAddrAgree_empty_of_no_triples (GF := GF) (L' := L') (S' := S') hno_triples
  exact BI.entails_trans BI.emp_sep.2 (BI.entails_trans (BI.sep_mono htri BI.entails_refl) hmn_ent)

theorem funSpecPostNested_rs_mainOut_one
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m childLen : AbsId} {waitingInners : List RegionVar} {id_pipe : RegionVar → AbsId}
    {a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr : Bool}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {extraOutM : List (AbsId × (List DataVal → IProp GF))}
    {extraInM : List (AbsId × (List DataVal → IProp GF))}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false ∧ p.isKeyPres = Bool.false)
    (hnest_nil : a_in_nest.flatMap activeBorrowMutTys = [])
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl =>
      kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 projs_in = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
            S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      borrowsOutKP (a_in_dir.flatMap activeBorrowMutTys))
    (hresBor_m : ∀ p ∈ regionAbsBorrowMutTys
        ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [], []⟩,
      isNestedMutSlot p.2 = Bool.true → absProjKeyPresFor? p.1 (projs_in ++ projs_out) = none →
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
    (hctx_rem_main : ∀ v, ctx'.remAbs aid_m v = iprop(emp))
    (hchild_len : (ctx'.childTys aid_m).length = childLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = waitingInners.map (fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)))
    (hedges_in : extraInM = [])
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] ((a_in_dir ++ a_in_nest) ++ a_out_vals) (projs_in ++ projs_out) [] []).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ (a_in_dir ++ a_in_nest) ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    let A_m : RegionAbs := ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [], []⟩
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge r waitingInners
      loansIn projMutIn projShrIn borrowsOutKP projMutOut projShrOut
      (shrTokAt r shrRets) (shrTokAt r allShrs) childLen bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m extraOutM extraInM := by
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
    (r := r) (waitingInners := waitingInners) (id_pipe := id_pipe) (A := A_m)
    (projs_in := projs_in) (projs_out := projs_out)
    (ps_dir := a_in_dir) (ps_nest := a_in_nest) (a_out_vals := a_out_vals)
    (muts := muts) (shrs := shrs) (symBs := symBs) (inShrs := inShrs) (symShrs := symShrs)
    (shrArgs_l := allShrs) (shrRets_l := shrRets)
    (borrowsOutKP := borrowsOutKP) (loansIn := loansIn) (projMutIn := projMutIn) (projShrIn := projShrIn)
    (projMutOut := projMutOut) (projShrOut := projShrOut)
    (b_main := bm) (pureShr := pureShr)
    rfl rfl rfl hpure hback_bm
    hctx_rem_main hno_pl_in hno_pb_out hnest_nil hloans_in
    hmut_out hmut_L hctx_resLoan hshr_L hin_loans_nil hout_no_bms
    hbor_fa hresBor_m hpm_in hpm_in_len hpm_out hpm_out_len hps_in hps_out
    hshrs_perm hall_shrs_perm (fun e he _ => ⟨e.hv, hS_shrs e he⟩) (fun x hx _ => hS_in x hx)
    hshrs_mem hin_bsr hout_no_bsr
  have htri : (emp : IProp GF) ⊢ TriplesAddrAgree L' S' (NestedShrTriple A_m.vals) :=
    triplesAddrAgree_empty_of_no_triples (GF := GF) (L' := L') (S' := S') hno_triples
  exact BI.entails_trans BI.emp_sep.2 (BI.entails_trans (BI.sep_mono htri BI.entails_refl) hon_ent)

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
    {bp : BackClosure Eff} {pureShr : Bool}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {nestedInner : List RegionVar} {outerOf : RegionVar → List RegionVar}
    {newEdges : List (HandoffEdge GF)} {r : RegionVar}
    (hnested_eq : nestedInner = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (houterOf_eq : outerOf = outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
    (hr_ni : r ∈ nestedInner)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → pureShr = Bool.true)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy fd.paramKeyPreserving = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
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
    (hctx_rem_pipe : ∀ v, ctx'.remAbs (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) v = remAbs r v)
    (hctx_child_outer : ∀ ρ' ∈ fd.regions, ¬ nestedInner.contains ρ' = Bool.true →
      ctx'.childTys (lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0) = fd.outerChildDataTysAt ρ')
    (hctx_child_pipe : ctx'.childTys (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = fd.remSlotTysFor r)
    (hctx_slot : ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
      let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
      ctx'.loanChildSlot? m.ℓ_out = some (SlotKey.childOut (lookupRegionAbsId? (absIds.zip fd.regions) m.ρ |>.getD 0) idx))
    (hreq_pipe : fracsReq' (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = FracMap.empty)
    (hout_pipe : fracsOut' (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = FracMap.empty)
    (hedges_out : edgesExtraOuts newEdges (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0) = [])
    (hedges_in : (edgesExtraIns newEdges (lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0)).Perm
      (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
        fun ρ' => ((lookupRegionAbsId? (absIds.zip fd.regions) ρ' |>.getD 0), outerChildEdge ρ' r))) :
    let aid_p := lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    let waits := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
    let A_p : RegionAbs := ⟨aid_p, [r], [], P_in r ++ P_out r, waits, []⟩
    let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.outerChildDataTysAt ρ').length))
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge r
      (llbcNestedPendingLoansListAt r fd.params arg_llbcs)
      outerParents
      (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
      (fd.remSlotTysFor r).length
      bp pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_p) (fracsOut' aid_p) A_p
        (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p) := by
  subst hnested_eq houterOf_eq
  exact funSpecPostNested_rs_pipe_one hr_ni hpure hws2 hret_child hret_regs hndR hlenA hinjM
    houter_ok hback_bp hb hmut_reg hmut_noself hmut_gb hL_pipe_in hpipe_in_slots_L hpipe_in_wf
    hctx_resBor_pipe hctx_resLoan hctx_rem_pipe hctx_child_outer hctx_child_pipe hctx_slot
    hreq_pipe hout_pipe hedges_out hedges_in

theorem to_ownAbsList_mainNest_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m aid_p remLen : AbsId}
    {a_in_vals a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutInDir projMutInNest projShrInDir projShrInNest : List (Ty × LLBC.Val)}
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOutDir projMutOutNestConc projMutOutNestSym projMutOutNest : List (Ty × LLBC.Val)}
    {projShrOutDir projShrOutNest : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr : Bool}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {extraOutM extraInM : List (AbsId × (List DataVal → IProp GF))}
    (hA_r : a_in_vals = a_in_dir ++ a_in_nest)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false ∧ p.isKeyPres = Bool.false)
    (hloans_in : loansIn = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hloans_nn : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hmut_out : a_out_vals.flatMap activeLoanMutTys = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ))
    (hmut_L : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hshr_L : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hin_loans_nil : ∀ v ∈ a_in_dir ++ a_in_nest, activeLoanMutTys v = [])
    (hout_no_bms : ∀ v ∈ a_out_vals, activeBorrowMutTys v = [])
    (hbor_fa : List.Forall₂ (fun kp sl =>
      kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 projs_in = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
            S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      borrowsOutKP (a_in_dir.flatMap activeBorrowMutTys))
    (hbor_nn : ∀ kp ∈ borrowsOutKP, kp.2.2 = none → isNestedMutSlot kp.2.1 = Bool.false)
    (hslots_split : projMutOutNest = projMutOutNestConc ++ projMutOutNestSym)
    (hno_mix_in : projMutOutDir = [] ∨ projMutOutNest = [])
    (hno_mix_out : projMutInDir = [] ∨ projMutInNest = [])
    (hpm_nest_len : (a_in_nest.flatMap activeBorrowMutTys).length = projMutOutNestConc.length)
    (hpm_nest_wf : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.false ∧ absProjKeyPresFor? p.1 projs_in = none)
    (hL_nest : ∀ p ∈ a_in_nest.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hpm_out_len : (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
      (projMutOutDir ++ projMutOutNestSym).length)
    (hpm_in_len : (projs_out.filterMap AbsProj.projLoansSlotData?).length =
      (projMutInDir ++ projMutInNest).length)
    (harg_pm_nest : ∀ hvs, hvs.length = projMutOutNestConc.length →
      concreteProjMut (GF := GF) γt r projMutOutNestConc hvs ⊢
        absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx' (projs_in ++ projs_out)
          (a_in_nest.flatMap activeBorrowMutTys) hvs)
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
    (hctx_rem_pipe : ∀ v, ctx'.remAbs aid_p v = remAbs r v)
    (hctx_rem_main : ∀ v, ctx'.remAbs aid_m v = iprop(emp))
    (hctx_child_main_in : ctx'.childTys aid_m = [])
    (hrem_len : (ctx'.childTys aid_p).length = remLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = []) (hedges_in : extraInM = [])
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] (a_in_vals ++ a_out_vals) (projs_in ++ projs_out) [aid_p] []).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ a_in_vals ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    let A_m : RegionAbs := ⟨aid_m, [r], a_in_vals ++ a_out_vals, projs_in ++ projs_out, [aid_p], []⟩
    ConcreteAbsInterpMainNestedG γt E remAbs r
      loansIn (projMutInDir ++ projMutInNest) (projShrInDir ++ projShrInNest) remLen
      borrowsOutKP (projMutOutDir ++ projMutOutNest) (projShrOutDir ++ projShrOutNest)
      (shrTokAt r shrRets) (shrTokAt r allShrs) bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m extraOutM extraInM := by
  subst hA_r
  exact funSpecPostNested_rs_mainNest_one hpure hback_bm hno_pl_in hno_pb_out hloans_in hloans_nn
    hmut_out hmut_L hshr_L hin_loans_nil hout_no_bms hbor_fa hbor_nn
    (congrArg (projMutOutDir ++ ·) hslots_split) (by rw [← hslots_split]; exact hno_mix_in)
    hpm_nest_len hpm_nest_wf hL_nest hpm_out_len hpm_in_len harg_pm_nest
    (fun hvs hlen => hret_pm_in hno_mix_out hvs hlen) harg_pm_out hret_ps_in harg_ps_out
    hS_sym_old hctx_rem_pipe hctx_rem_main hctx_child_main_in hrem_len hreq_main hout_main
    hedges_out hedges_in hshrs_perm hall_shrs_perm hS_shrs hS_in hshrs_mem hin_bsr hout_no_bsr
    hno_triples

theorem to_ownAbsList_mainOut_br
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReqM fracsOutM : FracMap}
    {r : RegionVar} {aid_m childLen : AbsId} {waitingInners : List RegionVar} {id_pipe : RegionVar → AbsId}
    {a_in_vals a_in_dir a_in_nest a_out_vals : List Val}
    {projs_in projs_out : List AbsProj}
    {loansIn : List (LLBC.Loan × Ty)} {projMutInDir projMutInNest projShrInDir projShrInNest : List (Ty × LLBC.Val)}
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOutDir projMutOutNestSym : List (Ty × LLBC.Val)}
    {projShrOutDir projShrOutNest : List (Ty × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {bm : BackClosure Eff} {pureShr : Bool}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {extraOutM extraInM : List (AbsId × (List DataVal → IProp GF))}
    (hA_r : a_in_vals = a_in_dir ++ a_in_nest)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → pureShr = Bool.true)
    (hback_bm : ρ_abs.getBack aid_m = some bm)
    (hno_pl_in : ∀ p ∈ projs_in, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false)
    (hno_pb_out : ∀ p ∈ projs_out, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false ∧ p.isKeyPres = Bool.false)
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
    (hbor_fa : List.Forall₂ (fun kp sl =>
      kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 projs_in = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
            S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      borrowsOutKP (a_in_dir.flatMap activeBorrowMutTys))
    (hctx_resBor_dir : ∀ p ∈ a_in_dir.flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.true → absProjKeyPresFor? p.1 (projs_in ++ projs_out) = none →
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
    (hctx_rem_main : ∀ v, ctx'.remAbs aid_m v = iprop(emp))
    (hchild_len : (ctx'.childTys aid_m).length = childLen)
    (hreq_main : fracsReqM = shrFoldNested ((shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_main : fracsOutM = shrFoldNested (inShrs.filter (fun x => x.1 == r)))
    (hedges_out : extraOutM = waitingInners.map (fun ρ_in => (id_pipe ρ_in, outerChildEdge r ρ_in)))
    (hedges_in : extraInM = [])
    (hshrs_perm : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)))
    (hall_shrs_perm : (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs))
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_in : ∀ x ∈ inShrs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hshrs_mem : ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk aid_m [r] (a_in_vals ++ a_out_vals) (projs_in ++ projs_out) [] []).containsLoanShr e.ℓ_out = Bool.true)
    (hin_bsr : ∀ ℓ, ((a_in_dir ++ a_in_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hout_no_bsr : ∀ v ∈ a_out_vals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false)
    (hno_triples : ∀ w ∈ a_in_vals ++ a_out_vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    let A_m : RegionAbs := ⟨aid_m, [r], a_in_vals ++ a_out_vals, projs_in ++ projs_out, [], []⟩
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge r waitingInners
      loansIn projMutInDir projShrInDir borrowsOutKP projMutOutDir projShrOutDir
      (shrTokAt r shrRets) (shrTokAt r allShrs) childLen bm pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' fracsReqM fracsOutM A_m extraOutM extraInM := by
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
      ⟨aid_m, [r], (a_in_dir ++ a_in_nest) ++ a_out_vals, projs_in ++ projs_out, [], []⟩,
      isNestedMutSlot p.2 = Bool.true → absProjKeyPresFor? p.1 (projs_in ++ projs_out) = none →
      ctx'.resBor p.1 = resBor (L' p.1) := by
    let A_in' : RegionVar → List Val × List AbsProj := fun _ => (a_in_dir ++ a_in_nest, projs_in)
    let A_out' : RegionVar → List Val × List AbsProj := fun _ => (a_out_vals, projs_out)
    exact funSpecPostNested_rs_mainOut_resBor_m (A_in := A_in') (A_out := A_out')
      (A_in_dir := fun _ => a_in_dir) (A_in_nest := fun _ => a_in_nest)
      rfl hnest_nil hout_no_bms hctx_resBor_dir aid_m
  exact funSpecPostNested_rs_mainOut_one hpure hback_bm hno_pl_in hno_pb_out hnest_nil
    hloans_in hmut_out hmut_L hctx_resLoan hshr_L hin_loans_nil hout_no_bms
    hbor_fa hresBor_m hpm_in hpm_in_len_orig hpm_out hpm_out_len_orig hps_in hps_out
    hS_sym_old hctx_rem_main hchild_len hreq_main hout_main hedges_out hedges_in
    hshrs_perm hall_shrs_perm hS_shrs hS_in hshrs_mem hin_bsr hout_no_bsr hno_triples

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem to_ownAbsList_pure_facts
    {L L' : Loan → LLBC.Loan} {S_sym S_sym' : SymCtx}
    {absIds pipeIds : List AbsId} {fd : FunDecl}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val} {P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN}
    {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {nestedInner : List RegionVar} {outerOf : RegionVar → List RegionVar}
    {borrowsOutKPOf : RegionVar → List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    (hnested_eq : nestedInner = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (houterOf_eq : outerOf = outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy fd.paramKeyPreserving = Bool.true)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hb : RetOutBundleNested fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hL_in : ∀ r ∈ fd.regions, ∀ p ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hL_inShrs : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1)
    (hS_sym_old : ∀ σ r_old, S_sym σ = some r_old → S_sym' σ = some r_old)
    (hperm_all : allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hno_triples_in : ∀ r ∈ fd.regions, ∀ w ∈ A_in_dir r ++ A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hbor_fa_orig : ∀ r ∈ fd.regions, List.Forall₂ (fun kp sl =>
      kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 (A_in r).2 = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 (A_in r).2 = some (σ_old, sl.2) ∧
            S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      (borrowsOutKPOf r) ((A_in_dir r).flatMap activeBorrowMutTys)) :
    let id_main := fun r => lookupRegionAbsId? (absIds.zip fd.regions) r |>.getD 0
    let id_pipe := fun r => lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
    (∀ r ∈ nestedInner, r ∈ fd.regions) ∧
    (∀ r ∈ nestedInner, ∀ ρ' ∈ outerOf r, ρ' ∈ fd.regions ∧ !nestedInner.contains ρ' = Bool.true) ∧
    (∀ r, (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets))) ∧
    (∀ r, (shrTokAt r allShrs).Perm
      (shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) ++ shrTokAt r symShrs)) ∧
    (∀ r, ∀ v ∈ (A_out r).1, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
    (∀ r, ∀ v ∈ (A_out r).1, activeBorrowMutTys v = []) ∧
    (∀ r, ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false ∧ p.isPending = Bool.false ∧ p.isKeyPres = Bool.false) ∧
    (∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1 ++ (A_out r).1, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) ∧
    (∀ r ∈ fd.regions, ∀ e ∈ shrs, e.ρ = r →
      (RegionAbs.mk (id_main r) [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2)
        (if nestedInner.contains r then [id_pipe r] else []) []).containsLoanShr e.ℓ_out = Bool.true) ∧
    (∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false) ∧
    (∀ r ∈ nestedInner, ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      giveBackDataTy? [r] m.τ = some (eraseTyData m.τ)) ∧
    (∀ r ∈ fd.regions, List.Forall₂ (fun kp sl =>
      kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 (A_in r).2 = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 (A_in r).2 = some (σ_old, sl.2) ∧
            S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      (borrowsOutKPOf r) ((A_in_dir r).flatMap activeBorrowMutTys)) := by
  intro id_main id_pipe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; rw [hnested_eq] at hr; exact (List.mem_filter.mp hr).1
  · intro r hr ρ' hρ'
    have hws' := hws2
    dsimp only [wellShapedNested2Sig] at hws'
    have hr' : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := hnested_eq ▸ hr
    have hne_ni : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by
      cases hni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy with
      | nil => rw [hni] at hr'; cases hr'
      | cons _ _ => rfl
    rw [hne_ni] at hws'
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hws'
    have hws_r := List.all_eq_true.mp hws'.1.2 _ hr'
    simp only [Bool.and_eq_true] at hws_r
    have hρ'' : ρ' ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r := houterOf_eq ▸ hρ'
    have hp := List.all_eq_true.mp hws_r.1.1.1.1.1 ρ' hρ''
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hp
    exact ⟨hp.1, by rw [hnested_eq]; exact hp.2⟩
  · intro r
    have hp := ((hb.shrRets_perm.filter (fun x => x.1 == r)).map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)))
    simpa [shrTokAt, List.filter_append, List.map_append] using hp
  · intro r
    have hin_eq : inShrs.map (fun x => (x.1, L' x.2.1, x.2.2)) = inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) := by
      apply List.map_congr_left; intro x hx; rw [hL_inShrs x hx]
    rw [hin_eq]
    have hp := ((hperm_all.filter (fun x => x.1 == r)).map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)))
    simpa [shrTokAt, List.filter_append, List.map_append] using hp
  · intro r v hv ℓ
    rcases (hb.out_mem r v).mp hv with ⟨e, _, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · simp only [Val.containsBorrowShrRes]; dsimp only [Val.mkSym]; cases e.τ.hasBorrows <;> rfl
    · rfl
  · intro r v hv
    rcases (hb.out_mem r v).mp hv with ⟨e, _, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · dsimp only [Val.mkSym]; cases e.τ.hasBorrows <;> rfl
    · rfl
  · intro r p hp
    obtain ⟨σ_p, τ_p, rfl, _⟩ := hb.out_projs_wf r p hp
    exact ⟨rfl, rfl, rfl⟩
  · intro r hr w hw ℓs p ℓ
    rcases List.mem_append.mp hw with hw_in | hw_out
    · rw [hA_in_vals r hr] at hw_in
      exact hno_triples_in r hr w hw_in ℓs p ℓ
    · rcases (hb.out_mem r w).mp hw_out with ⟨e, _, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · exact valShrTriples_loanShr_mkSym_false e.ℓ_out e.σ e.τ ℓs p ℓ
      · exact valShrTriples_loanMut_false m.ℓ_out m.τ ℓs p ℓ
  · intro r _ e he heρ
    refine regionAbs_containsLoanShr_of_mem_vals (List.mem_append_right _
      ((hb.out_mem r (.loanShr e.ℓ_out (Val.mkSym e.σ e.τ))).mpr (.inl ⟨e, he, heρ, rfl⟩))) ?_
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
    suffices hgen : ∀ (kps : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))) (sls : List (Loan × Ty)),
        List.Forall₂ (fun kp sl =>
          kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
          match kp.2.2 with
          | none => absProjKeyPresFor? sl.1 (A_in r).2 = none
          | some (v_in_l, shr_in) =>
              ∃ σ_old r_old, absProjKeyPresFor? sl.1 (A_in r).2 = some (σ_old, sl.2) ∧
                S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in) kps sls →
        (∀ sl ∈ sls, L' sl.1 = L sl.1) →
        List.Forall₂ (fun kp sl =>
          kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
          match kp.2.2 with
          | none => absProjKeyPresFor? sl.1 (A_in r).2 = none
          | some (v_in_l, shr_in) =>
              ∃ σ_old r_old, absProjKeyPresFor? sl.1 (A_in r).2 = some (σ_old, sl.2) ∧
                S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in) kps sls from
      hgen _ _ (hbor_fa_orig r hr) (hL_in r hr)
    intro kps sls hfa hL_s
    induction hfa with
    | nil => exact .nil
    | @cons kp sl kps sls hhead htail ih =>
      refine .cons ⟨hhead.1.trans (hL_s sl List.mem_cons_self).symm, hhead.2.1, ?_⟩
        (ih (fun sl' hsl' => hL_s sl' (List.mem_cons_of_mem _ hsl')))
      cases hkp : kp.2.2 with
      | none => rw [hkp] at hhead; exact hhead.2.2
      | some p =>
        rw [hkp] at hhead
        obtain ⟨σ_old, r_old, h1, h2, h3, h4⟩ := hhead.2.2
        exact ⟨σ_old, r_old, h1, hS_sym_old σ_old r_old h2, h3, h4⟩

end NestedAbsAssembly

end LeanDev.LLBCSharp.IrisWP
