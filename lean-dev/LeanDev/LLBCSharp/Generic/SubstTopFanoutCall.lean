import LeanDev.LLBCSharp.Generic.SubstTopFanout
import LeanDev.LLBCSharp.Generic.SubstPanicFanout
import LeanDev.LLBCSharp.Generic.SubstGInstSigFanoutFinal

/-!
# Multi-Region Fan-Out Generic Instantiation with `.callSymbolic` (`SubstTopFanoutCall.lean`)

Extends `SubstTopFanout.lean` with full `.callSymbolic` lowering under arbitrary
multi-region fan-out (`ValidTySubstMulti`), wiring `gInstSig_substFanout_liftNoPureShr`
and `gInstSig_erasedAbsEmptyVals_fanout` (`SubstGInstSigFanoutFinal.lean`) into both:
1. Flat Stage 1a calls (`SymEvalStmtITree.callSymbolic` when `nestedInnerRegionsDagOf = []`), and
2. DAG Stage 2b calls (`SymEvalStmtITree.callSymbolicDag` when `nestedInnerRegionsDagOf ≠ []`).

Lifts the resulting mutual `SymEvalStmtGen` / `SymEvalContGen` lowering through `taintAbsIds`
(`TaintFloor.taintAbsIds_symEvalStmtITree`), keeping caller taint (`g_ids`, `b`) and any forced
`noPureShr := true` callee taint (`b_call = true` when `fd.hasMutSignature = true`) cleanly
disjoint from freshly pushed call abstractions.

Exports:
- `symEvalStmtGen_callSymbolic_fanout_lower`
- `symEvalStmtGen_validFanoutCall`
- `borrowChecksSemDag_of_genDeriv_dag_fanout_call_with`
- `borrowChecksSafeNested_of_genDeriv_dag_fanout_call_with`
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree
open SubstGInstSigFanout (ExplicitRegScoped ScopedReg tvarSymProjOk noNestBeforeDirDagList
  noDeepAdtShrGenAt implicitRegsGen_nodup_of_uniq mem_implicitRegsGen_iff
  nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil)

/-! ## Section 1: `GInstSig` `FanoutStmtInv` Preservation & `.callSymbolic` Lowering -/

private theorem find?_zip_fst_mem_call {α β : Type _} [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length) {r : β} (hr : r ∈ ys) :
    ∃ id ∈ xs, ((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst = some id := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => cases hr | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.zip_cons_cons, List.find?_cons]
      by_cases hry : y == r
      · simp [hry]
      · simp only [hry]
        have hr' : r ∈ ys := by
          rcases List.mem_cons.mp hr with rfl | htl
          · exact absurd (beq_self_eq_true r) hry
          · exact htl
        obtain ⟨id, hid, hfind⟩ := ih hlen hr'
        exact ⟨id, List.mem_cons_of_mem x hid, hfind⟩

private theorem find?_zip_main_mem_call {absIds mainImpIds : List LLBCSharp.AbsId}
    {regions imps : List LLBC.RegionVar}
    (hlenAbs : absIds.length = regions.length) (hlenImp : mainImpIds.length = imps.length)
    {r : LLBC.RegionVar} (hr : r ∈ regions ++ imps) :
    ((absIds.zip regions ++ mainImpIds.zip imps).find? (fun p => p.2 == r)).map Prod.fst ∈
      ((absIds ++ mainImpIds).map some) := by
  have hzip : absIds.zip regions ++ mainImpIds.zip imps = (absIds ++ mainImpIds).zip (regions ++ imps) :=
    (List.zip_append hlenAbs).symm
  have hlen : (absIds ++ mainImpIds).length = (regions ++ imps).length := by
    simp [hlenAbs, hlenImp]
  obtain ⟨id, hid, hfind⟩ := find?_zip_fst_mem_call hlen hr
  rw [hzip, hfind]
  exact List.mem_map.mpr ⟨id, hid, rfl⟩

private theorem gInstSig_absIds_mem_and_nodup {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r) :
    (∀ B ∈ newAbs, Ω.FreshAbsId B.absId) ∧
    (newAbs.map GRegionAbs.absId).Nodup := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs _htyped
      _hin _hout _hshrValid _hdisjOut _hretValTy _hprojPart _hopaqueRet _hself _hws2 _hord hnewAbs _hΩ'
      hstaticId _hnoStaticReg _hnoImpStatic _hparamShape _hretShape =>
    let regions := sig.regions.map regMap
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    have hnd_all : allRegs.Nodup := by
      rw [List.nodup_append]
      refine ⟨hnodupRegs, implicitRegsGen_nodup_of_uniq himp_uniq htp_nodup, fun r hr r' hr' heq => ?_⟩
      subst heq
      obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hr'
      exact (hreg_disj r hr).1 tp htp himp_r
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let pipePairs := pipeIds.zip nestedRegs
    have hid_main_mem : ∀ r ∈ allRegs,
        ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ mainImpIds ∧
        (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some (((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0) := fun r hr => by
      rcases List.mem_map.mp (find?_zip_main_mem_call hlenAbs hlenImp hr) with ⟨id, hid, heq⟩
      exact ⟨heq ▸ hid, by rw [← heq]; rfl⟩
    have hid_pipe_mem : ∀ r ∈ nestedRegs,
        ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ pipeIds ∧
        (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some (((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0) := fun r hr => by
      obtain ⟨id, hid, hfind⟩ := find?_zip_fst_mem_call hlenPipe hr
      exact ⟨by rw [hfind]; exact hid, by rw [hfind]; rfl⟩
    have hbuild_mem_ids : ∀ B ∈ buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack)),
        B.absId ∈ absIds ++ pipeIds ++ mainImpIds := by
      intro B hB
      rw [buildCallAbsList, List.mem_flatMap] at hB
      rcases hB with ⟨r, hr, hmem⟩; dsimp only at hmem; split at hmem
      · rw [List.mem_singleton] at hmem; subst hmem
        rcases List.mem_append.mp (hid_main_mem r hr).1 with ha | hi
        · exact List.mem_append_left _ (List.mem_append_left _ ha)
        · exact List.mem_append_right _ hi
      · next hne =>
        have hr_nest : r ∈ nestedRegs := List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _ (hid_pipe_mem r hr_nest).1)
        · rcases List.mem_append.mp (hid_main_mem r hr).1 with ha | hi
          · exact List.mem_append_left _ (List.mem_append_left _ ha)
          · exact List.mem_append_right _ hi
    have hfresh_B : ∀ B ∈ newAbs, Ω.FreshAbsId B.absId := by
      intro B hB
      rw [hnewAbs, List.mem_append] at hB
      rcases hB with hB | hB
      · exact hfreshAbs _ (hbuild_mem_ids B hB)
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
        exact hstaticId.2
    refine ⟨hfresh_B, ?_⟩
    have hnd_main : (absIds ++ mainImpIds).Nodup := by
      rw [List.nodup_append] at hnodupAbs ⊢; have h1 := List.nodup_append.mp hnodupAbs.1
      exact ⟨h1.1, hnodupAbs.2.1, fun a ha b hb => hnodupAbs.2.2 a (List.mem_append_left _ ha) b hb⟩
    have hnd_pipe : pipeIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodupAbs).1).2.1
    have hdisj_pm : ∀ id_p ∈ pipeIds, ∀ id_m ∈ absIds ++ mainImpIds, id_p ≠ id_m := by
      rintro id_p hp id_m hm rfl; rw [List.nodup_append] at hnodupAbs; have h1 := List.nodup_append.mp hnodupAbs.1
      rcases List.mem_append.mp hm with ha | hi
      · exact h1.2.2 id_p ha id_p hp rfl
      · exact hnodupAbs.2.2 id_p (List.mem_append_right _ hp) id_p hi rfl
    have hfind_zip_inj : ∀ {α β : Type _} [BEq β] [LawfulBEq β] {xs : List α} {ys : List β},
        xs.Nodup → xs.length = ys.length → ∀ {r₁ r₂ : β}, r₁ ∈ ys → r₂ ∈ ys →
          ((xs.zip ys).find? (fun p => p.2 == r₁)).map Prod.fst =
          ((xs.zip ys).find? (fun p => p.2 == r₂)).map Prod.fst → r₁ = r₂ := by
      intro α β _ _ xs ys hnd hlen r₁ r₂ hr₁ hr₂ heq
      induction xs generalizing ys with
      | nil => cases ys with | nil => cases hr₁ | cons => simp at hlen
      | cons x xs ih =>
        cases ys with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.nodup_cons, List.length_cons, Nat.succ.injEq] at hnd hlen
          rw [List.zip_cons_cons, List.find?_cons, List.find?_cons] at heq
          by_cases h1 : y == r₁ <;> by_cases h2 : y == r₂
          · exact (beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)
          · simp only [h1, h2, Option.map_some] at heq
            have hr₂' : r₂ ∈ ys := (List.mem_cons.mp hr₂).resolve_left (fun h => h2 (h ▸ beq_self_eq_true r₂))
            obtain ⟨id₂, hid₂, hfind₂⟩ := find?_zip_fst_mem_call hlen hr₂'
            rw [hfind₂] at heq; cases heq; exact absurd hid₂ hnd.1
          · simp only [h1, h2, Option.map_some] at heq
            have hr₁' : r₁ ∈ ys := (List.mem_cons.mp hr₁).resolve_left (fun h => h1 (h ▸ beq_self_eq_true r₁))
            obtain ⟨id₁, hid₁, hfind₁⟩ := find?_zip_fst_mem_call hlen hr₁'
            rw [hfind₁] at heq; cases heq; exact absurd hid₁ hnd.1
          · simp only [h1, h2] at heq
            exact ih hnd.2 hlen ((List.mem_cons.mp hr₁).resolve_left (fun h => h1 (h ▸ beq_self_eq_true r₁)))
              ((List.mem_cons.mp hr₂).resolve_left (fun h => h2 (h ▸ beq_self_eq_true r₂))) heq
    have hinj_main : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs,
        ((mainPairs.find? (fun p => p.2 == r₁)).map Prod.fst).getD 0 =
        ((mainPairs.find? (fun p => p.2 == r₂)).map Prod.fst).getD 0 → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hm₁ := (hid_main_mem r₁ hr₁).2; have hm₂ := (hid_main_mem r₂ hr₂).2
      have hzip : mainPairs = (absIds ++ mainImpIds).zip allRegs := (List.zip_append hlenAbs).symm
      rw [hzip] at hm₁ hm₂
      have hlen_zip : (absIds ++ mainImpIds).length = allRegs.length := by
        dsimp only [allRegs, regions, imps]
        rw [List.length_append, List.length_append, hlenAbs, hlenImp]
      rw [hzip] at heq
      rw [← heq] at hm₂
      exact hfind_zip_inj hnd_main hlen_zip hr₁ hr₂ (hm₁.trans hm₂.symm)
    have hinj_pipe : ∀ r₁ ∈ nestedRegs, ∀ r₂ ∈ nestedRegs,
        ((pipePairs.find? (fun p => p.2 == r₁)).map Prod.fst).getD 0 =
        ((pipePairs.find? (fun p => p.2 == r₂)).map Prod.fst).getD 0 → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hp₁ := (hid_pipe_mem r₁ hr₁).2; have hp₂ := (hid_pipe_mem r₂ hr₂).2
      exact hfind_zip_inj hnd_pipe hlenPipe hr₁ hr₂ (hp₁.trans (by rw [heq]; exact hp₂.symm))
    rw [hnewAbs, List.map_append, List.nodup_append]
    let mkElem : LLBC.RegionVar → List GRegionAbs := fun r =>
      let id_main := ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
      let isImp := !(regions.contains r)
      let outers := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
      let outEdges := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
        (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst
      if (outerOf r).isEmpty then
        [{ absId := id_main, regions := [r], vals := A_in_vals r ++ (A_out r).1,
           projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [], edgeOutIds := outEdges,
           isImplicit := isImp, isPipe := false, noPureShr := !(sig.pureShrOk && !sig.emitBack) }]
      else
        let id_pipe := ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
        [{ absId := id_pipe, regions := [r], vals := [], projs := P_in r ++ P_out r, waitsOn := outers,
           edgeOutIds := [id_main], isImplicit := isImp, isPipe := true, noPureShr := !(sig.pureShrOk && !sig.emitBack) },
         { absId := id_main, regions := [r], vals := A_in_vals r ++ (A_out r).1,
           projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [id_pipe], edgeOutIds := [],
           isImplicit := isImp, isPipe := false, noPureShr := !(sig.pureShrOk && !sig.emitBack) }]
    have haux : ∀ rs : List LLBC.RegionVar, rs.Nodup → (∀ r ∈ rs, r ∈ allRegs) →
        ((rs.flatMap mkElem).map GRegionAbs.absId).Nodup := by
      intro rs hrs_nd hrs_sub
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.nodup_cons] at hrs_nd
        have ih' := ih hrs_nd.2 (fun r' hr' => hrs_sub r' (List.mem_cons_of_mem r hr'))
        have hr_all : r ∈ allRegs := hrs_sub r List.mem_cons_self
        have htl_disj : ∀ id : LLBCSharp.AbsId,
            (id = ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∨
             ∃ _ : (outerOf r).isEmpty = false, id = ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0) →
            id ∉ (rs.flatMap mkElem).map GRegionAbs.absId := by
          rintro id hid hmem
          rcases List.mem_map.mp hmem with ⟨B, hB, rfl⟩
          rcases List.mem_flatMap.mp hB with ⟨r', hr', hBm⟩
          have hr'_all : r' ∈ allRegs := hrs_sub r' (List.mem_cons_of_mem r hr')
          have hne : r ≠ r' := fun heq => hrs_nd.1 (heq ▸ hr')
          dsimp only [mkElem] at hBm; split at hBm
          · rw [List.mem_singleton] at hBm; subst hBm
            rcases hid with heq | ⟨hn, heq⟩
            · exact hne (hinj_main r hr_all r' hr'_all heq.symm)
            · exact hdisj_pm _ (hid_pipe_mem r (List.mem_filter.mpr ⟨hr_all, by simp [hn]⟩)).1
                _ (hid_main_mem r' hr'_all).1 heq.symm
          · next hn' =>
            have hr'_n : r' ∈ nestedRegs :=
              List.mem_filter.mpr ⟨hr'_all, by cases hb : (outerOf r').isEmpty; rfl; exact absurd hb hn'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hBm
            rcases hBm with rfl | rfl
            · rcases hid with heq | ⟨wn, heq⟩
              · exact hdisj_pm _ (hid_pipe_mem r' hr'_n).1 _ (hid_main_mem r hr_all).1 heq
              · exact hne (hinj_pipe r (List.mem_filter.mpr ⟨hr_all, by simp [wn]⟩) r' hr'_n heq.symm)
            · rcases hid with heq | ⟨hn, heq⟩
              · exact hne (hinj_main r hr_all r' hr'_all heq.symm)
              · exact hdisj_pm _ (hid_pipe_mem r (List.mem_filter.mpr ⟨hr_all, by simp [hn]⟩)).1
                  _ (hid_main_mem r' hr'_all).1 heq.symm
        rw [List.flatMap_cons, List.map_append]; dsimp only [mkElem]; split
        · simp only [List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons]
          exact ⟨htl_disj _ (Or.inl rfl), ih'⟩
        · next hn =>
          have hne_pm : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ≠
              ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 :=
            hdisj_pm _ (hid_pipe_mem r (List.mem_filter.mpr ⟨hr_all, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hn⟩)).1
              _ (hid_main_mem r hr_all).1
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons]
          exact ⟨fun h => (List.mem_cons.mp h).elim hne_pm
            (htl_disj _ (Or.inr ⟨by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hn, rfl⟩)),
            htl_disj _ (Or.inl rfl), ih'⟩
    refine ⟨by dsimp only [buildCallAbsList]; exact haux allRegs hnd_all (fun _ hr => hr), ?_, ?_⟩
    · dsimp only [mkStaticOutGAbs]; split <;> simp
    · intro a ha b hb heq
      subst heq
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
      obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hb
      obtain ⟨_, hC_eq⟩ := mem_mkStaticOutGAbs hC
      have hsid : staticId = B.absId := by rw [← hCid, hC_eq]
      exact hstaticId.1 (hsid ▸ hbuild_mem_ids B hB)

private theorem gInstSig_uniqueAbsAt {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) :
    ∀ aid, Ω'.UniqueAbsAt aid := by
  obtain ⟨hfr, hnd⟩ := gInstSig_absIds_mem_and_nodup himp_uniq htp_nodup hsig hreg_disj
  cases hsig
  next _paramTys _retTy _absIds _pipeIds _mainImpIds _A_in_vals _A_in_projs _P_in _A_out _P_out _M_out _staticId
      _hparamTys _hretTy _hnodupRegs _hlenAbs _hlenPipe _hlenImp _hnodupAbs _hfreshAbs _htyped
      _hin _hout _hshrValid _hdisjOut _hretValTy _hprojPart _hopaqueRet _hself _hws2 _hord _hnewAbs hΩ'
      _hstaticId _hnoStaticReg _hnoImpStatic _hparamShape _hretShape =>
    rw [hΩ']
    intro aid
    dsimp only [GState.UniqueAbsAt, GState.pushAbsList]
    rw [List.filter_append, List.length_append]
    have hle_list : ∀ xs : List GRegionAbs, (xs.map GRegionAbs.absId).Nodup →
        (xs.filter (fun B => B.absId == aid)).length ≤ 1 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons B Bs ih =>
        simp only [List.map_cons, List.nodup_cons] at hxs
        have ih' := ih hxs.2
        simp only [List.filter_cons]
        cases hB : B.absId == aid
        · simpa using ih'
        · have hBeq : B.absId = aid := beq_iff_eq.mp hB
          have hzero : Bs.filter (fun C => C.absId == aid) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro C hC
            simp only [beq_iff_eq]
            intro hCeq
            exact hxs.1 (hBeq ▸ hCeq ▸ List.mem_map_of_mem hC)
          simp [hzero]
    have hle_new := hle_list newAbs hnd
    by_cases hmem : ∃ B ∈ newAbs, B.absId = aid
    · rcases hmem with ⟨B, hB, rfl⟩
      have h0 : (Ω.abs.filter (fun C => C.absId == B.absId)).length = 0 := by
        have hnil : Ω.abs.filter (fun C => C.absId == B.absId) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro C hC
          simp only [beq_iff_eq]
          intro hCeq
          have hfrB := hfr B hB
          simp only [GState.FreshAbsId, GState.hasAbsId, List.any_eq_false, beq_iff_eq] at hfrB
          exact hfrB C hC hCeq
        simp [hnil]
      omega
    · have h0 : (newAbs.filter (fun B => B.absId == aid)).length = 0 := by
        have hnil : newAbs.filter (fun B => B.absId == aid) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro B hB
          simp only [beq_iff_eq]
          intro hBeq
          exact hmem ⟨B, hB, hBeq⟩
        simp [hnil]
      have hu := huniq aid
      dsimp only [GState.UniqueAbsAt] at hu
      omega

private theorem pipePairsAdjacent_append_call {xs ys : List GRegionAbs}
    (hx : PipePairsAdjacent xs) (hy : PipePairsAdjacent ys)
    (hcross : ∀ B₁ ∈ xs, ∀ B₃ ∈ ys, isFanoutPipeMainPair B₁ B₃ = false) :
    PipePairsAdjacent (xs ++ ys) := by
  intro i j hij B₁ B₃ h1 h3
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h1
    by_cases hj : j < xs.length
    · rw [List.getElem?_append_left hj] at h3
      exact hx i j hij B₁ B₃ h1 h3
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h3
      exact hcross B₁ (List.mem_of_getElem? h1) B₃ (List.mem_of_getElem? h3)
  · have hi_le : xs.length ≤ i := Nat.le_of_not_lt hi
    have hj_le : xs.length ≤ j := by omega
    rw [List.getElem?_append_right hi_le] at h1
    rw [List.getElem?_append_right hj_le] at h3
    exact hy (i - xs.length) (j - xs.length) (by omega) B₁ B₃ h1 h3

private theorem pipePairsAdjacent_flatMap_call {α : Type _} (f : α → List GRegionAbs) :
    ∀ (xs : List α),
      (∀ x ∈ xs, PipePairsAdjacent (f x)) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ B₁ ∈ f x, ∀ B₃ ∈ f y, isFanoutPipeMainPair B₁ B₃ = false) →
      xs.Nodup →
      PipePairsAdjacent (xs.flatMap f)
  | [], _, _, _ => fun _ _ _ _ _ h1 => by cases h1
  | x :: xs, hf, hcross, hnd => by
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    refine pipePairsAdjacent_append_call (hf x List.mem_cons_self)
      (pipePairsAdjacent_flatMap_call f xs
        (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun a ha b hb hne => hcross a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne)
        hnd.2) ?_
    intro B₁ hB₁ B₃ hB₃
    rw [List.mem_flatMap] at hB₃
    rcases hB₃ with ⟨y, hy, hB₃y⟩
    have hne : x ≠ y := fun heq => hnd.1 (heq ▸ hy)
    exact hcross x List.mem_cons_self y (List.mem_cons_of_mem x hy) hne B₁ hB₁ B₃ hB₃y

private theorem gInstSig_pipePairsAdjacent {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hadj : PipePairsAdjacent Ω.abs)
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id) :
    PipePairsAdjacent Ω'.abs := by
  obtain ⟨hfr, _hnd_abs⟩ := gInstSig_absIds_mem_and_nodup himp_uniq htp_nodup hsig hreg_disj
  cases hsig
  next paramTys retTy _absIds _pipeIds _mainImpIds _A_in_vals _A_in_projs _P_in _A_out _P_out _M_out _staticId
      _hparamTys _hretTy hnodupRegs _hlenAbs _hlenPipe _hlenImp _hnodupAbs _hfreshAbs _htyped
      _hin _hout _hshrValid _hdisjOut _hretValTy _hprojPart _hopaqueRet _hself _hws2 _hord hnewAbs hΩ'
      _hstaticId _hnoStaticReg _hnoImpStatic _hparamShape _hretShape =>
    have hadj_new : PipePairsAdjacent newAbs := by
      let regions := sig.regions.map regMap
      let imps := implicitRegsGen tps
      let allRegs := regions ++ imps
      have hnd_all : allRegs.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodupRegs, implicitRegsGen_nodup_of_uniq himp_uniq htp_nodup, fun r hr r' hr' heq => ?_⟩
        subst heq
        obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hr'
        exact (hreg_disj r hr).1 tp htp himp_r
      rw [hnewAbs]
      refine pipePairsAdjacent_append_call ?_ ?_ ?_
      · rw [buildCallAbsList]
        refine pipePairsAdjacent_flatMap_call _ allRegs (fun r _ => ?_) (fun r₁ _ r₂ _ hne B₁ h1 B₃ h3 => ?_) hnd_all
        · split
          · intro i j hij _ _ h1 h3
            rcases i with _ | i
            · rcases j with _ | j
              · omega
              · rw [List.getElem?_cons_succ, List.getElem?_nil] at h3; cases h3
            · rw [List.getElem?_cons_succ, List.getElem?_nil] at h1; cases h1
          · intro i j hij _ _ h1 h3
            rcases i with _ | _ | i
            · rcases j with _ | _ | j
              · omega
              · omega
              · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h3; cases h3
            · rcases j with _ | _ | j
              · omega
              · omega
              · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h3; cases h3
            · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h1; cases h1
        · split at h1 <;> split at h3
          · rw [List.mem_singleton] at h1; rw [List.mem_singleton] at h3; subst h1 h3
            simp [isFanoutPipeMainPair]
          · rw [List.mem_singleton] at h1; subst h1
            simp [isFanoutPipeMainPair]
          · rw [List.mem_singleton] at h3; subst h3
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · simp [isFanoutPipeMainPair, beq_iff_eq, hne]
            · simp [isFanoutPipeMainPair]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h3
            rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
              simp [isFanoutPipeMainPair, beq_iff_eq, hne]
      · dsimp only [mkStaticOutGAbs]
        split
        · exact fun _ _ _ _ _ h1 => by cases h1
        · intro i j hij _ _ h1 h3
          rcases i with _ | i
          · rcases j with _ | j
            · omega
            · rw [List.getElem?_cons_succ, List.getElem?_nil] at h3; cases h3
          · rw [List.getElem?_cons_succ, List.getElem?_nil] at h1; cases h1
      · intro B₁ _ B₃ hB₃
        obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB₃
        simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]
    rw [hΩ']
    dsimp only [GState.pushAbsList]
    refine pipePairsAdjacent_append_call hadj hadj_new ?_
    intro B₁ hB₁ B₃ hB₃
    dsimp only [isFanoutPipeMainPair]
    cases hedge : B₁.edgeOutIds.contains B₃.absId
    · simp
    · exfalso
      have hm : B₃.absId ∈ B₁.waitsOn ++ B₁.edgeOutIds :=
        List.mem_append_right _ (List.mem_of_elem_eq_true hedge)
      exact hfreshEdges B₁ hB₁ B₃.absId hm (hfr B₃ hB₃)

private theorem substGAbsListFanout_absIds_subset_expand (tps : List TyParamDecl) (θ : TySubst)
    (As : List GRegionAbs) :
    ∀ A ∈ substGAbsListFanout false (fun _ => 0) tps θ As,
      A.absId ∈ expandFanoutAbsIds tps θ (As.map GRegionAbs.absId) := by
  intro A hA
  rw [mem_substGAbsListFanout_iff] at hA
  rcases hA with ⟨B, hB, hmem⟩
  dsimp only [substGRegionAbsFanout?] at hmem
  split at hmem
  · cases hmem
  · split at hmem
    · simp only [List.mem_map] at hmem
      rcases hmem with ⟨⟨c, idx⟩, hzip, rfl⟩
      dsimp only [substGRegionAbsOne]
      have hlt : idx < (B.fanoutRegions tps θ).length := by
        have := List.mem_zipIdx hzip
        simpa using this.2.1
      have hcnt : idx < B.fanoutCount tps θ := by
        dsimp only [GRegionAbs.fanoutCount]
        simp_all
      exact (fanoutAbsId_mem_expand_iff tps θ (As.map GRegionAbs.absId) B.absId
        (Nat.lt_of_lt_of_le hcnt (fanoutCount_le_maxFanoutCount tps θ B))).mpr
        (List.mem_map_of_mem hB)
    · simp only [List.mem_singleton] at hmem
      subst hmem
      dsimp only [substGRegionAbsOne]
      exact (fanoutAbsId_mem_expand_iff tps θ (As.map GRegionAbs.absId) B.absId
        (by dsimp only [maxFanoutCount]; omega)).mpr (List.mem_map_of_mem hB)

private theorem mem_substGAbsListFanout_not_mem_call (tps : List TyParamDecl) (θ : TySubst)
    (As : List GRegionAbs) (m : List FanoutMeta) (S : List LLBCSharp.AbsId)
    (hdisj : ∀ B ∈ As, ∀ aid ∈ S, B.absId ≠ aid) :
    ∀ A ∈ substGAbsListFanoutAux false (fun _ => 0) tps θ m As,
      A.absId ∉ expandFanoutAbsIds tps θ S := by
  intro A hA hmem
  rw [mem_substGAbsListFanoutAux_iff] at hA
  rcases hA with ⟨B, hB, hBm⟩
  obtain ⟨idx, cOpt, regs, rfl⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ m hBm
  rw [expandFanoutAbsIds, List.mem_flatMap] at hmem
  rcases hmem with ⟨aid, haid, hrange⟩
  rw [List.mem_map] at hrange
  rcases hrange with ⟨idx', _, heq⟩
  exact hdisj B hB aid haid (fanoutAbsId_inj heq.symm).1

private theorem taintAbsIds_pushAbsList_of_subset (ids : List LLBCSharp.AbsId)
    (Ω : LLBCSharp.State) (As : List LLBCSharp.RegionAbs)
    (hdisj : ∀ A ∈ Ω.abs, A.absId ∉ ids)
    (hsub : ∀ A ∈ As, A.absId ∈ ids) :
    taintAbsIds ids true (Ω.pushAbsList As) =
      Ω.pushAbsList (As.map (fun A =>
        if !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)) := by
  rw [taintAbsIds_true, LLBCSharp.State.pushAbsList, List.map_append]
  congr 1; congr 1
  · refine (List.map_congr_left fun A hA => ?_).trans (List.map_id' Ω.abs)
    exact taintAbsOf_not_mem true (hdisj A hA)
  · refine List.map_congr_left fun A hA => ?_
    rw [taintAbsOf_mem_true (hsub A hA)]
    cases A with | mk _ regions _ _ _ _ noPureShr =>
    dsimp only [taintAbsNoPureShr]
    cases regions.contains LLBCSharp.staticRegion <;> cases noPureShr <;> rfl

theorem symEvalStmtGen_callSymbolic_fanout_lower_with_taint {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed}
    {fd : LLBCSharp.FunDecl}
    (hinv₀ : FanoutStmtInv tps θ Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = [])
    (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hfd_ret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (hmt_args : hargs.MoveTyEqFanout)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      tvarSymProjOk tps θ τ = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hnbd_fd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      noNestBeforeDirDagList c (fd.params.map Prod.snd) = true)
    (hchild_flat : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
      fd.callExpectedChildTys =
        List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [])
    (hchild_dag : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
      fd.callExpectedChildTysDag =
        List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [] ∧
      fd.callExpectedEdgeTysDag =
        ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd))
    (ids_rest : List LLBCSharp.AbsId) (b_rest : Bool)
    (hdisj_rest : b_rest = true → ∀ B ∈ newAbs, B.absId ∉ ids_rest)
    (k : LLBCSharp.ContITree E R) :
    let isDag := !(LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty
    let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
    let needTaint := b_call && (sig.pureShrOk && !sig.emitBack)
    let g_callIds := if needTaint then newAbs.map GRegionAbs.absId else []
    let baseAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let newAbs_c := baseAbs_c.map (fun A =>
      if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    let k_call :=
      if isDag then
        LLBCSharp.applyCallSymbolicDagITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
      else
        LLBCSharp.applyCallSymbolicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ ids_rest) b_rest (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ (.call dest fnName args onUnwind))
      [(.unit, taintAbsIds (expandFanoutAbsIds tps θ ids_rest) b_rest
        (taintAbsIds (expandFanoutAbsIds tps θ g_callIds) true
          (substGStateFanout tps θ (Ω'.setIdent (.unnamed u) v_p))))] [k] k_call ∧
    FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p) := by
  intro isDag b_call needTaint g_callIds baseAbs_c newAbs_c k_call
  have her_n := evalArgsGen_erasedAbsEmptyVals_fanout tps θ hinv₀.1 hargs
  have hadj_n := evalArgsGen_pipePairsAdjacent_fanout hinv₀.2.1 hargs
  have huniq_n := evalArgsGen_uniqueAbsAt_fanout hinv₀.2.2 hargs
  have htys_args := evalArgsGen_envTypesPreserved_fanout tps θ hargs hinv₀.1 hinv₀.2.2 hmt_args
  have hargs_c := evalArgsGen_substFanout hval hinv₀.1 hinv₀.2.2 hargs
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      noNestBeforeDirDagList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true := by
    intro c hc
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hc
    rw [← hfd_params]
    exact hnbd_fd c hc
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_substFanout_liftNoPureShr hval himp himp_none himp_uniq
    htp_uniq htp_nodup htvar_ns htvar_deep hinst her_n huniq_n hreg_disj
    hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
    htvar_er habs_sc hfreshEdges hnbd b_call
  have her_abs : ErasedAbsEmptyVals tps θ Ω_abs :=
    gInstSig_erasedAbsEmptyVals_fanout hinst her_n hp_exp hr_exp
  have hadj_abs : PipePairsAdjacent Ω_abs.abs :=
    gInstSig_pipePairsAdjacent himp_uniq htp_nodup hinst hreg_disj hadj_n hfreshEdges
  have huniq_abs : ∀ aid, Ω_abs.UniqueAbsAt aid :=
    gInstSig_uniqueAbsAt himp_uniq htp_nodup hinst hreg_disj huniq_n
  have hinv_post : FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p) :=
    ⟨erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen_fanout tps θ her_abs hupd) _ _,
     pipePairsAdjacent_setIdent (pipePairsAdjacent_updatePlaceGen_fanout hadj_abs hupd) _ _,
     fun aid => uniqueAbsAt_setIdent (uniqueAbsAt_updatePlaceGen_fanout huniq_abs hupd aid) _ _⟩
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ :=
    updatePlaceGen_substFanout tps θ her_abs huniq_abs hupd
  have hfresh_c : (substGStateFanout tps θ Ω') (.unnamed u) = none := by
    simpa [substGStateFanout, substGStateFanoutWith_lookupIdent?] using hfresh
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, Function.comp_def]
  have hnoPureShr_call : ∀ A ∈ newAbs_c,
      A.noPureShr = (if A.isStatic then false else (b_call || !fd.isPureShrCallee)) := by
    intro A hA
    rw [hfd_pure]
    exact (hmeta A hA).1
  have hchild_len : ∀ A ∈ newAbs_c, A.childOutTys = [] := fun A hA => (hmeta A hA).2
  have htaint_nil : ∀ Ω_s : LLBCSharp.State, taintAbsIds [] true Ω_s = Ω_s := by
    intro Ω_s
    rcases Ω_s with ⟨env, abs⟩
    dsimp only [taintAbsIds_true]
    congr 1
    exact (List.map_congr_left fun A _ => taintAbsOf_not_mem true (by simp)).trans (List.map_id' abs)
  -- Relate `newAbs_c` vs `baseAbs_c` under `taintAbsIds (expandFanoutAbsIds tps θ g_callIds) true`
  have hpush_taint :
      (substGStateFanout tps θ Ω_n).pushAbsList newAbs_c =
        taintAbsIds (expandFanoutAbsIds tps θ g_callIds) true (substGStateFanout tps θ Ω_abs) := by
    rw [habs_eq]
    by_cases hnt : needTaint = true
    · have hbc : b_call = true := (Bool.and_eq_true_iff.mp hnt).1
      have hg : g_callIds = newAbs.map GRegionAbs.absId := by simp [g_callIds, hnt]
      have hnew : newAbs_c = baseAbs_c.map (fun A =>
          if !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) := by
        simp [newAbs_c, hbc]
      rw [hnew, hg]
      symm
      refine taintAbsIds_pushAbsList_of_subset _ _ _ ?_ ?_
      · refine mem_substGAbsListFanout_not_mem_call tps θ Ω_n.abs (mkFanoutMeta tps θ Ω_n.abs) _ fun B hB aid haid heq => ?_
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp haid
        obtain ⟨hfr_C, _⟩ := gInstSig_absIds_mem_and_nodup himp_uniq htp_nodup hinst hreg_disj
        have hfrC := hfr_C C hC
        simp only [GState.FreshAbsId, GState.hasAbsId, List.any_eq_false, beq_iff_eq] at hfrC
        exact hfrC B hB heq
      · exact fun A hA => substGAbsListFanout_absIds_subset_expand tps θ newAbs A hA
    · have hgf : g_callIds = [] := by simp [g_callIds, hnt]
      rw [hgf]
      simp only [expandFanoutAbsIds, List.flatMap_nil, htaint_nil]
      congr 1
      by_cases hbc : b_call = true
      · have hps : !(sig.pureShrOk && !sig.emitBack) = true := by
          cases h : sig.pureShrOk && !sig.emitBack
          · rfl
          · exfalso; exact hnt (by simp [needTaint, hbc, h])
        have ⟨_, _, hmeta_false⟩ := gInstSig_substFanout_liftNoPureShr hval himp himp_none himp_uniq
          htp_uniq htp_nodup htvar_ns htvar_deep hinst her_n huniq_n hreg_disj
          hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
          htvar_er habs_sc hfreshEdges hnbd false
        have hbase_true : ∀ A ∈ baseAbs_c,
            (if !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) = A := by
          intro A hA
          cases hsf : A.regions.contains LLBCSharp.staticRegion with
          | true => rfl
          | false =>
            have hns : A.isStatic = false := by
              cases hs : A.isStatic
              · rfl
              · have hregs := (LLBCSharp.RegionAbs.isStatic_iff A).mp hs
                rw [hregs] at hsf
                have hc : ([LLBCSharp.staticRegion] : List LLBC.RegionVar).contains LLBCSharp.staticRegion = true :=
                  List.contains_iff_mem.mpr List.mem_cons_self
                rw [hc] at hsf; cases hsf
            have hnp := (hmeta_false A (List.mem_map.mpr ⟨A, hA, by simp⟩)).1
            have ht : A.noPureShr = true := by
              rw [hns] at hnp
              simpa using hnp.trans hps
            cases A; dsimp only at ht hsf ⊢; subst ht; simp
        refine (List.map_congr_left fun A hA => ?_).trans (List.map_id' baseAbs_c)
        simpa [hbc] using hbase_true A hA
      · have hbcf : b_call = false := Bool.eq_false_iff.mpr hbc
        exact (List.map_congr_left fun A _ => by simp [hbcf]).trans (List.map_id' baseAbs_c)
  refine ⟨?_, hinv_post⟩
  let cIds := expandFanoutAbsIds tps θ g_callIds
  let Ω_call := taintAbsIds cIds true (substGStateFanout tps θ Ω_abs)
  have hres_call : LLBCSharp.ResolvePlace Ω_call .mut (substGPlaceSym θ dest) hc :=
    taintAbsIds_resolvePlace cIds true hres_c
  have hlook_call : Ω_call.lookup hc = some (substGVal θ v_p) := by
    simpa [Ω_call, taintAbsIds_lookup] using hlook_c
  have hupd_call : Ω_call.update hc (substGVal θ v_out) =
      some (taintAbsIds cIds true (substGStateFanout tps θ Ω')) := by
    simp [Ω_call, taintAbsIds_update, hupd_c]
  have hfresh_call : (taintAbsIds cIds true (substGStateFanout tps θ Ω')) (.unnamed u) = none := by
    simpa [taintAbsIds_apply] using hfresh_c
  have htys_call : (substGStateFanout tps θ Ω₀).envTypesPreserved (substGStateFanout tps θ Ω_n) = true :=
    htys_args
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy Ω_call (substGVal θ v_out)) (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy Ω_call (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hdisj_new_c : b_rest = true → ∀ A ∈ newAbs_c,
      A.absId ∉ expandFanoutAbsIds tps θ ids_rest := by
    intro hb A hA
    rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    have hA₀_id :
        (if (b_call && !A₀.regions.contains LLBCSharp.staticRegion) = true then
          { A₀ with noPureShr := true } else A₀).absId = A₀.absId := by
      split <;> rfl
    rw [hA₀_id]
    exact mem_substGAbsListFanout_not_mem_call tps θ newAbs (mkFanoutMeta tps θ newAbs) ids_rest
      (fun B hB aid haid heq => hdisj_rest hb B hB (heq ▸ haid)) A₀ hA₀
  have hfilter_len : (newAbs_c.filter (!·.isStatic)).length = (baseAbs_c.filter (!·.isStatic)).length := by
    dsimp only [newAbs_c]
    rw [List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun A _ => by dsimp only [Function.comp_def, LLBCSharp.RegionAbs.isStatic]; split <;> rfl
  rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hinst_c
  dsimp only [substGStateFanout] at hupd_call hfresh_call hpush_taint ⊢
  rw [hcall_eq]
  change LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ ids_rest) b_rest
        (substGStateFanoutWith false (fun _ => 0) tps θ Ω₀))
      (LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind))
      [(.unit, taintAbsIds (expandFanoutAbsIds tps θ ids_rest) b_rest
        (taintAbsIds cIds true (substGStateFanoutWith false (fun _ => 0) tps θ (Ω'.setIdent (.unnamed u) v_p))))]
      [k] k_call
  rw [substGStateFanoutWith_setIdent, taintAbsIds_set]
  by_cases hni : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
  · have hisDag_f : isDag = false := by simp [isDag, hni]
    have hnest_of : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] :=
      nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil hni
    have hfd_nest_eq : fd.nestedInnerRegions =
        LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
      simp [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf,
        LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, List.flatMap_map, Function.comp_def]
    have hfd_nest_nil : fd.nestedInnerRegions = [] := hfd_nest_eq.trans hnest_of
    have hbc_f : b_call = false := by simp [b_call, hisDag_f, hfd_nest_nil]
    have hinst_flat : LLBCSharp.InstSig (substGStateFanout tps θ Ω_n) fd.regions (fd.params.map Prod.snd)
        (argVals.map (substGVal θ)) fd.retTy newAbs_c (substGVal θ v_out) := by
      dsimp only [newAbs_c, baseAbs_c, substGVal]
      simpa [hni] using hinst_c
    have hchild_flat' : (newAbs_c.filter (!·.isStatic)).map LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTys := by
      rw [hchild_flat hni, ← hfilter_len, List.map_eq_replicate_iff]
      intro A hA
      exact hchild_len A (List.mem_filter.mp hA).1
    have hk_eq : k_call = LLBCSharp.applyCallSymbolicITree fnEnv (substGStateFanout tps θ Ω₀)
        (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ)) fd newAbs_c
        (substGVal θ v_out) (substGVal θ v_p) u k := by
      simp [k_call, hisDag_f]
    rw [hk_eq]
    have htl := taintAbsIds_symEvalStmtITree (expandFanoutAbsIds tps θ ids_rest) b_rest
      (.callSymbolic (fnEnv := fnEnv) (onUnwind := substGStmtSym θ onUnwind) (k := k) (hnin := hdisj_new_c)
        (hfd := hfd) (hargs := hargs_c) (hinst := hinst_flat) (habs := hpush_taint.symm)
        (hres := hres_call) (hlook := hlook_call) (hoverwrite := hover_c) (hupd := hupd_call)
        (hfresh := hfresh_call) (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_call)
        (hret_regs := hfd_ret_regs) (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
        (hchild_call := hchild_flat')
        (hnoPureShr_call := fun A hA => by simpa [hfd_nest_nil, hbc_f] using hnoPureShr_call A hA)
        (houtlives := hfd_outlives))
    simpa [taintOutcomes, taintAbsIds_set, taintAbsIds_applyCallSymbolicITree,
      substGStateFanout, substGVal] using htl
  · have hisDag_t : isDag = true := by
      dsimp only [isDag]
      cases hne : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy with
      | nil => exact absurd hne hni
      | cons _ _ => rfl
    have hbc_eq : b_call = fd.hasNonStaticMutSignature := by simp [b_call, hisDag_t]
    have hinst_dag : LLBCSharp.InstSigDag (substGStateFanout tps θ Ω_n) fd.regions (fd.params.map Prod.snd)
        (argVals.map (substGVal θ)) fd.retTy fd.outlives newAbs_c (substGVal θ v_out) := by
      rw [hfd_outlives]
      have hni_f : (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) ↔ False :=
        iff_false_intro hni
      dsimp only [newAbs_c, baseAbs_c, substGVal]
      simpa [hni_f] using hinst_c
    have hk_eq : k_call = LLBCSharp.applyCallSymbolicDagITree fnEnv (substGStateFanout tps θ Ω₀)
        (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ)) fd newAbs_c
        (substGVal θ v_out) (substGVal θ v_p) u k := by
      simp [k_call, hisDag_t]
    have hchild_dag' : (newAbs_c.filter (!·.isStatic)).map LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTysDag := by
      rw [(hchild_dag hni).1, ← hfilter_len, List.map_eq_replicate_iff]
      intro A hA
      exact hchild_len A (List.mem_filter.mp hA).1
    have hedge_dag' : (newAbs_c.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag := by
      rw [(hchild_dag hni).2]
      dsimp only [newAbs_c]
      rw [List.filter_map]
      have hf1 : ((!·.isStatic) ∘ fun A : LLBCSharp.RegionAbs =>
          if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) =
          (!·.isStatic) :=
        funext fun A => by dsimp only [Function.comp_def, LLBCSharp.RegionAbs.isStatic]; split <;> rfl
      rw [hf1, List.map_map]
      refine List.map_congr_left fun A _ => ?_
      dsimp only [Function.comp_def]; split <;> rfl
    rw [hk_eq]
    have htl := taintAbsIds_symEvalStmtITree (expandFanoutAbsIds tps θ ids_rest) b_rest
      (.callSymbolicDag (fnEnv := fnEnv) (onUnwind := substGStmtSym θ onUnwind) (k := k) (hnin := hdisj_new_c)
        (hfd := hfd) (hargs := hargs_c) (hinst := hinst_dag) (habs := hpush_taint.symm)
        (hres := hres_call) (hlook := hlook_call) (hoverwrite := hover_c) (hupd := hupd_call)
        (hfresh := hfresh_call) (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_call)
        (hret_regs := hfd_ret_regs) (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
        (hchild_call := hchild_dag') (hedge_call := hedge_dag')
        (hnoPureShr_call := fun A hA => by simpa [hbc_eq] using hnoPureShr_call A hA))
    simpa [taintOutcomes, taintAbsIds_set, taintAbsIds_applyCallSymbolicDagITree,
      substGStateFanout, substGVal] using htl

theorem symEvalStmtGen_callSymbolic_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName} {args : List GOperand}
    {onUnwind : GStmt}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed} {fd : LLBCSharp.FunDecl}
    (hinv₀ : FanoutStmtInv tps θ Ω₀) (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = []) (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hfd_ret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n) (hmt_args : hargs.MoveTyEqFanout)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω') (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), tvarSymProjOk tps θ τ = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) = some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧ (∀ r ∈ R, ScopedReg tps θ r) ∧
      (∀ r ∈ R, τ.containsRegion tps r = true) ∧ (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hnbd_fd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      noNestBeforeDirDagList c (fd.params.map Prod.snd) = true)
    (hchild_flat : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
      fd.callExpectedChildTys = List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [])
    (hchild_dag : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
      fd.callExpectedChildTysDag = List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [] ∧
      fd.callExpectedEdgeTysDag = ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd))
    (k : LLBCSharp.ContITree E R) :
    let isDag := !(LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty
    let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
    let needTaint := b_call && (sig.pureShrOk && !sig.emitBack)
    let g_callIds := if needTaint then newAbs.map GRegionAbs.absId else []
    let baseAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let newAbs_c := baseAbs_c.map (fun A =>
      if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    let k_call := if isDag then
      LLBCSharp.applyCallSymbolicDagITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
      else LLBCSharp.applyCallSymbolicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω₀) (substGStmtSym θ (.call dest fnName args onUnwind))
      [(.unit, taintAbsIds (expandFanoutAbsIds tps θ g_callIds) true (substGStateFanout tps θ (Ω'.setIdent (.unnamed u) v_p)))]
      [k] k_call ∧ FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p) :=
  symEvalStmtGen_callSymbolic_fanout_lower_with_taint hval himp himp_none himp_uniq htp_uniq htp_nodup
    htvar_ns htvar_deep hinv₀ hfd hfd_regs hfd_params hfd_retTy hfd_outlives hfd_pure hfd_ret_regs
    hargs hmt_args hinst hupd hfresh hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv
    hr_sh hr_exp hr_regs hr_tv htvar_er habs_sc hfreshEdges hnbd_fd hchild_flat hchild_dag
    [] false (fun hf => by cases hf) k

def callNeedTaintFanout (fd : LLBCSharp.FunDecl) (sig : GFunSig) : Bool :=
  let isDag := !fd.nestedInnerRegionsDag.isEmpty
  let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
  b_call && (sig.pureShrOk && !sig.emitBack)

private theorem taintAbsIds_pushAbsList_call_eq {tps : List TyParamDecl} {θ : TySubst}
    (g_ids : List LLBCSharp.AbsId) (b_call pureCallee : Bool)
    (As : List GRegionAbs) (Ω_n Ω_pushed : GState)
    (habs_eq : substGStateFanout tps θ Ω_pushed =
      (substGStateFanout tps θ Ω_n).pushAbsList (substGAbsListFanout false (fun _ => 0) tps θ As))
    (hnoPure_false : ∀ A ∈ substGAbsListFanout false (fun _ => 0) tps θ As,
      A.noPureShr = (if A.isStatic then false else !pureCallee))
    (htaint_true : (b_call && pureCallee) = true → ∀ B ∈ As, B.absId ∈ g_ids)
    (htaint_false : (b_call && pureCallee) = false → ∀ B ∈ As, B.absId ∉ g_ids) :
    taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω_pushed) =
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω_n)).pushAbsList
        ((substGAbsListFanout false (fun _ => 0) tps θ As).map (fun A =>
          if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)) := by
  let c_ids := expandFanoutAbsIds tps θ g_ids
  let baseAbs_c := substGAbsListFanout false (fun _ => 0) tps θ As
  rw [habs_eq]
  rcases substGStateFanout tps θ Ω_n with ⟨env_n, abs_n⟩
  dsimp only [taintAbsIds_true, LLBCSharp.State.pushAbsList]
  rw [List.map_append]
  congr 1; congr 1
  refine List.map_congr_left fun A hA => ?_
  by_cases hnt : (b_call && pureCallee) = true
  · have hbc : b_call = true := (Bool.and_eq_true_iff.mp hnt).1
    have hmem_all := htaint_true hnt
    have hsub := substGAbsListFanout_absIds_subset_expand tps θ As A hA
    simp only [expandFanoutAbsIds, List.mem_flatMap, List.mem_map, List.mem_range] at hsub
    rcases hsub with ⟨aid, ⟨B, hB, rfl⟩, idx, hidx, hAeq⟩
    have hAc : A.absId ∈ c_ids := by
      simp only [c_ids, expandFanoutAbsIds, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨B.absId, hmem_all B hB, idx, hidx, hAeq⟩
    rw [taintAbsOf_mem_true hAc]
    cases A with | mk _ regions _ _ _ _ noPureShr =>
    dsimp only [taintAbsNoPureShr]
    simp only [hbc, Bool.true_and]
    cases regions.contains LLBCSharp.staticRegion <;> cases noPureShr <;> rfl
  · have hnt_f : (b_call && pureCallee) = false := Bool.eq_false_iff.mpr hnt
    have hnin_all := htaint_false hnt_f
    have hAnin : A.absId ∉ c_ids :=
      mem_substGAbsListFanout_not_mem_call tps θ As (mkFanoutMeta tps θ As) g_ids
        (fun B hB aid haid heq => hnin_all B hB (heq ▸ haid)) A hA
    rw [taintAbsOf_not_mem true hAnin]
    cases hbc : b_call with
    | false => simp
    | true =>
      have hpc_f : pureCallee = false := by simp [hbc] at hnt_f; exact hnt_f
      cases hsf : A.regions.contains LLBCSharp.staticRegion with
      | true => simp
      | false =>
        have hns : A.isStatic = false := by
          cases hs : A.isStatic
          · rfl
          · have hregs := (LLBCSharp.RegionAbs.isStatic_iff A).mp hs
            rw [hregs] at hsf
            have hc : ([LLBCSharp.staticRegion] : List LLBC.RegionVar).contains LLBCSharp.staticRegion = true :=
              List.contains_iff_mem.mpr List.mem_cons_self
            rw [hc] at hsf; cases hsf
        have hnp : A.noPureShr = true := by
          simpa [hns, hpc_f] using hnoPure_false A hA
        have hA_eq : ∀ (X : LLBCSharp.RegionAbs), X.noPureShr = true → { X with noPureShr := true } = X := by
          intro X hX; cases X; cases hX; rfl
        rw [hA_eq A hnp]
        split <;> rfl

private theorem symEvalStmtGen_callSymbolicWithPanic_fanout_lower_flat {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (g_ids : List LLBCSharp.AbsId)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {Ω₀ Ω_n Ω_abs Ω_panic_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs newAbs_panic : List GRegionAbs} {v_out v_p : GVal}
    {u : LLBCSharp.Unnamed} {S_unw : List (LLBCSharp.Outcome × GState)}
    {fd : LLBCSharp.FunDecl}
    (hni : fd.nestedInnerRegionsDag = [])
    (hinv₀ : FanoutStmtInv tps θ Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = [])
    (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hfd_ret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (hmt_args : hargs.MoveTyEqFanout)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hinst_panic : GInstSigPanic tps sig tyInst regMap Ω_n argVals newAbs_panic Ω_panic_abs)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      tvarSymProjOk tps θ τ = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hnbd_fd : ∀ c ∈ fd.nestedInnerRegionsDag, noNestBeforeDirDagList c (fd.params.map Prod.snd) = true)
    (hchild_flat : fd.callExpectedChildTys =
      List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [])
    (hchild_p_flat : fd.callExpectedChildTysPanic =
      List.replicate (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).length [])
    (hnin_ok : ∀ B ∈ newAbs, B.absId ∉ g_ids)
    (hnin_panic : ∀ B ∈ newAbs_panic, B.absId ∉ g_ids)
    (k_ok k_unw : LLBCSharp.ContITree E R)
    (K_unw : List (LLBCSharp.ContITree E R))
    (hunw_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω_panic_abs))
      (substGStmtSym θ onUnwind)
      (S_unw.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
      K_unw k_unw) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ (.call dest fnName args onUnwind))
      ((((.unit, Ω'.setIdent (.unnamed u) v_p)) :: S_unw).map fun p =>
        (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
      (k_ok :: K_unw)
      (LLBCSharp.applyCallSymbolicWithPanicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd
        ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).map (fun A =>
          if false && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
        ((substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map (fun A =>
          if false && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw) := by
  let c_ids := expandFanoutAbsIds tps θ g_ids
  let newAbs_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs).map (fun A =>
    if false && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
  let newAbs_p_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map (fun A =>
    if false && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
  have her_n := evalArgsGen_erasedAbsEmptyVals_fanout tps θ hinv₀.1 hargs
  have huniq_n := evalArgsGen_uniqueAbsAt_fanout hinv₀.2.2 hargs
  have htys_args := evalArgsGen_envTypesPreserved_fanout tps θ hargs hinv₀.1 hinv₀.2.2 hmt_args
  have hargs_c := evalArgsGen_substFanout hval hinv₀.1 hinv₀.2.2 hargs
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      noNestBeforeDirDagList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true := by
    intro c hc; rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hc; rw [← hfd_params]; exact hnbd_fd c hc
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_substFanout_liftNoPureShr hval himp himp_none himp_uniq
    htp_uniq htp_nodup htvar_ns htvar_deep hinst her_n huniq_n hreg_disj
    hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
    htvar_er habs_sc hfreshEdges hnbd false
  obtain ⟨hinst_p_c, habs_p_eq, hmeta_p⟩ := SubstPanicFanout.substGInstSigPanicFanout_liftNoPureShr
    hval himp himp_none himp_uniq htp_uniq htp_nodup htvar_ns htvar_deep hinst_panic her_n huniq_n
    hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs
    htvar_er habs_sc hfreshEdges hnbd false
  have her_abs := gInstSig_erasedAbsEmptyVals_fanout hinst her_n hp_exp hr_exp
  have huniq_abs := gInstSig_uniqueAbsAt himp_uniq htp_nodup hinst hreg_disj huniq_n
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ :=
    updatePlaceGen_substFanout tps θ her_abs huniq_abs hupd
  have hfresh_c : (substGStateFanout tps θ Ω') (.unnamed u) = none := by
    rw [substGStateFanout, substGStateFanoutWith_lookupIdent?, hfresh]; rfl
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp only [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, List.map_map]; rfl
  have habs_ok : taintAbsIds c_ids true (substGStateFanout tps θ Ω_abs) =
      (taintAbsIds c_ids true (substGStateFanout tps θ Ω_n)).pushAbsList newAbs_c :=
    taintAbsIds_pushAbsList_call_eq g_ids false (sig.pureShrOk && !sig.emitBack) newAbs Ω_n Ω_abs habs_eq
      (fun A hA => (hmeta A (List.mem_map.mpr ⟨A, hA, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩)).1)
      (fun h => by cases h) (fun _ => hnin_ok)
  have habs_p : taintAbsIds c_ids true (substGStateFanout tps θ Ω_panic_abs) =
      (taintAbsIds c_ids true (substGStateFanout tps θ Ω_n)).pushAbsList newAbs_p_c :=
    taintAbsIds_pushAbsList_call_eq g_ids false (sig.pureShrOk && !sig.emitBack) newAbs_panic Ω_n Ω_panic_abs habs_p_eq
      (fun A hA => by
        have hm := hmeta_p A (List.mem_map.mpr ⟨A, hA, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩)
        rw [hm.2.2]; exact hm.1)
      (fun h => by cases h) (fun _ => hnin_panic)
  let Ω_call := taintAbsIds c_ids true (substGStateFanout tps θ Ω_abs)
  have hargs_t := taintAbsIds_evalArgs c_ids true hargs_c
  have hres_t : LLBCSharp.ResolvePlace Ω_call .mut (substGPlaceSym θ dest) hc :=
    taintAbsIds_resolvePlace c_ids true hres_c
  have hlook_t : Ω_call.lookup hc = some (substGVal θ v_p) := by
    dsimp only [Ω_call]; rw [taintAbsIds_lookup]; exact hlook_c
  have hupd_t : Ω_call.update hc (substGVal θ v_out) =
      some (taintAbsIds c_ids true (substGStateFanout tps θ Ω')) := by
    dsimp only [Ω_call]; rw [taintAbsIds_update, hupd_c]; rfl
  have hfresh_t : (taintAbsIds c_ids true (substGStateFanout tps θ Ω')) (.unnamed u) = none := by
    rw [taintAbsIds_apply]; exact hfresh_c
  have htys_t : (taintAbsIds c_ids true (substGStateFanout tps θ Ω₀)).envTypesPreserved
      (taintAbsIds c_ids true (substGStateFanout tps θ Ω_n)) = true := htys_args
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy Ω_call (substGVal θ v_out)) (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]; exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy Ω_call (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := fun _ => by
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hfilter_len : (newAbs_c.filter (!·.isStatic)).length =
      ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length := by
    dsimp only [newAbs_c]; rw [List.filter_map, List.length_map]; congr 1
  have hp_len : newAbs_p_c.length = (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).length :=
    List.length_map _
  rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hinst_c hinst_p_c
  rw [habs_p] at hunw_c
  have hout_eq : (((.unit, Ω'.setIdent (.unnamed u) v_p) :: S_unw).map fun p =>
      (p.1, taintAbsIds c_ids true (substGStateFanout tps θ p.2))) =
      (.unit, (taintAbsIds c_ids true (substGStateFanout tps θ Ω')).set (.unnamed u) (substGVal θ v_p)) ::
        (S_unw.map fun p => (p.1, taintAbsIds c_ids true (substGStateFanout tps θ p.2))) := by
    dsimp only [List.map, substGStateFanout, substGVal]
    rw [substGStateFanoutWith_setIdent, taintAbsIds_set]
  have hni' : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := hni
  have hnest_of : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] :=
    nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil hni'
  have hfd_nest_nil : fd.nestedInnerRegions = [] := by
    refine Eq.trans ?_ hnest_of
    simp [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf,
      LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, List.flatMap_map, Function.comp_def]
  have hinst_flat : LLBCSharp.InstSig (substGStateFanout tps θ Ω_n) fd.regions (fd.params.map Prod.snd)
      (argVals.map (substGVal θ)) fd.retTy newAbs_c (substGVal θ v_out) := by
    dsimp only [newAbs_c, substGVal]; simpa only [hni', ↓reduceIte] using hinst_c
  have hinst_p_flat : LLBCSharp.InstSigPanic (substGStateFanout tps θ Ω_n) fd.regions (fd.params.map Prod.snd)
      (argVals.map (substGVal θ)) fd.retTy newAbs_p_c := by
    dsimp only [newAbs_p_c, substGVal]; simpa only [hni', ↓reduceIte] using hinst_p_c
  have hchild_flat' : (newAbs_c.filter (!·.isStatic)).map LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTys := by
    rw [hchild_flat, ← hfilter_len, List.map_eq_replicate_iff]
    exact fun A hA => (hmeta A (List.mem_filter.mp hA).1).2
  have hchild_p_flat' : newAbs_p_c.map LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTysPanic := by
    rw [hchild_p_flat, ← hp_len, List.map_eq_replicate_iff]
    exact fun A hA => (hmeta_p A hA).2.1
  rw [hcall_eq, hout_eq, ← taintAbsIds_applyCallSymbolicWithPanicITree c_ids true]
  exact .callSymbolicWithPanic hfd hargs_t (taintAbsIds_instSig c_ids true hinst_flat) habs_ok
    hres_t hlook_t hover_c hupd_t hfresh_t hsize_p hsize_v htys_t hfd_ret_regs hty_out hty_p hty_bor
    hchild_flat' (fun A hA => by rw [hfd_nest_nil, hfd_pure]; exact (hmeta A hA).1) hfd_outlives
    (taintAbsIds_instSigPanic c_ids true hinst_p_flat) hchild_p_flat'
    (fun A hA => by rw [hfd_nest_nil, hfd_pure]; exact (hmeta_p A hA).1) hunw_c

private theorem symEvalStmtGen_callSymbolicWithPanic_fanout_lower_dag {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (g_ids : List LLBCSharp.AbsId)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {Ω₀ Ω_n Ω_abs Ω_panic_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs newAbs_panic : List GRegionAbs} {v_out v_p : GVal}
    {u : LLBCSharp.Unnamed} {S_unw : List (LLBCSharp.Outcome × GState)}
    {fd : LLBCSharp.FunDecl}
    (hni : fd.nestedInnerRegionsDag ≠ [])
    (hinv₀ : FanoutStmtInv tps θ Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = [])
    (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hfd_ret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (hmt_args : hargs.MoveTyEqFanout)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hinst_panic : GInstSigPanic tps sig tyInst regMap Ω_n argVals newAbs_panic Ω_panic_abs)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      tvarSymProjOk tps θ τ = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hnbd_fd : ∀ c ∈ fd.nestedInnerRegionsDag, noNestBeforeDirDagList c (fd.params.map Prod.snd) = true)
    (hchild_dag : fd.callExpectedChildTysDag =
      List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [] ∧
      fd.callExpectedEdgeTysDag =
        ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd))
    (hchild_p_dag : fd.callExpectedChildTysDagPanic =
      List.replicate (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).length [] ∧
      fd.callExpectedEdgeTysDagPanic =
        (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map (fun A => A.edgeOutTys.map Prod.snd))
    (hok_t : (fd.hasNonStaticMutSignature && (sig.pureShrOk && !sig.emitBack)) = true →
      (∀ B ∈ newAbs, B.absId ∈ g_ids) ∧ (∀ B ∈ newAbs_panic, B.absId ∈ g_ids))
    (hok_f : (fd.hasNonStaticMutSignature && (sig.pureShrOk && !sig.emitBack)) = false →
      (∀ B ∈ newAbs, B.absId ∉ g_ids) ∧ (∀ B ∈ newAbs_panic, B.absId ∉ g_ids))
    (k_ok k_unw : LLBCSharp.ContITree E R)
    (K_unw : List (LLBCSharp.ContITree E R))
    (hunw_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω_panic_abs))
      (substGStmtSym θ onUnwind)
      (S_unw.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
      K_unw k_unw) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ (.call dest fnName args onUnwind))
      ((((.unit, Ω'.setIdent (.unnamed u) v_p)) :: S_unw).map fun p =>
        (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
      (k_ok :: K_unw)
      (LLBCSharp.applyCallSymbolicDagWithPanicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd
        ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).map (fun A =>
          if fd.hasNonStaticMutSignature && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
        ((substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map (fun A =>
          if fd.hasNonStaticMutSignature && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw) := by
  let c_ids := expandFanoutAbsIds tps θ g_ids
  let b_call := fd.hasNonStaticMutSignature
  let newAbs_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs).map (fun A =>
    if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
  let newAbs_p_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map (fun A =>
    if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
  have her_n := evalArgsGen_erasedAbsEmptyVals_fanout tps θ hinv₀.1 hargs
  have huniq_n := evalArgsGen_uniqueAbsAt_fanout hinv₀.2.2 hargs
  have htys_args := evalArgsGen_envTypesPreserved_fanout tps θ hargs hinv₀.1 hinv₀.2.2 hmt_args
  have hargs_c := evalArgsGen_substFanout hval hinv₀.1 hinv₀.2.2 hargs
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      noNestBeforeDirDagList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true := by
    intro c hc; rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hc; rw [← hfd_params]; exact hnbd_fd c hc
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_substFanout_liftNoPureShr hval himp himp_none himp_uniq
    htp_uniq htp_nodup htvar_ns htvar_deep hinst her_n huniq_n hreg_disj
    hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
    htvar_er habs_sc hfreshEdges hnbd b_call
  obtain ⟨_, _, hmeta_false⟩ := gInstSig_substFanout_liftNoPureShr hval himp himp_none himp_uniq
    htp_uniq htp_nodup htvar_ns htvar_deep hinst her_n huniq_n hreg_disj
    hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
    htvar_er habs_sc hfreshEdges hnbd false
  obtain ⟨hinst_p_c, habs_p_eq, hmeta_p⟩ := SubstPanicFanout.substGInstSigPanicFanout_liftNoPureShr
    hval himp himp_none himp_uniq htp_uniq htp_nodup htvar_ns htvar_deep hinst_panic her_n huniq_n
    hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs
    htvar_er habs_sc hfreshEdges hnbd b_call
  obtain ⟨_, _, hmeta_p_false⟩ := SubstPanicFanout.substGInstSigPanicFanout_liftNoPureShr
    hval himp himp_none himp_uniq htp_uniq htp_nodup htvar_ns htvar_deep hinst_panic her_n huniq_n
    hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs
    htvar_er habs_sc hfreshEdges hnbd false
  have her_abs := gInstSig_erasedAbsEmptyVals_fanout hinst her_n hp_exp hr_exp
  have huniq_abs := gInstSig_uniqueAbsAt himp_uniq htp_nodup hinst hreg_disj huniq_n
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ :=
    updatePlaceGen_substFanout tps θ her_abs huniq_abs hupd
  have hfresh_c : (substGStateFanout tps θ Ω') (.unnamed u) = none := by
    rw [substGStateFanout, substGStateFanoutWith_lookupIdent?, hfresh]; rfl
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp only [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, List.map_map]; rfl
  have habs_ok : taintAbsIds c_ids true (substGStateFanout tps θ Ω_abs) =
      (taintAbsIds c_ids true (substGStateFanout tps θ Ω_n)).pushAbsList newAbs_c :=
    taintAbsIds_pushAbsList_call_eq g_ids b_call (sig.pureShrOk && !sig.emitBack) newAbs Ω_n Ω_abs habs_eq
      (fun A hA => (hmeta_false A (List.mem_map.mpr ⟨A, hA, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩)).1)
      (fun h => (hok_t h).1) (fun h => (hok_f h).1)
  have habs_p : taintAbsIds c_ids true (substGStateFanout tps θ Ω_panic_abs) =
      (taintAbsIds c_ids true (substGStateFanout tps θ Ω_n)).pushAbsList newAbs_p_c :=
    taintAbsIds_pushAbsList_call_eq g_ids b_call (sig.pureShrOk && !sig.emitBack) newAbs_panic Ω_n Ω_panic_abs habs_p_eq
      (fun A hA => by
        have hm := hmeta_p_false A (List.mem_map.mpr ⟨A, hA, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩)
        rw [hm.2.2]; exact hm.1)
      (fun h => (hok_t h).2) (fun h => (hok_f h).2)
  let Ω_call := taintAbsIds c_ids true (substGStateFanout tps θ Ω_abs)
  have hargs_t := taintAbsIds_evalArgs c_ids true hargs_c
  have hres_t : LLBCSharp.ResolvePlace Ω_call .mut (substGPlaceSym θ dest) hc :=
    taintAbsIds_resolvePlace c_ids true hres_c
  have hlook_t : Ω_call.lookup hc = some (substGVal θ v_p) := by
    dsimp only [Ω_call]; rw [taintAbsIds_lookup]; exact hlook_c
  have hupd_t : Ω_call.update hc (substGVal θ v_out) =
      some (taintAbsIds c_ids true (substGStateFanout tps θ Ω')) := by
    dsimp only [Ω_call]; rw [taintAbsIds_update, hupd_c]; rfl
  have hfresh_t : (taintAbsIds c_ids true (substGStateFanout tps θ Ω')) (.unnamed u) = none := by
    rw [taintAbsIds_apply]; exact hfresh_c
  have htys_t : (taintAbsIds c_ids true (substGStateFanout tps θ Ω₀)).envTypesPreserved
      (taintAbsIds c_ids true (substGStateFanout tps θ Ω_n)) = true := htys_args
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy Ω_call (substGVal θ v_out)) (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]; exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy Ω_call (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := fun _ => by
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hfilter_len : (newAbs_c.filter (!·.isStatic)).length =
      ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length := by
    dsimp only [newAbs_c]; rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun A _ => by dsimp only [Function.comp_def, LLBCSharp.RegionAbs.isStatic]; split <;> rfl
  have hp_len : newAbs_p_c.length = (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).length :=
    List.length_map _
  rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hinst_c hinst_p_c
  rw [habs_p] at hunw_c
  have hout_eq : (((.unit, Ω'.setIdent (.unnamed u) v_p) :: S_unw).map fun p =>
      (p.1, taintAbsIds c_ids true (substGStateFanout tps θ p.2))) =
      (.unit, (taintAbsIds c_ids true (substGStateFanout tps θ Ω')).set (.unnamed u) (substGVal θ v_p)) ::
        (S_unw.map fun p => (p.1, taintAbsIds c_ids true (substGStateFanout tps θ p.2))) := by
    dsimp only [List.map, substGStateFanout, substGVal]
    rw [substGStateFanoutWith_setIdent, taintAbsIds_set]
  have hni' : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := hni
  have hinst_dag : LLBCSharp.InstSigDag (substGStateFanout tps θ Ω_n) fd.regions (fd.params.map Prod.snd)
      (argVals.map (substGVal θ)) fd.retTy fd.outlives newAbs_c (substGVal θ v_out) := by
    rw [hfd_outlives]; dsimp only [newAbs_c, substGVal]; simpa only [hni', ↓reduceIte] using hinst_c
  have hinst_p_dag : LLBCSharp.InstSigDagPanic (substGStateFanout tps θ Ω_n) fd.regions (fd.params.map Prod.snd)
      (argVals.map (substGVal θ)) fd.retTy fd.outlives newAbs_p_c := by
    rw [hfd_outlives]; dsimp only [newAbs_p_c, substGVal]; simpa only [hni', ↓reduceIte] using hinst_p_c
  have hchild_dag' : (newAbs_c.filter (!·.isStatic)).map LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTysDag := by
    rw [hchild_dag.1, ← hfilter_len, List.map_eq_replicate_iff]
    exact fun A hA => (hmeta A (List.mem_filter.mp hA).1).2
  have hedge_dag' : (newAbs_c.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag := by
    rw [hchild_dag.2]; dsimp only [newAbs_c]; rw [List.filter_map]
    have hf1 : ((!·.isStatic) ∘ fun A : LLBCSharp.RegionAbs =>
        if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) =
        (!·.isStatic) :=
      funext fun A => by dsimp only [Function.comp_def, LLBCSharp.RegionAbs.isStatic]; split <;> rfl
    rw [hf1, List.map_map]; refine List.map_congr_left fun A _ => ?_
    dsimp only [Function.comp_def]; split <;> rfl
  have hchild_p_dag' : newAbs_p_c.map LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTysDagPanic := by
    rw [hchild_p_dag.1, ← hp_len, List.map_eq_replicate_iff]
    exact fun A hA => (hmeta_p A hA).2.1
  have hedge_p_dag' : newAbs_p_c.map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDagPanic := by
    rw [hchild_p_dag.2]; dsimp only [newAbs_p_c]; rw [List.map_map]
    refine List.map_congr_left fun A _ => ?_
    dsimp only [Function.comp_def]; split <;> rfl
  rw [hcall_eq, hout_eq, ← taintAbsIds_applyCallSymbolicDagWithPanicITree c_ids true]
  exact .callSymbolicDagWithPanic hfd hargs_t (taintAbsIds_instSigDag c_ids true hinst_dag) habs_ok
    hres_t hlook_t hover_c hupd_t hfresh_t hsize_p hsize_v htys_t hfd_ret_regs hty_out hty_p hty_bor
    hchild_dag' hedge_dag' (fun A hA => by rw [hfd_pure]; exact (hmeta A hA).1)
    (taintAbsIds_instSigDagPanic c_ids true hinst_p_dag) hchild_p_dag' hedge_p_dag'
    (fun A hA => by rw [hfd_pure]; exact (hmeta_p A hA).1) hunw_c

private theorem synthCallWithPanicITree_eq_flat {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω₀_c : LLBCSharp.State) (dest_c : LLBCSharp.Place)
    (fnName : LLBC.FunName) (args_c : List LLBCSharp.Operand) (fd : LLBCSharp.FunDecl)
    (baseAbs baseAbs_p : List LLBCSharp.RegionAbs) (v_out_c v_p_c : LLBCSharp.Val)
    (u : LLBCSharp.Unnamed) (k_ok k_unw : LLBCSharp.ContITree E R)
    (hni : fd.nestedInnerRegionsDag = []) (hnest : fd.nestedInnerRegions = []) :
    (let isDag := !fd.nestedInnerRegionsDag.isEmpty
     let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
     let newAbs_c := baseAbs.map (fun A =>
       if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
     let newAbs_p_c := baseAbs_p.map (fun A =>
       if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
     if isDag then
       LLBCSharp.applyCallSymbolicDagWithPanicITree fnEnv Ω₀_c dest_c fnName args_c fd newAbs_c newAbs_p_c v_out_c v_p_c u k_ok k_unw
     else
       LLBCSharp.applyCallSymbolicWithPanicITree fnEnv Ω₀_c dest_c fnName args_c fd newAbs_c newAbs_p_c v_out_c v_p_c u k_ok k_unw) =
    LLBCSharp.applyCallSymbolicWithPanicITree fnEnv Ω₀_c dest_c fnName args_c fd
      (baseAbs.map (fun A => if false && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
      (baseAbs_p.map (fun A => if false && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
      v_out_c v_p_c u k_ok k_unw := by
  dsimp only
  rw [hni, hnest]
  rfl

private theorem synthCallWithPanicITree_eq_dag {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω₀_c : LLBCSharp.State) (dest_c : LLBCSharp.Place)
    (fnName : LLBC.FunName) (args_c : List LLBCSharp.Operand) (fd : LLBCSharp.FunDecl)
    (baseAbs baseAbs_p : List LLBCSharp.RegionAbs) (v_out_c v_p_c : LLBCSharp.Val)
    (u : LLBCSharp.Unnamed) (k_ok k_unw : LLBCSharp.ContITree E R)
    (hisDag : (!fd.nestedInnerRegionsDag.isEmpty) = true) :
    (let isDag := !fd.nestedInnerRegionsDag.isEmpty
     let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
     let newAbs_c := baseAbs.map (fun A =>
       if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
     let newAbs_p_c := baseAbs_p.map (fun A =>
       if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
     if isDag then
       LLBCSharp.applyCallSymbolicDagWithPanicITree fnEnv Ω₀_c dest_c fnName args_c fd newAbs_c newAbs_p_c v_out_c v_p_c u k_ok k_unw
     else
       LLBCSharp.applyCallSymbolicWithPanicITree fnEnv Ω₀_c dest_c fnName args_c fd newAbs_c newAbs_p_c v_out_c v_p_c u k_ok k_unw) =
    LLBCSharp.applyCallSymbolicDagWithPanicITree fnEnv Ω₀_c dest_c fnName args_c fd
      (baseAbs.map (fun A => if fd.hasNonStaticMutSignature && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
      (baseAbs_p.map (fun A => if fd.hasNonStaticMutSignature && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
      v_out_c v_p_c u k_ok k_unw := by
  dsimp only
  rw [hisDag]
  rfl

/-! ## Section 2: Call-Aware Synthesis, Validity, Taint-Ok, and Invariants -/

def callTaintIdsFanout (prog : LLBCSharp.Prog) (fnName : LLBC.FunName) (sig : GFunSig)
    (newAbs : List GRegionAbs) : List LLBCSharp.AbsId :=
  match prog.findFun? fnName with
  | none => []
  | some fd => if callNeedTaintFanout fd sig then newAbs.map GRegionAbs.absId else []

mutual

def collectCallTaintIdsFanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (prog : LLBCSharp.Prog) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → List LLBCSharp.AbsId
  | _, _, _, .reorg _ heval => collectCallTaintIdsFanoutCall prog heval
  | _, _, _, .skip _ | _, _, _, .output _ _ | _, _, _, .assign _ _ _
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => []
  | _, _, _, .seq heval₀ hcont =>
    collectCallTaintIdsFanoutCall prog heval₀ ++ collectCallTaintIdsContFanoutCall prog hcont
  | _, _, _, .ifTrue _ heval | _, _, _, .ifFalse _ heval
  | _, _, _, .matchSumLeft _ _ heval | _, _, _, .matchSumRight _ _ heval
  | _, _, _, .postReorg heval _ _ | _, _, _, .join heval _ _
  | _, _, _, .postSplitPendingAndClear heval .. => collectCallTaintIdsFanoutCall prog heval
  | _, _, _, .ifSymbolic _ _ he₀ he₁ =>
    collectCallTaintIdsFanoutCall prog he₀ ++ collectCallTaintIdsFanoutCall prog he₁
  | _, _, _, .callSymbolic (fnName := fnName) (sig := sig) (newAbs := newAbs) .. =>
    callTaintIdsFanout prog fnName sig newAbs
  | _, _, _, .callSymbolicWithPanic (fnName := fnName) (sig := sig) (newAbs := newAbs)
      (newAbs_panic := newAbs_panic) (hunw := hunw) .. =>
    callTaintIdsFanout prog fnName sig (newAbs ++ newAbs_panic) ++
      collectCallTaintIdsFanoutCall prog hunw

def collectCallTaintIdsContFanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (prog : LLBCSharp.Prog) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → List LLBCSharp.AbsId
  | _, _, _, .nil _ => []
  | _, _, _, .consUnit heval₁ hrest =>
    collectCallTaintIdsFanoutCall prog heval₁ ++ collectCallTaintIdsContFanoutCall prog hrest
  | _, _, _, .consOther _ hrest => collectCallTaintIdsContFanoutCall prog hrest

end

private theorem evalOpGen_abs_eq {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      EvalOpGen tps Ω op v Ω' → Ω'.abs = Ω.abs
  | _, _, _, _, .move _ hres _ _ hupd _ => by
    have hna : _ := resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)
    rcases hres with hres
    cases ‹GHole› with
    | inVar id vh =>
      dsimp only [GState.updateHole?] at hupd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
      rcases hupd with ⟨_, _, _, _, rfl⟩; rfl
    | inAbs _ _ _ => simp [GHole.insideAbs] at hna
    | _ => cases hupd
  | _, _, _, _, .copy _ _ | _, _, _, _, .const _ | _, _, _, _, .unit => rfl
  | _, _, _, _, .sumLeft he | _, _, _, _, .sumRight he => evalOpGen_abs_eq he
  | _, _, _, _, .pair h0 h1 _ => (evalOpGen_abs_eq h1).trans (evalOpGen_abs_eq h0)

private theorem evalArgsGen_abs_eq {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      EvalArgsGen tps Ω ops vs Ω' → Ω'.abs = Ω.abs
  | _, _, _, _, .nil _ => rfl
  | _, _, _, _, .cons h0 ht => (evalArgsGen_abs_eq ht).trans (evalOpGen_abs_eq h0)

private theorem callSymbolic_fanoutInv_post {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {args : List GOperand}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {v_out v_p : GVal} {newAbs : List GRegionAbs} {u : LLBCSharp.Unnamed}
    (hinv₀ : FanoutStmtInv tps θ Ω₀)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) :
    FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p) :=
  let her_n := evalArgsGen_erasedAbsEmptyVals_fanout tps θ hinv₀.1 hargs
  let hadj_n := evalArgsGen_pipePairsAdjacent_fanout hinv₀.2.1 hargs
  let huniq_n := evalArgsGen_uniqueAbsAt_fanout hinv₀.2.2 hargs
  let her_abs := gInstSig_erasedAbsEmptyVals_fanout hinst her_n hp_exp hr_exp
  let hadj_abs := gInstSig_pipePairsAdjacent himp_uniq htp_nodup hinst hreg_disj hadj_n hfreshEdges
  let huniq_abs := gInstSig_uniqueAbsAt himp_uniq htp_nodup hinst hreg_disj huniq_n
  ⟨erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen_fanout tps θ her_abs hupd) _ _,
   pipePairsAdjacent_setIdent (pipePairsAdjacent_updatePlaceGen_fanout hadj_abs hupd) _ _,
   fun aid => uniqueAbsAt_setIdent (uniqueAbsAt_updatePlaceGen_fanout huniq_abs hupd aid) _ _⟩

private theorem fd_ret_regs_of_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {regs : List LLBC.RegionVar} {τ_gen : GTy} {fd_regs : List LLBC.RegionVar} {fd_retTy : LLBCSharp.Ty}
    (hregs_eq : fd_regs = (regs ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
    (hret_eq : fd_retTy = substGTySym θ τ_gen)
    (hr_sh : τ_gen.nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ τ_gen.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, τ_gen.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ regs ++ implicitRegsGen tps) :
    ∀ ρ ∈ fd_retTy.nonStaticRegions, ρ ∈ fd_regs := by
  intro ρ hρ_ns
  obtain ⟨hρ, hne_st⟩ : ρ ∈ fd_retTy.allRegions ∧ ρ ≠ LLBCSharp.staticRegion := by
    simpa [LLBCSharp.Ty.nonStaticRegions, bne_iff_ne] using hρ_ns
  rw [hret_eq] at hρ
  rw [SubstGInstSigFanout.substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ_gen hr_sh
    (fun r hr => (hr_exp r hr).1), List.mem_flatMap] at hρ
  rcases hρ with ⟨r, hr_mem, hρ_map⟩
  have hr_cont := (SubstGInstSigFanout.containsRegion_gen_iff_mem_allRegionsGen himp_none r τ_gen).mpr hr_mem
  rcases hr_regs r hr_cont with rfl | hr_in
  · rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, List.mem_singleton] at hρ_map
    exact absurd hρ_map hne_st
  · rw [hregs_eq, List.mem_flatMap]
    exact ⟨r, hr_in, mem_mapRegionDedup_iff.mpr hρ_map⟩

mutual

noncomputable def synthSymEvalStmtGenITreeFanoutCall {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S →
      List (LLBCSharp.ContITree E R) → LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks =>
    lowerReorgGenContFanout tps θ hreorg
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .seq heval₀ hcont, ks =>
    let K₀ := synthSymEvalContGenITreeFanoutCall reorgHint relHint prog fnEnv θ hcont ks
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval₀ K₀
  | _, _, _, .ifTrue _ heval, ks =>
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifFalse _ heval, ks =>
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic (Ω := Ω) (op := op) (S₀ := S₀) _ _ heval₀ heval₁, ks =>
    let k₀ := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval₀ (ks.take S₀.length)
    let k₁ := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval₁ (ks.drop S₀.length)
    fun ρ => ITree.bind
      (LLBCSharp.translateOperandITree (substGStateFanout tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ
        | .lit (.bool false) => k₁ ρ
        | _ => ITree.ub
  | _, _, _, .matchSumLeft _ _ heval, ks =>
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGStateFanout tps θ Ω) (substGPlaceSym θ p)
      (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .panic _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .abort _, _ => fun _ => ITree.abort
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω₀, _, _, .callSymbolic (dest := dest) (fnName := fnName) (args := args) (sig := _sig)
      (newAbs := newAbs) (v_out := v_out) (v_p := v_p) (u := u) .., ks =>
    match prog.findFun? fnName with
    | none => fun _ => ITree.ub
    | some fd =>
      let isDag := !fd.nestedInnerRegionsDag.isEmpty
      let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
      let newAbs_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs).map
        (fun A => if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
      let k := ks.headD (fun _ => ITree.ub)
      if isDag then
        LLBCSharp.applyCallSymbolicDagITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
      else
        LLBCSharp.applyCallSymbolicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k
  | Ω₀, _, _, .callSymbolicWithPanic (dest := dest) (fnName := fnName) (args := args)
      (newAbs := newAbs) (newAbs_panic := newAbs_panic) (v_out := v_out) (v_p := v_p)
      (u := u) (hunw := hunw) .., ks =>
    match prog.findFun? fnName with
    | none => fun _ => ITree.ub
    | some fd =>
      let isDag := !fd.nestedInnerRegionsDag.isEmpty
      let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
      let newAbs_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs).map
        (fun A => if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
      let newAbs_p_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map
        (fun A => if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
      let k_ok := ks.headD (fun _ => ITree.ub)
      let k_unw := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ hunw (ks.drop 1)
      if isDag then
        LLBCSharp.applyCallSymbolicDagWithPanicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c newAbs_p_c (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw
      else
        LLBCSharp.applyCallSymbolicWithPanicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c newAbs_p_c (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (aid := aid) (pre := pre)
      (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (targets := targets) heval .., ks =>
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r
    synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval [k_mid]

noncomputable def synthSymEvalContGenITreeFanoutCall {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S →
      List (LLBCSharp.ContITree E R) → List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    let k_unit := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval₁ (ks.take S₁.length)
    let K₀_rest := synthSymEvalContGenITreeFanoutCall reorgHint relHint prog fnEnv θ hrest (ks.drop S₁.length)
    k_unit :: K₀_rest
  | _, _, _, .consOther _ hrest, ks =>
    let k := ks.headD (fun _ => ITree.ub)
    let K₀_rest := synthSymEvalContGenITreeFanoutCall reorgHint relHint prog fnEnv θ hrest (ks.drop 1)
    k :: K₀_rest

end

mutual

def symEvalStmtGen_validFanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval =>
    hreorg.validFanout false tps θ ∧ symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval
  | _, _, _, .skip _ => True
  | _, _, _, .seq heval₀ hcont =>
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval₀ ∧
    symEvalContGen_validFanoutCall reorgHint relHint prog θ hcont
  | _, _, _, .ifTrue hcond heval =>
    hcond.MoveTyEqFanout ∧ symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval
  | _, _, _, .ifFalse hcond heval =>
    hcond.MoveTyEqFanout ∧ symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    hcond.MoveTyEqFanout ∧ Ω'.noSymBFanout σ ∧
    Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false)) ∧
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval₀ ∧
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval₁
  | _, _, _, .matchSumLeft _ _ heval => symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval
  | _, _, _, .matchSumRight _ _ heval => symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval
  | _, _, _, .output _ _ => True
  | _, _, _, .assign hrv _ _ => hrv.MoveTyEqFanout
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic (fnName := fnName) (sig := sig) (tyInst := tyInst) (regMap := regMap)
      (Ω_n := Ω_n) (newAbs := newAbs) (hargs := hargs) .. =>
    hargs.MoveTyEqFanout ∧
    ∃ fd, prog.findFun? fnName = some fd ∧
      fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ) ∧
      fd.params.map Prod.snd =
        (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ) ∧
      fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) ∧
      fd.outlives = [] ∧
      fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
      (∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.nestedMutShapeOkGen tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        noDeepAdtShrGenAt 0 τ = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ r, τ.containsRegion tps r = true →
          r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        tvarSymProjOk tps θ τ = true) ∧
      (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
        ExplicitRegScoped tps θ ρ) ∧
      (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true ∧
      (∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
        ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
            some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) ∧
      (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
        τ.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
        (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
        (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions)) ∧
      (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧
      (∀ c ∈ fd.nestedInnerRegionsDag, noNestBeforeDirDagList c (fd.params.map Prod.snd) = true) ∧
      (fd.nestedInnerRegionsDag = [] →
        fd.callExpectedChildTys =
          List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length []) ∧
      (fd.nestedInnerRegionsDag ≠ [] →
        fd.callExpectedChildTysDag =
          List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [] ∧
        fd.callExpectedEdgeTysDag =
          ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd))
  | _, _, _, .callSymbolicWithPanic (fnName := fnName) (sig := sig) (tyInst := tyInst) (regMap := regMap)
      (Ω_n := Ω_n) (newAbs := newAbs) (newAbs_panic := newAbs_panic) (hargs := hargs) (hunw := hunw) .. =>
    hargs.MoveTyEqFanout ∧
    (∃ fd, prog.findFun? fnName = some fd ∧
      fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ) ∧
      fd.params.map Prod.snd =
        (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ) ∧
      fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) ∧
      fd.outlives = [] ∧
      fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
      (∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.nestedMutShapeOkGen tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        noDeepAdtShrGenAt 0 τ = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ r, τ.containsRegion tps r = true →
          r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        tvarSymProjOk tps θ τ = true) ∧
      (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
        ExplicitRegScoped tps θ ρ) ∧
      (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true ∧
      (∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
        ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
            some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) ∧
      (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
        τ.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
        (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
        (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions)) ∧
      (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧
      (∀ c ∈ fd.nestedInnerRegionsDag, noNestBeforeDirDagList c (fd.params.map Prod.snd) = true) ∧
      (fd.nestedInnerRegionsDag = [] →
        fd.callExpectedChildTys =
          List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length []) ∧
      (fd.nestedInnerRegionsDag ≠ [] →
        fd.callExpectedChildTysDag =
          List.replicate ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).length [] ∧
        fd.callExpectedEdgeTysDag =
          ((substGAbsListFanout false (fun _ => 0) tps θ newAbs).filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd)) ∧
      (fd.nestedInnerRegionsDag = [] →
        fd.callExpectedChildTysPanic =
          List.replicate (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).length []) ∧
      (fd.nestedInnerRegionsDag ≠ [] →
        fd.callExpectedChildTysDagPanic =
          List.replicate (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).length [] ∧
        fd.callExpectedEdgeTysDagPanic =
          (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic).map (fun A => A.edgeOutTys.map Prod.snd))) ∧
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ hunw
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback =>
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout false tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickReorgBack reorgHint (hback q hq)).2.2.2.validFanout false tps θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback =>
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validFanout tps θ)
  | _, _, _, .postSplitPendingAndClear (Ω₂ := Ω₂) (aid := aid) (pre := pre) (ℓ := ℓ)
      (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval .. =>
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval ∧
    ((substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValidFanout false tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)

def symEvalContGen_validFanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest =>
    symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval₁ ∧
    symEvalContGen_validFanoutCall reorgHint relHint prog θ hrest
  | _, _, _, .consOther _ hrest =>
    symEvalContGen_validFanoutCall reorgHint relHint prog θ hrest

end

mutual

def SymEvalStmtGenCallTaintOk_fan {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (prog : LLBCSharp.Prog) (g_ids : List LLBCSharp.AbsId) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg _ he => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he
  | _, _, _, .skip _ => True
  | _, _, _, .seq he₀ hc =>
    SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he₀ ∧
    SymEvalContGenCallTaintOk_fan relHint prog g_ids hc
  | _, _, _, .ifTrue _ he => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he
  | _, _, _, .ifFalse _ he => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ =>
    SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he₀ ∧
    SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he₁
  | _, _, _, .matchSumLeft _ _ he => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he
  | _, _, _, .matchSumRight _ _ he => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he
  | _, _, _, .output _ _ => True
  | _, _, _, .assign _ _ _ => True
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic (fnName := fnName) (sig := sig) (newAbs := newAbs) .. =>
    match prog.findFun? fnName with
    | none => False
    | some fd =>
      if callNeedTaintFanout fd sig then ∀ B ∈ newAbs, B.absId ∈ g_ids
      else ∀ B ∈ newAbs, B.absId ∉ g_ids
  | _, _, _, .callSymbolicWithPanic (fnName := fnName) (sig := sig) (newAbs := newAbs)
      (newAbs_panic := newAbs_panic) (hunw := hunw) .. =>
    (match prog.findFun? fnName with
     | none => False
     | some fd =>
       if callNeedTaintFanout fd sig then
         (∀ B ∈ newAbs, B.absId ∈ g_ids) ∧ (∀ B ∈ newAbs_panic, B.absId ∈ g_ids)
       else
         (∀ B ∈ newAbs, B.absId ∉ g_ids) ∧ (∀ B ∈ newAbs_panic, B.absId ∉ g_ids)) ∧
    SymEvalStmtGenCallTaintOk_fan relHint prog g_ids hunw
  | _, _, _, .postReorg he _ _ => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he
  | _, _, _, .join (S₀ := S₀) (S := S) he hjoin hback =>
    SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      StateRelGenTaintOk_fan g_ids true (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      StateRelGenTaintOk_fan g_ids true (pickRelBack relHint (hback q hq)).2.2.2)
  | _, _, _, .postSplitPendingAndClear he .. => SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he

def SymEvalContGenCallTaintOk_fan {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (prog : LLBCSharp.Prog) (g_ids : List LLBCSharp.AbsId) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr =>
    SymEvalStmtGenCallTaintOk_fan relHint prog g_ids he₁ ∧
    SymEvalContGenCallTaintOk_fan relHint prog g_ids hr
  | _, _, _, .consOther _ hr => SymEvalContGenCallTaintOk_fan relHint prog g_ids hr

end

mutual

def StmtInvPreservedFanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | Ω, _, _, .reorg (Ω₁ := Ω') _ he =>
    (FanoutStmtInv tps θ Ω → FanoutStmtInv tps θ Ω') ∧ StmtInvPreservedFanoutCall reorgHint relHint θ he
  | _, _, _, .skip _ | _, _, _, .output _ _ | _, _, _, .assign _ _ _
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .seq he₀ hc =>
    StmtInvPreservedFanoutCall reorgHint relHint θ he₀ ∧ ContInvPreservedFanoutCall reorgHint relHint θ hc
  | _, _, _, .ifTrue _ he => StmtInvPreservedFanoutCall reorgHint relHint θ he
  | _, _, _, .ifFalse _ he => StmtInvPreservedFanoutCall reorgHint relHint θ he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ =>
    StmtInvPreservedFanoutCall reorgHint relHint θ he₀ ∧ StmtInvPreservedFanoutCall reorgHint relHint θ he₁
  | _, _, _, .matchSumLeft _ _ he => StmtInvPreservedFanoutCall reorgHint relHint θ he
  | _, _, _, .matchSumRight _ _ he => StmtInvPreservedFanoutCall reorgHint relHint θ he
  | Ω₀, _, _, .callSymbolic (Ω' := Ω') (v_p := v_p) (u := u) .. =>
    FanoutStmtInv tps θ Ω₀ → FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p)
  | Ω₀, _, _, .callSymbolicWithPanic (Ω_panic_abs := Ω_panic_abs) (Ω' := Ω') (v_p := v_p)
      (u := u) (hunw := hunw) .. =>
    (FanoutStmtInv tps θ Ω₀ →
      FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p) ∧
      FanoutStmtInv tps θ Ω_panic_abs) ∧
    StmtInvPreservedFanoutCall reorgHint relHint θ hunw
  | _, _, _, .postReorg (S₀ := S₀) (S := S) he _ hback =>
    StmtInvPreservedFanoutCall reorgHint relHint θ he ∧
    ∀ q (hq : q ∈ S), ∃ p ∈ S₀, (pickReorgBack reorgHint (hback q hq)).1 = p ∧
      (FanoutStmtInv tps θ p.2 → FanoutStmtInv tps θ q.2)
  | _, _, _, .join (S₀ := S₀) (S := S) he _ hback =>
    StmtInvPreservedFanoutCall reorgHint relHint θ he ∧
    ∀ q (hq : q ∈ S), ∃ p ∈ S₀, (pickRelBack relHint (hback q hq)).1 = p ∧
      (FanoutStmtInv tps θ p.2 → FanoutStmtInv tps θ q.2)
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (aid := aid) (pre := pre) (suf := suf)
      (τ_in := τ_in) (v_gb := v_gb) (targets := targets) he .. =>
    StmtInvPreservedFanoutCall reorgHint relHint θ he ∧
    (FanoutStmtInv tps θ Ω →
      FanoutStmtInv tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)))

def ContInvPreservedFanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr =>
    StmtInvPreservedFanoutCall reorgHint relHint θ he₁ ∧ ContInvPreservedFanoutCall reorgHint relHint θ hr
  | _, _, _, .consOther _ hr => ContInvPreservedFanoutCall reorgHint relHint θ hr

end

mutual

theorem symEvalStmtGen_invPreserved_fanoutCall {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (θ : TySubst)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      symEvalStmtGen_validFanoutCall reorgHint relHint prog θ d → StmtInvPreservedFanoutCall reorgHint relHint θ d
  | _, _, _, .reorg hreorg heval, hv =>
    ⟨fun ⟨her, hadj, huniq⟩ =>
      ⟨erasedAbsEmptyVals_reorgGen tps θ hreorg her huniq hv.1,
       pipePairsAdjacent_reorgGen hreorg hadj,
       fun aid => uniqueAbsAt_reorgGen hreorg aid (huniq aid)⟩,
     symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.2⟩
  | _, _, _, .skip _, _ | _, _, _, .output _ _, _ | _, _, _, .assign _ _ _, _
  | _, _, _, .ret _, _ | _, _, _, .panic _, _ | _, _, _, .abort _, _ | _, _, _, .brk _ _, _
  | _, _, _, .cont _ _, _ => trivial
  | _, _, _, .callSymbolic (hargs := hargs) (hinst := hinst) (hupd := hupd) .., hv => fun hinv₀ => by
    obtain ⟨_, _, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, _, _, hr_exp, _, _, _, habs_sc,
      hfreshEdges, _⟩ := hv
    exact callSymbolic_fanoutInv_post himp_uniq htp_nodup hinv₀ hargs hinst hupd hreg_disj hp_exp
      hr_exp hfreshEdges
  | _, _, _, .callSymbolicWithPanic (hargs := hargs) (hinst := hinst) (hupd := hupd)
      (hinst_panic := hinst_panic) (hunw := hunw) .., hv =>
    ⟨fun hinv₀ => by
      obtain ⟨_, ⟨_, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, _, _, hr_exp, _, _, _, _,
        hfreshEdges, _⟩, _⟩ := hv
      have hinv_n : FanoutStmtInv tps θ _ :=
        ⟨evalArgsGen_erasedAbsEmptyVals_fanout tps θ hinv₀.1 hargs,
         evalArgsGen_pipePairsAdjacent_fanout hinv₀.2.1 hargs,
         evalArgsGen_uniqueAbsAt_fanout hinv₀.2.2 hargs⟩
      exact ⟨callSymbolic_fanoutInv_post himp_uniq htp_nodup hinv₀ hargs hinst hupd hreg_disj hp_exp
               hr_exp hfreshEdges,
             SubstPanicFanout.gInstSigPanic_fanoutStmtInv himp_uniq htp_nodup hinst_panic hinv_n
               hreg_disj hp_exp hfreshEdges⟩,
     symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup hunw hv.2.2⟩
  | _, _, _, .seq heval₀ hcont, hv =>
    ⟨symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval₀ hv.1,
     symEvalContGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup hcont hv.2⟩
  | _, _, _, .ifTrue _ heval, hv =>
    symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.2
  | _, _, _, .ifFalse _ heval, hv =>
    symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.2
  | _, _, _, .ifSymbolic _ _ heval₀ heval₁, hv =>
    ⟨symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval₀ hv.2.2.2.2.1,
     symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval₁ hv.2.2.2.2.2⟩
  | _, _, _, .matchSumLeft _ _ heval, hv =>
    symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv
  | _, _, _, .matchSumRight _ _ heval, hv =>
    symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv
  | _, _, _, .postReorg (S := S) heval _ hback, hv =>
    ⟨symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.1,
     fun q hq => by
      let w := pickReorgBack reorgHint (hback q hq)
      exact ⟨w.1, w.2.1.down, rfl, fun ⟨her, hadj, huniq⟩ =>
        ⟨erasedAbsEmptyVals_reorgGen tps θ w.2.2.2 her huniq (hv.2.2 q hq),
         pipePairsAdjacent_reorgGen w.2.2.2 hadj,
         fun aid => uniqueAbsAt_reorgGen w.2.2.2 aid (huniq aid)⟩⟩⟩
  | _, _, _, .join (S := S) heval _ hback, hv =>
    ⟨symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.1,
     fun q hq => by
      let w := pickRelBack relHint (hback q hq)
      exact ⟨w.1, w.2.1.down, rfl, fun ⟨her, hadj, huniq⟩ =>
        ⟨stateRelGen_erasedAbsEmptyVals_fan w.2.2.2 her,
         stateRelGen_pipePairsAdjacent_fan w.2.2.2 hadj (hv.2.2 q hq),
         stateRelGen_uniqueAbsAt_fan w.2.2.2 huniq⟩⟩⟩
  | _, _, _, .postSplitPendingAndClear heval htargets_ne htargets_nd htargets_disj _
      hA hA_vals huniqA hbor hnotInBor hnotInAbs hborTy _ _ hsize hty_gb hsplit_ign
      hupd₁ hupd₂ hpipes _ hfree_end _, hv =>
    ⟨symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.1,
     fun hinv =>
      postSplitPendingAndClear_fanoutInv htargets_ne htargets_nd htargets_disj hA hA_vals huniqA
        hbor hnotInBor hnotInAbs hborTy hsize hty_gb hupd₁ (hsplit_ign ▸ hupd₂)
        (fun t ht => let ⟨Ap, h1, h2, h3, _⟩ := hpipes t ht; ⟨Ap, h1, h2, h3⟩)
        hv.2 himp_uniq hfree_end hsplit_ign hinv⟩

theorem symEvalContGen_invPreserved_fanoutCall {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (θ : TySubst)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      symEvalContGen_validFanoutCall reorgHint relHint prog θ c → ContInvPreservedFanoutCall reorgHint relHint θ c
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .consUnit heval hrest, hv =>
    ⟨symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hv.1,
     symEvalContGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup hrest hv.2⟩
  | _, _, _, .consOther _ hrest, hv =>
    symEvalContGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup hrest hv

end

mutual

theorem symEvalStmtGen_inv_fanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    {reorgHint : ReorgHint tps} {relHint : RelHint tps} (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      FanoutStmtInv tps θ Ω → StmtInvPreservedFanoutCall reorgHint relHint θ d →
      ∀ p ∈ S, FanoutStmtInv tps θ p.2
  | _, _, _, .reorg _ he, hinv, hp, p, hmem =>
    symEvalStmtGen_inv_fanoutCall θ he (hp.1 hinv) hp.2 p hmem
  | _, _, _, .skip _, hinv, _, _, hmem | _, _, _, .ret _, hinv, _, _, hmem
  | _, _, _, .panic _, hinv, _, _, hmem | _, _, _, .brk _ _, hinv, _, _, hmem
  | _, _, _, .cont _ _, hinv, _, _, hmem => by
    rw [List.mem_singleton] at hmem; subst hmem; exact hinv
  | _, _, _, .abort _, _, _, _, hmem => by cases hmem
  | _, _, _, .seq he₀ hc, hinv, hp, p, hmem =>
    symEvalContGen_inv_fanoutCall θ hc (symEvalStmtGen_inv_fanoutCall θ he₀ hinv hp.1) hp.2 p hmem
  | _, _, _, .ifTrue hc he, hinv, hp, p, hmem | _, _, _, .ifFalse hc he, hinv, hp, p, hmem =>
    symEvalStmtGen_inv_fanoutCall θ he
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ hinv.1 hc,
       evalOpGen_pipePairsAdjacent_fanout hinv.2.1 hc,
       evalOpGen_uniqueAbsAt_fanout hinv.2.2 hc⟩ hp p hmem
  | _, _, _, .ifSymbolic hc _ he₀ he₁, hinv, hp, p, hmem => by
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ hinv.1 hc
    have hadj' := evalOpGen_pipePairsAdjacent_fanout hinv.2.1 hc
    have huniq' := evalOpGen_uniqueAbsAt_fanout hinv.2.2 hc
    rcases List.mem_append.mp hmem with hm | hm
    · exact symEvalStmtGen_inv_fanoutCall θ he₀
        ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
         pipePairsAdjacent_substSym_fanout hadj' _ _,
         uniqueAbsAt_substSym_fanout huniq' _ _⟩ hp.1 p hm
    · exact symEvalStmtGen_inv_fanoutCall θ he₁
        ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
         pipePairsAdjacent_substSym_fanout hadj' _ _,
         uniqueAbsAt_substSym_fanout huniq' _ _⟩ hp.2 p hm
  | _, _, _, .matchSumLeft _ _ he, hinv, hp, p, hmem
  | _, _, _, .matchSumRight _ _ he, hinv, hp, p, hmem =>
    symEvalStmtGen_inv_fanoutCall (reorgHint := reorgHint) (relHint := relHint) θ he hinv hp p hmem
  | _, _, _, .output _ _, hinv, _, _, hmem => by
    rw [List.mem_singleton] at hmem; subst hmem; exact hinv
  | _, _, _, .assign hrv hupd _, hinv, _, _, hmem => by
    rw [List.mem_singleton] at hmem; subst hmem
    exact ⟨erasedAbsEmptyVals_assign_fanout tps θ hinv.1 hrv hupd,
      pipePairsAdjacent_assign_fanout hinv.2.1 hrv hupd,
      uniqueAbsAt_assign_fanout hinv.2.2 hrv hupd⟩
  | _, _, _, .callSymbolic .., hinv, hp, _, hmem => by
    rw [List.mem_singleton] at hmem; subst hmem; exact hp hinv
  | _, _, _, .callSymbolicWithPanic (hunw := hunw) .., hinv, hp, p, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact (hp.1 hinv).1
    · exact symEvalStmtGen_inv_fanoutCall θ hunw (hp.1 hinv).2 hp.2 p hm
  | _, _, _, .postReorg he _ _, hinv, hp, q, hmem => by
    obtain ⟨p, hp_mem, _, hpr⟩ := hp.2 q hmem
    exact hpr (symEvalStmtGen_inv_fanoutCall θ he hinv hp.1 p hp_mem)
  | _, _, _, .join he _ _, hinv, hp, q, hmem => by
    obtain ⟨p, hp_mem, _, hpr⟩ := hp.2 q hmem
    exact hpr (symEvalStmtGen_inv_fanoutCall θ he hinv hp.1 p hp_mem)
  | _, _, _, .postSplitPendingAndClear he .., hinv, hp, _, hmem => by
    rw [List.mem_singleton] at hmem; subst hmem
    exact hp.2 (symEvalStmtGen_inv_fanoutCall θ he hinv hp.1 _ List.mem_cons_self)

theorem symEvalContGen_inv_fanoutCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    {reorgHint : ReorgHint tps} {relHint : RelHint tps} (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ q ∈ S₀, FanoutStmtInv tps θ q.2) → ContInvPreservedFanoutCall reorgHint relHint θ c →
      ∀ p ∈ S, FanoutStmtInv tps θ p.2
  | _, _, _, .nil _, _, _, _, hmem => by cases hmem
  | _, _, _, .consUnit he₁ hr, hinv₀, hp, p, hmem => by
    rcases List.mem_append.mp hmem with hm | hm
    · exact symEvalStmtGen_inv_fanoutCall θ he₁ (hinv₀ _ List.mem_cons_self) hp.1 p hm
    · exact symEvalContGen_inv_fanoutCall θ hr (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hp.2 p hm
  | _, _, _, .consOther _ hr, hinv₀, hp, p, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hinv₀ _ List.mem_cons_self
    · exact symEvalContGen_inv_fanoutCall θ hr (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hp p hm

end

/-! ## Section 3: Tainted Call-Aware Statement & Continuation Lowering -/

private theorem taintAbsIds_eq_of_abs_iff (ids₁ ids₂ : List LLBCSharp.AbsId) (Ω : LLBCSharp.State)
    (hiff : ∀ A ∈ Ω.abs, (A.absId ∈ ids₁ ↔ A.absId ∈ ids₂)) :
    taintAbsIds ids₁ true Ω = taintAbsIds ids₂ true Ω := by
  rcases Ω with ⟨env, abs⟩
  dsimp only [taintAbsIds_true]
  congr 1
  refine List.map_congr_left fun A hA => ?_
  by_cases h1 : A.absId ∈ ids₁
  · rw [taintAbsOf_mem_true h1, taintAbsOf_mem_true ((hiff A hA).mp h1)]
  · rw [taintAbsOf_not_mem true h1, taintAbsOf_not_mem true (fun h2 => h1 ((hiff A hA).mpr h2))]

private theorem taintAbsIds_taintAbsIds_eq_of_iff (ids₁ ids₂ ids₃ : List LLBCSharp.AbsId)
    (Ω : LLBCSharp.State) (hiff : ∀ id, (id ∈ ids₁ ∨ id ∈ ids₂) ↔ id ∈ ids₃) :
    taintAbsIds ids₁ true (taintAbsIds ids₂ true Ω) = taintAbsIds ids₃ true Ω := by
  rcases Ω with ⟨env, abs⟩
  simp only [taintAbsIds_true, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun A _ => ?_
  by_cases h1 : A.absId ∈ ids₁ <;> by_cases h2 : A.absId ∈ ids₂ <;>
    simp [taintAbsOf, taintAbsNoPureShr, List.contains_eq_mem, h1, h2, ← hiff A.absId]

private theorem mem_expandFanoutAbsIds_iff (tps : List TyParamDecl) (θ : TySubst)
    (ids : List LLBCSharp.AbsId) (id : LLBCSharp.AbsId) :
    id ∈ expandFanoutAbsIds tps θ ids ↔
      ∃ aid ∈ ids, ∃ idx < maxFanoutCount tps θ, id = fanoutAbsId aid idx := by
  simp only [expandFanoutAbsIds, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨aid, haid, idx, hidx, rfl⟩
    exact ⟨aid, haid, idx, hidx, rfl⟩
  · rintro ⟨aid, haid, idx, hidx, rfl⟩
    exact ⟨aid, haid, idx, hidx, rfl⟩

private theorem taintAbsIds_expand_filter_pre (tps : List TyParamDecl) (θ : TySubst)
    (g_ids g_callIds : List LLBCSharp.AbsId) (Ω₀ : GState)
    (hdisj : ∀ B ∈ Ω₀.abs, B.absId ∉ g_callIds) :
    taintAbsIds (expandFanoutAbsIds tps θ (g_ids.filter (fun aid => !g_callIds.contains aid))) true
        (substGStateFanout tps θ Ω₀) =
      taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀) := by
  refine taintAbsIds_eq_of_abs_iff _ _ _ fun A hA => ?_
  dsimp only [substGStateFanout, substGStateFanoutWith] at hA
  rw [mem_substGAbsListFanout_iff] at hA
  rcases hA with ⟨B, hB, hBm⟩
  obtain ⟨idx, cOpt, regs, rfl⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ
    (mkFanoutMeta tps θ Ω₀.abs) hBm
  dsimp only [substGRegionAbsOne]
  simp only [mem_expandFanoutAbsIds_iff, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨aid, ⟨haid, _⟩, idx', hidx', heq⟩
    exact ⟨aid, haid, idx', hidx', heq⟩
  · rintro ⟨aid, haid, idx', hidx', heq⟩
    have hbid : B.absId = aid := (fanoutAbsId_inj heq).1
    exact ⟨aid, ⟨haid, hbid ▸ hdisj B hB⟩, idx', hidx', heq⟩

private theorem taintAbsIds_expand_filter_post (tps : List TyParamDecl) (θ : TySubst)
    (g_ids g_callIds : List LLBCSharp.AbsId) (Ω_s : LLBCSharp.State)
    (hsub : ∀ aid ∈ g_callIds, aid ∈ g_ids) :
    taintAbsIds (expandFanoutAbsIds tps θ (g_ids.filter (fun aid => !g_callIds.contains aid))) true
        (taintAbsIds (expandFanoutAbsIds tps θ g_callIds) true Ω_s) =
      taintAbsIds (expandFanoutAbsIds tps θ g_ids) true Ω_s := by
  refine taintAbsIds_taintAbsIds_eq_of_iff _ _ _ Ω_s fun id => ?_
  simp only [mem_expandFanoutAbsIds_iff, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro (⟨aid, ⟨haid, _⟩, idx, hidx, heq⟩ | ⟨aid, haid, idx, hidx, heq⟩)
    · exact ⟨aid, haid, idx, hidx, heq⟩
    · exact ⟨aid, hsub aid haid, idx, hidx, heq⟩
  · rintro ⟨aid, haid, idx, hidx, heq⟩
    by_cases hc : aid ∈ g_callIds
    · exact Or.inr ⟨aid, hc, idx, hidx, heq⟩
    · exact Or.inl ⟨aid, ⟨haid, hc⟩, idx, hidx, heq⟩

private theorem substGRegionAbsFanout?_taint (g_ids c_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (m : List FanoutMeta) (B : GRegionAbs)
    (hcov : B.isErased tps θ = false → ∀ idx < B.fanoutCount tps θ,
      fanoutAbsId B.absId idx ∈ c_ids ↔ B.absId ∈ g_ids) :
    substGRegionAbsFanout? false (fun _ => 0) tps θ m (taintGRegionAbsOf g_ids true B) =
      (substGRegionAbsFanout? false (fun _ => 0) tps θ m B).map (taintAbsOf c_ids true) := by
  dsimp only [substGRegionAbsFanout?]
  rw [taintGRegionAbsOf_isErased, taintGRegionAbsOf_isFannedOut, taintGRegionAbsOf_fanoutRegions]
  cases hBer : B.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hOne : ∀ idx (regs : List LLBC.RegionVar) cOpt, idx < B.fanoutCount tps θ →
        (LLBCSharp.staticRegion ∈ regs ↔ LLBCSharp.staticRegion ∈ B.regions) →
        substGRegionAbsOne false (fun _ => 0) tps θ m (taintGRegionAbsOf g_ids true B) idx regs cOpt =
        taintAbsOf c_ids true (substGRegionAbsOne false (fun _ => 0) tps θ m B idx regs cOpt) := by
      intro idx regs cOpt hidx hst_iff
      have hiff := hcov hBer idx hidx
      dsimp only [substGRegionAbsOne, taintAbsOf, taintAbsNoPureShr, taintGRegionAbsOf]
      by_cases hg : B.absId ∈ g_ids
      · have hc : fanoutAbsId B.absId idx ∈ c_ids := hiff.mpr hg
        by_cases hst : LLBCSharp.staticRegion ∈ B.regions
        · have hst_r : LLBCSharp.staticRegion ∈ regs := hst_iff.mpr hst
          simp [hg, hc, hst, hst_r, GRegionAbs.isFannedOut]
        · have hst_r : LLBCSharp.staticRegion ∉ regs := fun h => hst (hst_iff.mp h)
          simp [hg, hc, hst, hst_r, GRegionAbs.isFannedOut]
      · have hc : fanoutAbsId B.absId idx ∉ c_ids := fun h => hg (hiff.mp h)
        simp [hg, hc, GRegionAbs.isFannedOut]
    have hfan_st_iff : LLBCSharp.staticRegion ∈ B.fanoutRegions tps θ ↔
        LLBCSharp.staticRegion ∈ B.regions := by
      constructor
      · intro hmem
        by_cases hBst : LLBCSharp.staticRegion ∈ B.regions
        · exact hBst
        · have hns : B.regions.contains LLBCSharp.staticRegion = false :=
            Bool.eq_false_iff.mpr (by simpa using hBst)
          have hfc := fanoutRegions_containsStatic_false hnc hns
          rw [List.contains_iff_mem.mpr hmem] at hfc; cases hfc
      · intro hBst
        rw [GRegionAbs.mem_fanoutRegions_iff, List.mem_flatMap]
        refine ⟨LLBCSharp.staticRegion, hBst, ?_⟩
        rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
        exact List.mem_cons_self
    cases hBf : B.isFannedOut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hOne 0 (B.fanoutRegions tps θ) none
        (GRegionAbs.fanoutCount_pos_of_not_erased hBer) hfan_st_iff
    · simp only [↓reduceIte, List.map_map]
      apply List.map_congr_left
      rintro ⟨c, idx⟩ hp
      dsimp only [Function.comp_def]
      have hmem_z := mem_zipIdx_reorg (B.fanoutRegions tps θ) 0 c idx hp
      have hidx_lt : idx < (B.fanoutRegions tps θ).length := by simpa using hmem_z.2.1
      have hc_mem : c ∈ B.fanoutRegions tps θ := List.mem_of_getElem? (by simpa using hmem_z.2.2)
      have hcnt : B.fanoutCount tps θ = (B.fanoutRegions tps θ).length := by
        simp [GRegionAbs.fanoutCount, hBer, hBf]
      refine hOne idx [c] (some c) (hcnt ▸ hidx_lt) ?_
      simp only [List.mem_singleton]
      constructor
      · intro hceq; subst hceq; exact hfan_st_iff.mp hc_mem
      · intro hBst
        have hlen1 : B.regions.length = 1 := by
          dsimp only [GRegionAbs.isFannedOut] at hBf
          simpa using (Bool.and_eq_true _ _ |>.mp hBf).2
        have hBregs : B.regions = [LLBCSharp.staticRegion] := by
          cases hregs : B.regions with
          | nil => simp [hregs] at hlen1
          | cons r rs =>
            cases rs with
            | cons _ _ => simp [hregs] at hlen1
            | nil =>
              rw [hregs, List.mem_singleton] at hBst
              subst hBst; rfl
        rw [fanoutRegions_static_of_noImpStatic θ hnoImpStatic hBregs, List.mem_singleton] at hc_mem
        exact hc_mem.symm
  · rfl

private theorem taintGStateAbsIds_pushAbs_taint_call (ids : List LLBCSharp.AbsId)
    (Ω : GState) (A : GRegionAbs) :
    taintGStateAbsIds ids true (Ω.pushAbs A) =
      (taintGStateAbsIds ids true Ω).pushAbs (taintGRegionAbsOf ids true A) := by
  simp [taintGStateAbsIds_true, GState.pushAbs]

private theorem taintGStateAbsIds_waitsReachable_call (ids : List LLBCSharp.AbsId)
    (Ω : GState) (src dst : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids true Ω).waitsReachable src dst = Ω.waitsReachable src dst := by
  have hgen : ∀ n (As : List GRegionAbs) s d,
      GState.waitsReachableAux (As.map (taintGRegionAbsOf ids true)) n s d =
        GState.waitsReachableAux As n s d := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro As s d
      dsimp only [GState.waitsReachableAux]
      have hfind : (As.map (taintGRegionAbsOf ids true)).find? (fun C => C.absId == s) =
          (As.find? (fun C => C.absId == s)).map (taintGRegionAbsOf ids true) := by
        induction As with
        | nil => rfl
        | cons C Cs ihc =>
          simp only [List.map_cons, List.find?_cons, taintGRegionAbsOf_absId]
          cases C.absId == s <;> simp [ihc]
      rw [hfind]
      cases As.find? (fun C => C.absId == s) with
      | none => rfl
      | some C => simp [taintGRegionAbsOf_waitsOn, ih]
  dsimp only [GState.waitsReachable, taintGStateAbsIds_true]
  simpa using hgen Ω.abs.length Ω.abs src dst

private theorem taintGRegionAbsOf_updateAbsNoPureShr_mem_call (ids : List LLBCSharp.AbsId)
    (Ω : GState) (aid : LLBCSharp.AbsId) {A₀ : GRegionAbs}
    (hlook : Ω.lookupAbs? aid = some A₀) (huniq : Ω.UniqueAbsAt aid)
    (hnotSt : A₀.regions.contains LLBCSharp.staticRegion = false) (h : aid ∈ ids) :
    taintGStateAbsIds ids true (Ω.updateAbsNoPureShr aid true) = taintGStateAbsIds ids true Ω := by
  simp only [taintGStateAbsIds_true, GState.updateAbsNoPureShr]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun A hA => ?_
  simp only [Function.comp_def, taintGRegionAbsOf]
  by_cases h1 : A.absId == aid
  · have heq : A.absId = aid := beq_iff_eq.mp h1
    have hAA₀ := uniqueAbsAt_all_eq_fan hlook huniq A hA heq
    subst hAA₀
    have hns : LLBCSharp.staticRegion ∉ A.regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnotSt; cases hnotSt
    simp [heq, h, hns]
  · simp [h1]

private theorem taintGStateAbsIds_updateAbsNoPureShr_not_mem_call (ids : List LLBCSharp.AbsId)
    (Ω : GState) (aid : LLBCSharp.AbsId) (h : aid ∉ ids) :
    taintGStateAbsIds ids true (Ω.updateAbsNoPureShr aid true) =
      (taintGStateAbsIds ids true Ω).updateAbsNoPureShr aid true := by
  simp only [taintGStateAbsIds_true, GState.updateAbsNoPureShr]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp only [Function.comp_def, taintGRegionAbsOf]
  by_cases h1 : A.absId == aid
  · have heq : A.absId = aid := beq_iff_eq.mp h1; simp [heq, h]
  · by_cases h2 : A.absId ∈ ids <;> by_cases h3 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2, h3]

private theorem taintGRegionAbsOf_with_projs_call (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ps : List GAbsProj) :
    taintGRegionAbsOf ids b { A with projs := ps } =
      { taintGRegionAbsOf ids b A with projs := ps } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_waitsOn_call (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ws : List LLBCSharp.AbsId) :
    taintGRegionAbsOf ids b { A with waitsOn := ws } =
      { taintGRegionAbsOf ids b A with waitsOn := ws } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_edgeOutIds_call (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (es : List LLBCSharp.AbsId) :
    taintGRegionAbsOf ids b { A with edgeOutIds := es } =
      { taintGRegionAbsOf ids b A with edgeOutIds := es } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintAbsOf_with_edgeOutTys_call (ids : List LLBCSharp.AbsId) (b : Bool)
    (B B₀ : LLBCSharp.RegionAbs) :
    { taintAbsOf ids b B with edgeOutTys := (taintAbsOf ids b B₀).edgeOutTys } =
      taintAbsOf ids b { B with edgeOutTys := B₀.edgeOutTys } := by
  cases b
  · rfl
  · by_cases h1 : B.absId ∈ ids <;> by_cases h2 : B₀.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, h1, h2]

private def castStateRelGenCall {tps : List TyParamDecl} {Ω₀ Ω₁ Ω₁' : GState}
    (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') : StateRelGen tps Ω₀ Ω₁ :=
  h ▸ d

private def taintStateRelGenCall {tps : List TyParamDecl} (ids : List LLBCSharp.AbsId) :
    {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) → StateRelGenTaintOk_fan ids true d →
      StateRelGen tps (taintGStateAbsIds ids true Ω₀) (taintGStateAbsIds ids true Ω₁)
  | _, _, .refl _, _ => .refl _
  | _, _, .trans h₀₁ h₁₂, h =>
    .trans (taintStateRelGenCall ids h₀₁ h.1) (taintStateRelGenCall ids h₁₂ h.2)
  | _, _, .toSymbolic hlook hna hpl hfr hupd hsz hty huniq, _ =>
    .toSymbolic (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hna hpl
      (by simpa [taintGStateAbsIds_freshSym] using hfr)
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz hty
      (by simpa [taintGStateAbsIds_uniqueAbsIn] using huniq)
  | _, _, .moveValue (u := u) (v := v) (Ω₁ := Ω₁) hlook hno hnb hna hupd hfr hsz hnbot hty, _ =>
    castStateRelGenCall (taintGStateAbsIds_setIdent ids true Ω₁ (.unnamed u) v).symm
      (.moveValue (Ω₁ := taintGStateAbsIds ids true Ω₁)
        (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hno hnb hna
        (by simp [taintGStateAbsIds_updateHole?, hupd]) (by simpa using hfr) hsz hnbot hty)
  | _, _, .toAbs (u := u) (As := As) hlook hta hnd hfr, hnin =>
    castStateRelGenCall
      (by rw [← taintGStateAbsIds_eraseIdent, taintGStateAbsIds_pushAbsList ids true _ (As := As) (fun _ => hnin rfl)])
      (.toAbs (u := u) (by simpa using hlook) hta hnd (fun A hA => by simpa using hfr A hA))
  | _, _, .toAbsSymB (u := u) (absId := aid) (regions := regs) (σ := σ) (τ := τ)
      hlook hfr hrg hfl hfg hregs hnoStaticReg hnoStaticTy, hnin =>
    castStateRelGenCall
      (by rw [← taintGStateAbsIds_eraseIdent,
              taintGStateAbsIds_pushAbs ids true _
                (A := { absId := aid, regions := regs, isImplicit := true,
                        projs := regs.map (fun r => .projBorrows σ τ [r]) }) (fun _ => hnin rfl)])
      (.toAbsSymB (absId := aid) (regions := regs) (by simpa using hlook)
        (by simpa using hfr) hrg hfl hfg hregs hnoStaticReg hnoStaticTy)
  | Ω_l, _, .substSymBAt h σ_new σ_old τ hlook hna hfr hunq hpty hnr, _ =>
    castStateRelGenCall (taintGStateAbsIds_substSymB ids true Ω_l σ_new σ_old).symm
      (.substSymBAt h σ_new σ_old τ (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hna (by simpa using hfr)
        (by simp only [taintGStateAbsIds_updateHole?]; cases hupd : Ω_l.updateHole? h (.bot τ) with
          | none => simp [hupd] at hunq | some Ωb => simp [hupd] at hunq ⊢; simpa using hunq)
        (fun B hB p hp hs => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa using hpty B₀ hB₀ p (by simpa using hp) hs) hnr)
  | Ω_l, _, .substLoan ℓ_new ℓ_old hfr hval, _ =>
    castStateRelGenCall (taintGStateAbsIds_substLoan ids true Ω_l ℓ_new ℓ_old).symm
      (.substLoan ℓ_new ℓ_old (by simpa using hfr) (by simpa using hval))
  | _, _, .reborrowMutBorrow (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (τ := τ) (u := u) (Ω₁ := Ω₁) hlook hfrl hupd hfra hsz hty hunq hns hna, _ =>
    castStateRelGenCall (taintGStateAbsIds_setIdent ids true Ω₁ (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).symm
      (.reborrowMutBorrow (Ω₁ := taintGStateAbsIds ids true Ω₁)
        (by simpa [taintGStateAbsIds_lookupHole?] using hlook) (by simpa using hfrl) (by simp [taintGStateAbsIds_updateHole?, hupd])
        (by simpa using hfra) hsz hty (by simpa [taintGStateAbsIds_uniqueAbsIn] using hunq) hns hna)
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') hA hpm hnd hunq, _ =>
    castStateRelGenCall (by simp [taintGStateAbsIds_updateAbsProjs, taintGRegionAbsOf_absId])
      (.absPermProjs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l) (A := taintGRegionAbsOf ids true A) (projs' := projs')
        (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by simpa using hpm) (by simpa using hnd) (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | Ω_l, _, .absPerm (A := A) (vals' := vals') hA hpm hunq, _ =>
    castStateRelGenCall (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.absPerm (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l) (A := taintGRegionAbsOf ids true A) (vals' := vals')
        (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by simpa using hpm) (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | Ω_l, _, .absClearValue (A := A) (pre := pre) (suf := suf) hA hcl hvs hunq, _ =>
    castStateRelGenCall (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.absClearValue (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l) (A := taintGRegionAbsOf ids true A)
        (pre := pre) (suf := suf) (by simp [taintGStateAbsIds_lookupAbs?, hA]) hcl (by simpa using hvs) (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | Ω_l, _, .absTaintNoPureShr (A := A) hA hfalse hnpw hunq hnotStatic, _ =>
    if hid : A.absId ∈ ids then
      castStateRelGenCall
        (taintGRegionAbsOf_updateAbsNoPureShr_mem_call ids Ω_l A.absId hA hunq hnotStatic hid).symm (.refl _)
    else
      castStateRelGenCall (by simp [taintGStateAbsIds_updateAbsNoPureShr_not_mem_call _ _ _ hid, taintGRegionAbsOf_absId])
        (.absTaintNoPureShr (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l) (A := taintGRegionAbsOf ids true A)
          (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by dsimp only [taintGRegionAbsOf]; simp [hid, hfalse])
          (fun C hC hw => by
            simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
            have hc := hnpw C₀ hC₀ (by simpa using hw); dsimp only [taintGRegionAbsOf]
            by_cases hc_mem : C₀.absId ∈ ids <;>
              cases C₀.regions.contains LLBCSharp.staticRegion <;> simp [hc_mem, hc])
          (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq)
          (by simpa using hnotStatic))
  | _, _, .dropStaticMut (A := A) hlook hnb hna hpl hA hnotImp hregs hnoImpSt hloan hnoBor hnr hupd, _ =>
    .dropStaticMut (A := A) (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hnb hna hpl
      (List.mem_map.mpr ⟨A, hA, taintGRegionAbsOf_of_containsStatic ids true
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)⟩)
      hnotImp hregs hnoImpSt hloan hnoBor hnr
      (by simp [taintGStateAbsIds_updateHole?, hupd])
  | Ω_l, _, .dropStaticLoanMut (A := A) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpSt hvals hnoBor hfreshLoan huniq, _ =>
    castStateRelGenCall (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.dropStaticLoanMut (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) (by simpa using hprojs) hnoImpSt
        (by simpa using hvals) (by simpa using hnoBor)
        (by simpa [taintGStateAbsIds_updateAbsVals] using hfreshLoan)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq))
  | _, _, .dropStaticShr (A := A) hlook hnb hna hA hnotImp hregs hnoImpSt hloan hupd, _ =>
    .dropStaticShr (A := A) (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hnb hna
      (List.mem_map.mpr ⟨A, hA, taintGRegionAbsOf_of_containsStatic ids true
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)⟩)
      hnotImp hregs hnoImpSt hloan
      (by simp [taintGStateAbsIds_updateHole?, hupd])
  | Ω_l, _, .dropStaticLoanShr (A := A) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpSt hvals hnoBor hdrop hfreshLoan huniq hborHasLoan, _ =>
    castStateRelGenCall (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.dropStaticLoanShr (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) (by simpa using hprojs) hnoImpSt
        (by simpa using hvals) (by simpa using hnoBor) hdrop
        (by simpa [taintGStateAbsIds_updateAbsVals] using hfreshLoan)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq)
        (fun ℓ' hℓ' => by simpa [taintGStateAbsIds_hasLiveLoanShr] using hborHasLoan ℓ' hℓ'))
  | Ω_l, _, .clearStaticAbs (A := A)
      hA hnotImp hregs hnoImpSt hempty hwaits hnoWaiter hnoEdgeOut huniq, _ =>
    castStateRelGenCall (by simp [← taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId])
      (.clearStaticAbs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) hnoImpSt
        ⟨by simpa using hempty.1, by simpa using hempty.2⟩
        (by simpa using hwaits)
        (fun C hC => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoWaiter C₀ hC₀)
        (fun C hC hne => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoEdgeOut C₀ hC₀ (by simpa using hne))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq))
  | Ω_l, _, .introEmptyAbs (absId := aid) (regions := regs) hfr hnoDang hstReg, hnin =>
    castStateRelGenCall
      (by
        rw [taintGStateAbsIds_pushAbs_taint_call]
        congr 1; symm
        by_cases hst : regs.contains LLBCSharp.staticRegion = true
        · exact taintGRegionAbsOf_of_containsStatic ids true hst
        · have hsf : regs.contains LLBCSharp.staticRegion = false := Bool.eq_false_iff.mpr hst
          have hna : aid ∉ ids := hnin rfl hsf
          dsimp only [taintGRegionAbsOf]; simp [hna])
      (.introEmptyAbs (absId := aid) (regions := regs)
        (by simpa using hfr)
        (fun C hC => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC
          rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hnoDang C₀ hC₀)
        hstReg)
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A)
      hA₀ hA₁ hne hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hw₀ hw₁ hnw hncb hncl hnp₀ hnp₁ hc₀ hc₁ hnoImpSt, hids =>
    have heq_st :
        ((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
            (taintGRegionAbsOf ids true A₁).absId).pushAbs (taintGRegionAbsOf ids true A)) =
          taintGStateAbsIds ids true (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
      simp only [taintGStateAbsIds_pushAbs_taint_call, taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId]
    castStateRelGenCall heq_st
      (StateRelGen.mergeAbs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (taintMergeAbsGen ids hm (hids rfl))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc) (by simpa using hw₀) (by simpa using hw₁)
        (fun C hC h0 h1 => by rcases (by simpa [taintGStateAbsIds_abs] using hC : ∃ C₀ ∈ Ω_l.abs, taintGRegionAbsOf ids true C₀ = C) with ⟨C₀, hC₀, rfl⟩; simpa using hnw C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (fun ℓ τ R ⟨C, hC, hp⟩ hb => by rcases (by simpa [taintGStateAbsIds_abs] using hC : ∃ C₀ ∈ Ω_l.abs, taintGRegionAbsOf ids true C₀ = C) with ⟨C₀, hC₀, rfl⟩; simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R ⟨C, hC, hp⟩ hl => by rcases (by simpa [taintGStateAbsIds_abs] using hC : ∃ C₀ ∈ Ω_l.abs, taintGRegionAbsOf ids true C₀ = C) with ⟨C₀, hC₀, rfl⟩; simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        (by simpa using hnp₀) (by simpa using hnp₁) (by simpa using hc₀) (by simpa using hc₁) hnoImpSt)
  | Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A)
      hA₀ hA₁ hne hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hnb hdw hdpl hdpb hnr hncb hncl hnoImpSt, hids =>
    have heq_st :
        ((((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
              (taintGRegionAbsOf ids true A₁).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A).absId (taintGRegionAbsOf ids true A₀).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A).absId (taintGRegionAbsOf ids true A₁).absId).pushAbs
              (taintGRegionAbsOf ids true A)) =
          taintGStateAbsIds ids true (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
            A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A) := by
      simp only [taintGStateAbsIds_pushAbs_taint_call, taintGStateAbsIds_rewriteWaitsOnAll,
        taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId]
    castStateRelGenCall heq_st
      (StateRelGen.mergeAbsWaits (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (taintMergeAbsGen ids hm (hids rfl))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc)
        (fun C hC h0 h1 => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hnb C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (by simpa using hdw) (by simpa using hdpl) (by simpa using hdpb) (by simpa [taintGStateAbsIds_waitsReachable_call] using hnr)
        (fun ℓ τ R ⟨C, hC, hp⟩ hb => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R ⟨C, hC, hp⟩ hl => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        hnoImpSt)
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A')
      hA₀ hA₁ hne hch huw hnp₀ hnp₁ hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hnow hdw hnr hncb hncl hnoImpSt, hids =>
    have heq_st :
        ((((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
              (taintGRegionAbsOf ids true A₁).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A').absId (taintGRegionAbsOf ids true A₀).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A').absId (taintGRegionAbsOf ids true A₁).absId).pushAbs
              { taintGRegionAbsOf ids true A' with edgeOutIds := (taintGRegionAbsOf ids true A₀).edgeOutIds }) =
          taintGStateAbsIds ids true (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
            A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds }) := by
      simp only [taintGStateAbsIds_pushAbs_taint_call, taintGRegionAbsOf_with_edgeOutIds_call,
        taintGStateAbsIds_rewriteWaitsOnAll, taintGStateAbsIds_removeAbs,
        taintGRegionAbsOf_absId, taintGRegionAbsOf_edgeOutIds]
    have hmerge' : MergeAbsGen
        { taintGRegionAbsOf ids true A₀ with waitsOn := (taintGRegionAbsOf ids true A₀).waitsOn.erase (taintGRegionAbsOf ids true A₁).absId }
        (taintGRegionAbsOf ids true A₁) (taintGRegionAbsOf ids true A') := by
      have hm' := taintMergeAbsGen ids hm (by simpa using hids rfl)
      rw [taintGRegionAbsOf_with_waitsOn_call] at hm'
      simpa only [taintGRegionAbsOf_absId, taintGRegionAbsOf_waitsOn] using hm'
    castStateRelGenCall heq_st
      (StateRelGen.mergeParentChildWaits (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A' := taintGRegionAbsOf ids true A')
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (by simpa using hch) (by simpa using huw)
        (by simpa using hnp₀) (by simpa using hnp₁)
        hmerge'
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc)
        (fun C hC h0 h1 => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hnow C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (by simpa using hdw) (by simpa [taintGStateAbsIds_waitsReachable_call] using hnr)
        (fun ℓ τ R ⟨C, hC, hp⟩ hb => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R ⟨C, hC, hp⟩ hl => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        hnoImpSt)

private theorem holeOrFallbackReaderITreeFan_taintAbsIds_call {E : Effect}
    (ids : List LLBCSharp.AbsId) (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (v : LLBCSharp.Val) :
    holeOrFallbackReaderITreeFan (E := E) (taintAbsIds ids true Ω) h v =
      holeOrFallbackReaderITreeFan (E := E) Ω h v := by
  simp only [holeOrFallbackReaderITreeFan, LLBCSharp.holeToITreeState, taintAbsIds_lookup]

private theorem holeOrFallbackReaderITreeFan_subst_taint_call {E : Effect}
    (g_ids : List LLBCSharp.AbsId) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) (h : LLBCSharp.Hole) (v : LLBCSharp.Val) :
    holeOrFallbackReaderITreeFan (E := E) (substGStateFanout tps θ (taintGStateAbsIds g_ids true Ω)) h v =
      holeOrFallbackReaderITreeFan (E := E) (substGStateFanout tps θ Ω) h v := by
  rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
    holeOrFallbackReaderITreeFan_taintAbsIds_call]

private theorem synthStateRelGenITreeFanout_cast_call {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₁' : GState}
    (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') (k_r : LLBCSharp.ContITree E R) :
    synthStateRelGenITreeFanout tps θ (castStateRelGenCall h d) k_r =
      synthStateRelGenITreeFanout tps θ d k_r := by
  dsimp only [castStateRelGenCall]; subst h; rfl

private theorem applyMergeStepFan_taint_call (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) (S : LLBCSharp.State) (B₀ B₁ B : LLBCSharp.RegionAbs) :
    applyMergeStepFan isWaits isParentChild (taintAbsIds c_ids true S)
        (taintAbsOf c_ids true B₀) (taintAbsOf c_ids true B₁) (taintAbsOf c_ids true B) =
      taintAbsIds c_ids true (applyMergeStepFan isWaits isParentChild S B₀ B₁ B) := by
  dsimp only [applyMergeStepFan]
  split
  · simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs, ← taintAbsIds_rewriteWaitsOnAll,
      taintAbsIds_pushAbs_taintAbsOf]
  · split
    · rw [taintAbsOf_with_edgeOutTys_call]
      simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs, ← taintAbsIds_rewriteWaitsOnAll,
        taintAbsIds_pushAbs_taintAbsOf]
    · simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs, taintAbsIds_pushAbs_taintAbsOf]

private theorem foldl_applyMergeStepFan_taint_call (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State),
      (triples.map fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2)).foldl
        (fun S' p => applyMergeStepFan isWaits isParentChild S' p.1 p.2.1 p.2.2) (taintAbsIds c_ids true S) =
        taintAbsIds c_ids true
          (triples.foldl (fun S' p => applyMergeStepFan isWaits isParentChild S' p.1 p.2.1 p.2.2) S)
  | [], _ => rfl
  | p :: rest, S => by
    simp only [List.map_cons, List.foldl_cons, applyMergeStepFan_taint_call]
    exact foldl_applyMergeStepFan_taint_call c_ids isWaits isParentChild rest _

private theorem synthMergeFoldFan_taint_call {E : Effect} {R : Type} (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State) (k_r : LLBCSharp.ContITree E R),
      synthMergeFoldFan isWaits isParentChild (taintAbsIds c_ids true S)
        (triples.map fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2)) k_r =
        synthMergeFoldFan isWaits isParentChild S triples k_r
  | [], _, _ => rfl
  | (B₀, B₁, B) :: rest, S, k_r => by
    simp only [List.map_cons, synthMergeFoldFan]
    rw [applyMergeStepFan_taint_call, synthMergeFoldFan_taint_call c_ids isWaits isParentChild rest]
    split
    · exact taintAbsIds_synthesizeMergeAbsWaitsITree c_ids true S B₀ B₁ B _
    · split
      · rw [taintAbsOf_with_edgeOutTys_call]
        exact taintAbsIds_synthesizeMergeParentChildITree c_ids true S B₀ B₁ { B with edgeOutTys := B₀.edgeOutTys } _
      · funext ρ
        simp only [LLBCSharp.synthesizeMergeAbsITree, taintAbsOf_absId, taintAbsOf_inSlotData,
          taintAbsOf_outSlotData, cancelProjOutTable_taintAbsOf]

private theorem mkFanoutMeta_merge_taint_call (g_ids : List LLBCSharp.AbsId) (tps : List TyParamDecl)
    (θ : TySubst) (Ω_l : GState) (A₀ A₁ A : GRegionAbs) :
    mkFanoutMeta tps θ
        ((((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
          (taintGRegionAbsOf g_ids true A₁).absId).abs ++ [taintGRegionAbsOf g_ids true A]) =
      mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A]) := by
  have hmeta : ∀ B : GRegionAbs,
      (taintGRegionAbsOf g_ids true B).absId = B.absId ∧
      (taintGRegionAbsOf g_ids true B).isFannedOut = B.isFannedOut ∧
      (taintGRegionAbsOf g_ids true B).regions = B.regions ∧
      (taintGRegionAbsOf g_ids true B).isErased tps θ = B.isErased tps θ ∧
      (taintGRegionAbsOf g_ids true B).fanoutCount tps θ = B.fanoutCount tps θ :=
    fun B => ⟨by simp, by simp, by simp, by simp, by simp⟩
  simp only [taintGRegionAbsOf_absId, ← taintGStateAbsIds_removeAbs, taintGStateAbsIds_abs,
    ← List.map_singleton, ← List.map_append]
  exact mkFanoutMeta_map_eq_self_rel tps θ (taintGRegionAbsOf g_ids true) hmeta _

private theorem buildMergeTriplesFanout_taint_call (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω_l : GState) (A₀ A₁ A : GRegionAbs) :
    let c_ids := expandFanoutAbsIds tps θ g_ids
    let m_t := mkFanoutMeta tps θ
      ((((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
        (taintGRegionAbsOf g_ids true A₁).absId).abs ++ [taintGRegionAbsOf g_ids true A])
    let m := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A])
    buildMergeTriplesFanout tps θ m_t (substGStateFanout tps θ (taintGStateAbsIds g_ids true Ω_l))
        (taintGRegionAbsOf g_ids true A₀) (taintGRegionAbsOf g_ids true A₁) (taintGRegionAbsOf g_ids true A) =
      (buildMergeTriplesFanout tps θ m (substGStateFanout tps θ Ω_l) A₀ A₁ A).map
        (fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2)) := by
  intro c_ids m_t m
  have hm_eq : m_t = m := mkFanoutMeta_merge_taint_call g_ids tps θ Ω_l A₀ A₁ A
  have hsubA : substGRegionAbsFanout? false (fun _ => 0) tps θ m (taintGRegionAbsOf g_ids true A) =
      (substGRegionAbsFanout? false (fun _ => 0) tps θ m A).map (taintAbsOf c_ids true) :=
    substGRegionAbsFanout?_taint g_ids c_ids tps θ hnc hnoImpStatic m A fun _ idx hidx =>
      fanoutAbsId_mem_expand_iff tps θ g_ids A.absId (idx := idx)
        (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A))
  rw [hm_eq, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
  dsimp only [buildMergeTriplesFanout]
  simp only [taintGRegionAbsOf_isErased, taintGRegionAbsOf_fanoutCount, taintGRegionAbsOf_absId,
    taintAbsIds_findAbs?, hsubA]
  cases A₀.isErased tps θ && A₁.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_filterMap]
    refine congrArg (fun f => List.filterMap f (List.range (A₀.fanoutCount tps θ))) (funext fun idx => ?_)
    dsimp only [c_ids]
    rw [List.getElem?_map]
    cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A₀.absId idx) <;>
      cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A₁.absId idx) <;>
      cases (substGRegionAbsFanout? false (fun _ => 0) tps θ m A)[idx]? <;> rfl
  · rfl

private theorem synthStateRelGenITreeFanout_taintCall {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} (g_ids : List LLBCSharp.AbsId)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) →
      (hok : StateRelGenTaintOk_fan g_ids true d) → (k_r : LLBCSharp.ContITree E R) →
      synthStateRelGenITreeFanout tps θ (taintStateRelGenCall g_ids d hok) k_r =
        synthStateRelGenITreeFanout tps θ d k_r
  | _, _, .refl _, _, _ => rfl
  | _, _, .trans h₀₁ h₁₂, h, k_r => by
    dsimp only [taintStateRelGenCall, synthStateRelGenITreeFanout]
    rw [synthStateRelGenITreeFanout_taintCall g_ids hnc hnoImpStatic h₁₂ h.2,
      synthStateRelGenITreeFanout_taintCall g_ids hnc hnoImpStatic h₀₁ h.1]
  | _, _, .toSymbolic .., _, _ => by
    simp only [taintStateRelGenCall, synthStateRelGenITreeFanout,
      holeOrFallbackReaderITreeFan_subst_taint_call g_ids tps θ hnc hnoImpStatic]
  | _, _, .moveValue .., _, _ => by
    dsimp only [taintStateRelGenCall]
    rw [synthStateRelGenITreeFanout_cast_call]
    simp only [synthStateRelGenITreeFanout,
      holeOrFallbackReaderITreeFan_subst_taint_call g_ids tps θ hnc hnoImpStatic]
  | _, _, .toAbs .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .toAbsSymB .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .substSymBAt .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    dsimp only [synthStateRelGenITreeFanout]
    simp only [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      holeOrFallbackReaderITreeFan_taintAbsIds_call]
  | _, _, .substLoan .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .reborrowMutBorrow .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    simp only [synthStateRelGenITreeFanout,
      holeOrFallbackReaderITreeFan_subst_taint_call g_ids tps θ hnc hnoImpStatic]
  | Ω_l, _, .absPerm (A := A) .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    dsimp only [synthStateRelGenITreeFanout]
    rw [taintGRegionAbsOf_absId,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic, taintAbsIds_findAbs?]
    cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId 0) with
    | none => rfl
    | some _ => simp
  | Ω_l, _, .absPermProjs (A := A) .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    dsimp only [synthStateRelGenITreeFanout]
    rw [taintGRegionAbsOf_isErased, taintGRegionAbsOf_isFannedOut, taintGRegionAbsOf_fanoutRegions,
      taintGRegionAbsOf_absId, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    split
    · rfl
    · split
      · induction (A.fanoutRegions tps θ).zipIdx with
        | nil => rfl
        | cons p ps ih =>
          dsimp only [List.foldr_cons]
          rw [ih, taintAbsIds_findAbs?]
          cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId p.2) with
          | none => rfl
          | some _ => simp
      · rw [taintAbsIds_findAbs?]
        cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId 0) with
        | none => rfl
        | some _ => simp
  | _, _, .absClearValue .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .absTaintNoPureShr (A := A) .., _, _ => by
    dsimp only [taintStateRelGenCall]
    by_cases hid : A.absId ∈ g_ids <;>
      simp only [hid, ↓reduceDIte] <;> rw [synthStateRelGenITreeFanout_cast_call] <;> rfl
  | _, _, .dropStaticMut .., _, _ => rfl
  | _, _, .dropStaticLoanMut .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .dropStaticShr .., _, _ => rfl
  | _, _, .dropStaticLoanShr .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .clearStaticAbs .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .introEmptyAbs .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]; rfl
  | _, _, .mergeAbs .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    dsimp only [synthStateRelGenITreeFanout]
    rw [buildMergeTriplesFanout_taint_call g_ids tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact synthMergeFoldFan_taint_call (expandFanoutAbsIds tps θ g_ids) false false _ _ _
  | _, _, .mergeAbsWaits .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    dsimp only [synthStateRelGenITreeFanout]
    rw [buildMergeTriplesFanout_taint_call g_ids tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact synthMergeFoldFan_taint_call (expandFanoutAbsIds tps θ g_ids) true false _ _ _
  | _, _, .mergeParentChildWaits .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [synthStateRelGenITreeFanout_cast_call]
    dsimp only [synthStateRelGenITreeFanout]
    rw [buildMergeTriplesFanout_taint_call g_ids tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact synthMergeFoldFan_taint_call (expandFanoutAbsIds tps θ g_ids) false true _ _ _

private theorem singleMergeStepValidFan_taint_call (c_ids : List LLBCSharp.AbsId)
    {isWaits isParentChild : Bool} {S : LLBCSharp.State} {B₀ B₁ B : LLBCSharp.RegionAbs}
    (hstep : SingleMergeStepValidFan isWaits isParentChild S B₀ B₁ B)
    (hids : B.absId ∈ c_ids ↔ B₀.absId ∈ c_ids ∨ B₁.absId ∈ c_ids) :
    SingleMergeStepValidFan isWaits isParentChild (taintAbsIds c_ids true S)
      (taintAbsOf c_ids true B₀) (taintAbsOf c_ids true B₁) (taintAbsOf c_ids true B) := by
  rcases hstep with ⟨hA₀, hA₁, hne, hmerge, huniq₀, huniq₁, hfresh,
    hs, hm, hu, hp, hd, huc, hcb, hcl, hno, hw, hpc⟩
  have hfin : (if isParentChild = true then
      { taintAbsOf c_ids true B with edgeOutTys := (taintAbsOf c_ids true B₀).edgeOutTys }
      else taintAbsOf c_ids true B) =
      taintAbsOf c_ids true (if isParentChild = true then { B with edgeOutTys := B₀.edgeOutTys } else B) := by
    cases isParentChild
    · rfl
    · exact taintAbsOf_with_edgeOutTys_call c_ids true B B₀
  have hrem_eq : ((taintAbsIds c_ids true S).removeAbs (taintAbsOf c_ids true B₀).absId).removeAbs
      (taintAbsOf c_ids true B₁).absId =
      taintAbsIds c_ids true ((S.removeAbs B₀.absId).removeAbs B₁.absId) := by
    simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs]
  refine ⟨by simp [taintAbsIds_findAbs?, hA₀], by simp [taintAbsIds_findAbs?, hA₁],
    by simpa using hne, taintAbsOf_mergeAbs c_ids true hmerge (fun _ => hids),
    by simpa [taintAbsIds_uniqueAbsAt] using huniq₀, by simpa [taintAbsIds_uniqueAbsAt] using huniq₁,
    by rw [hrem_eq]; simpa [taintAbsOf_absId, taintAbsIds_freshAbsId] using hfresh,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hb hnb; rw [taintAbsOf_containsBorrowShrRes] at hb; rw [hfin, taintAbsOf_containsBorrowShrRes] at hnb
    rw [hrem_eq, taintAbsIds_containsLoanShr]; exact hs ℓ hb hnb
  · intro ℓ hl hnl; rw [taintAbsOf_containsLoanMut] at hl; rw [hfin, taintAbsOf_containsLoanMut] at hnl
    rw [hrem_eq, hfin, taintAbsOf_containsLoan, taintAbsIds_freshLoan]; exact hm ℓ hl hnl
  · intro ℓ hl hb; rw [taintAbsOf_containsLoanMut] at hl; rw [taintAbsOf_containsBorrowMut] at hb
    rw [hfin, taintAbsOf_containsLoanMut]; exact hu ℓ hl hb
  · intro σ τ₀ τ₁ R₀ R₁ h0 h1; rw [hfin]; simpa using hp σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1)
  · intro p hp' q hq'; simpa using hd p (by simpa using hp') q (by simpa using hq')
  · simpa using huc
  · intro ℓ τ R ⟨C, hC, hpl⟩ hbm
    simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    rw [hfin]; simpa using hcb ℓ τ R ⟨C₀, hC₀, by simpa using hpl⟩ (by simpa using hbm)
  · intro ℓ τ R ⟨C, hC, hpb⟩ hlm
    simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    rw [hfin, taintAbsOf_containsLoanMut]; exact hcl ℓ τ R ⟨C₀, hC₀, by simpa using hpb⟩ (by simpa using hlm)
  · intro hiw hipc
    rcases hno hiw hipc with ⟨hw0, hw1, hc0, hc1, hp0, hp1, hc_w⟩
    refine ⟨by simpa using hw0, by simpa using hw1, by simpa using hc0, by simpa using hc1,
      fun p hp' => hp0 p (by simpa using hp'), fun p hp' => hp1 p (by simpa using hp'),
      fun C hC hne0 hne1 => by simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hc_w C₀ hC₀ (by simpa using hne0) (by simpa using hne1)⟩
  · intro hiw
    rcases hw hiw with ⟨hc_w, hdisj_w, hpl, hpb, hr01, hr10⟩
    exact ⟨fun C hC hne0 hne1 => by simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hc_w C₀ hC₀ (by simpa using hne0) (by simpa using hne1),
      by simpa using hdisj_w, fun p hp' q hq' => hpl p (by simpa using hp') q (by simpa using hq'),
      fun p hp' q hq' => hpb p (by simpa using hp') q (by simpa using hq'),
      by simpa [taintAbsIds_waitsReachable] using hr01, by simpa [taintAbsIds_waitsReachable] using hr10⟩
  · intro hipc
    rcases hpc hipc with ⟨hmem, hnd, hp0, hp1, hm_er, hc_w, hdisj_w, hr10⟩
    have hwith : { taintAbsOf c_ids true B₀ with waitsOn := (taintAbsOf c_ids true B₀).waitsOn.erase (taintAbsOf c_ids true B₁).absId } =
        taintAbsOf c_ids true { B₀ with waitsOn := B₀.waitsOn.erase B₁.absId } := by
      rw [taintAbsOf_absId]; by_cases h0 : B₀.absId ∈ c_ids <;> simp [taintAbsOf, taintAbsNoPureShr, h0]
    exact ⟨by simpa using hmem, by simpa using hnd, fun p hp' => hp0 p (by simpa using hp'),
      fun p hp' => hp1 p (by simpa using hp'), by rw [hwith]; exact taintAbsOf_mergeAbs c_ids true hm_er (fun _ => hids),
      fun C hC hne0 hne1 => by simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hc_w C₀ hC₀ (by simpa using hne0) (by simpa using hne1),
      by simpa using hdisj_w, by simpa [taintAbsIds_waitsReachable] using hr10⟩

private theorem allMergeStepsValidFan_taint_call (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State),
      AllMergeStepsValidFan isWaits isParentChild S triples →
      (∀ p ∈ triples, p.2.2.absId ∈ c_ids ↔ p.1.absId ∈ c_ids ∨ p.2.1.absId ∈ c_ids) →
      AllMergeStepsValidFan isWaits isParentChild (taintAbsIds c_ids true S)
        (triples.map fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2))
  | [], _, _, _ => trivial
  | (B₀, B₁, B) :: rest, S, ⟨hstep, hrest⟩, hids => by
    refine ⟨singleMergeStepValidFan_taint_call c_ids hstep (hids (B₀, B₁, B) List.mem_cons_self), ?_⟩
    rw [applyMergeStepFan_taint_call]
    exact allMergeStepsValidFan_taint_call c_ids isWaits isParentChild rest _ hrest
      (fun p hp => hids p (List.mem_cons_of_mem _ hp))

private theorem buildMergeTriplesFanout_mem_ids_call (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst) (m : List FanoutMeta) (Ω_c : LLBCSharp.State)
    (A₀ A₁ A_out : GRegionAbs)
    (hcnt : A_out.fanoutCount tps θ = A₀.fanoutCount tps θ)
    (hids : A_out.absId ∈ g_ids ↔ A₀.absId ∈ g_ids ∨ A₁.absId ∈ g_ids)
    (_hA₁_cnt : A₁.fanoutCount tps θ = A₀.fanoutCount tps θ ∨ A₁.absId = A₁.absId) :
    ∀ p ∈ buildMergeTriplesFanout tps θ m Ω_c A₀ A₁ A_out,
      p.2.2.absId ∈ expandFanoutAbsIds tps θ g_ids ↔
        p.1.absId ∈ expandFanoutAbsIds tps θ g_ids ∨ p.2.1.absId ∈ expandFanoutAbsIds tps θ g_ids := by
  dsimp only [buildMergeTriplesFanout]
  split
  · intro _ h; cases h
  · intro p hp
    rw [List.mem_filterMap] at hp
    obtain ⟨idx, hidx_rng, hp_eq⟩ := hp
    have hidx : idx < A₀.fanoutCount tps θ := List.mem_range.mp hidx_rng
    have hlt : idx < maxFanoutCount tps θ := Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A₀)
    cases h0 : Ω_c.findAbs? (fanoutAbsId A₀.absId idx) with
    | none => simp [h0] at hp_eq
    | some B₀ =>
      cases h1 : Ω_c.findAbs? (fanoutAbsId A₁.absId idx) with
      | none => simp [h0, h1] at hp_eq
      | some B₁ =>
        cases h2 : (substGRegionAbsFanout? false (fun _ => 0) tps θ m A_out)[idx]? with
        | none => simp [h0, h1, h2] at hp_eq
        | some B =>
          simp [h0, h1, h2] at hp_eq
          subst hp_eq
          have h0id : B₀.absId = fanoutAbsId A₀.absId idx := state_findAbs?_absId_fan h0
          have h1id : B₁.absId = fanoutAbsId A₁.absId idx := state_findAbs?_absId_fan h1
          have h2id : B.absId = fanoutAbsId A_out.absId idx := by
            clear h0 h1 h0id h1id
            dsimp only [substGRegionAbsFanout?] at h2
            split at h2
            · cases h2
            · split at h2
              · rw [List.getElem?_map] at h2
                cases hg : (A_out.fanoutRegions tps θ).zipIdx[idx]? with
                | none => simp [hg] at h2
                | some q =>
                  simp [hg] at h2; subst h2
                  have ⟨_, hq⟩ := List.getElem?_eq_some_iff.mp hg
                  rw [List.getElem_zipIdx] at hq
                  cases hq; dsimp only [substGRegionAbsOne]; simp
              · have h0lt : idx = 0 := by
                  have hcnt1 : A₀.fanoutCount tps θ = 1 := by
                    rw [← hcnt]; simp [GRegionAbs.fanoutCount, *]
                  omega
                subst h0lt; cases h2; rfl
          rw [h0id, h1id, h2id,
            fanoutAbsId_mem_expand_iff tps θ g_ids A_out.absId hlt,
            fanoutAbsId_mem_expand_iff tps θ g_ids A₀.absId hlt,
            fanoutAbsId_mem_expand_iff tps θ g_ids A₁.absId hlt]
          exact hids

private theorem mergeConcreteValidFanout_taint_call (g_ids : List LLBCSharp.AbsId)
    {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω_l : GState} {A₀ A₁ A_out : GRegionAbs}
    {isWaits isParentChild : Bool}
    (h : MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A_out isWaits isParentChild)
    (hids : A_out.absId ∈ g_ids ↔ A₀.absId ∈ g_ids ∨ A₁.absId ∈ g_ids) :
    MergeConcreteValidFanout tps θ (taintGStateAbsIds g_ids true Ω_l)
      (taintGRegionAbsOf g_ids true A₀) (taintGRegionAbsOf g_ids true A₁)
      (taintGRegionAbsOf g_ids true A_out) isWaits isParentChild := by
  let c_ids := expandFanoutAbsIds tps θ g_ids
  rcases h with ⟨hnodup, hdisj⟩
  refine ⟨fun hwp B hB => ?_, ?_⟩
  · simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
    simpa [taintGRegionAbsOf_waitsOn] using hnodup hwp B₀ hB₀
  · rcases hdisj with ⟨h0, h1, hw, hpc, hfresh_out⟩ | ⟨h0, h1, hno01, hpair, hfresh_out, hpc_edge, hcnt, hbody⟩
    · refine Or.inl ⟨by simpa using h0, by simpa using h1,
        fun hiw C hC hne0 hne1 => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hw hiw C₀ hC₀ (by simpa using hne0) (by simpa using hne1),
        fun hipc C hC hne0 hne1 => by simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩; simpa using hpc hipc C₀ hC₀ (by simpa using hne0) (by simpa using hne1),
        fun B hB => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa using hfresh_out B₀ hB₀⟩
    · refine Or.inr ⟨by simpa using h0, by simpa using h1,
        fun B hB hb0 hb1 => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa using hno01 B₀ hB₀ (by simpa using hb0) (by simpa using hb1),
        fun B hB hb0 hb1 => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa [isFanoutPipeMainPair] using hpair B₀ hB₀ (by simpa using hb0) (by simpa using hb1),
        fun B hB => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa using hfresh_out B₀ hB₀,
        fun hipc => by simpa using hpc_edge hipc, ?_, ?_⟩
      · rcases hcnt with ⟨c0, c1, co⟩ | ⟨f0, f1, r01, co⟩
        · exact Or.inl ⟨by simpa using c0, by simpa using c1, by simpa using co⟩
        · exact Or.inr ⟨by simpa using f0, by simpa using f1, by simpa using r01, by simpa using co⟩
      · have hcnt_eq : A_out.fanoutCount tps θ = A₀.fanoutCount tps θ := by
          rcases hcnt with ⟨c0, _, co⟩ | ⟨_, _, _, co⟩ <;> omega
        dsimp only at hbody ⊢
        rcases hbody with ⟨hlen, hfold, hall⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [buildMergeTriplesFanout_taint_call g_ids tps θ hnc hnoImpStatic,
            List.length_map, taintGRegionAbsOf_fanoutCount]; exact hlen
        · rw [buildMergeTriplesFanout_taint_call g_ids tps θ hnc hnoImpStatic,
            substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
            foldl_applyMergeStepFan_taint_call]
          have hlhs :
              substGStateFanout tps θ (if (isWaits || isParentChild) = true then
                ((((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
                  (taintGRegionAbsOf g_ids true A₁).absId).rewriteWaitsOnAll
                  (taintGRegionAbsOf g_ids true A_out).absId (taintGRegionAbsOf g_ids true A₀).absId).rewriteWaitsOnAll
                  (taintGRegionAbsOf g_ids true A_out).absId (taintGRegionAbsOf g_ids true A₁).absId |>.pushAbs
                  (if isParentChild = true then
                    { taintGRegionAbsOf g_ids true A_out with edgeOutIds := (taintGRegionAbsOf g_ids true A₀).edgeOutIds }
                  else taintGRegionAbsOf g_ids true A_out)
              else (((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
                (taintGRegionAbsOf g_ids true A₁).absId).pushAbs (taintGRegionAbsOf g_ids true A_out)) =
              taintAbsIds c_ids true (substGStateFanout tps θ (if (isWaits || isParentChild) = true then
                ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
                  A_out.absId A₀.absId).rewriteWaitsOnAll A_out.absId A₁.absId).pushAbs
                  (if isParentChild = true then { A_out with edgeOutIds := A₀.edgeOutIds } else A_out)
              else (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_out))) := by
            dsimp only [c_ids]
            cases (isWaits || isParentChild)
            · simp only [Bool.false_eq_true, ↓reduceIte, taintGRegionAbsOf_absId,
                ← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_pushAbs_taint_call,
                substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
            · cases isParentChild
              · simp only [↓reduceIte, Bool.false_eq_true, taintGRegionAbsOf_absId,
                  ← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_rewriteWaitsOnAll,
                  ← taintGStateAbsIds_pushAbs_taint_call,
                  substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
              · simp only [↓reduceIte]
                have hsub_edge :
                    { taintGRegionAbsOf g_ids true A_out with edgeOutIds := (taintGRegionAbsOf g_ids true A₀).edgeOutIds } =
                      taintGRegionAbsOf g_ids true { A_out with edgeOutIds := A₀.edgeOutIds } := by
                  simp only [taintGRegionAbsOf_edgeOutIds, taintGRegionAbsOf_with_edgeOutIds_call]
                rw [hsub_edge]
                simp only [taintGRegionAbsOf_absId]
                rw [← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_removeAbs,
                  ← taintGStateAbsIds_rewriteWaitsOnAll, ← taintGStateAbsIds_rewriteWaitsOnAll,
                  ← taintGStateAbsIds_pushAbs_taint_call,
                  substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
          rw [hlhs, hfold]
        · rw [buildMergeTriplesFanout_taint_call g_ids tps θ hnc hnoImpStatic,
            substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
          exact allMergeStepsValidFan_taint_call c_ids isWaits isParentChild _ _ hall
            (buildMergeTriplesFanout_mem_ids_call g_ids tps θ _ (substGStateFanout tps θ Ω_l) A₀ A₁ A_out hcnt_eq hids (Or.inr rfl))

private theorem stateRelGen_validFanout_cast_call {tps : List TyParamDecl} {θ : TySubst}
    {Ω₀ Ω₁ Ω₁' : GState} (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') :
    (castStateRelGenCall h d).validFanout tps θ = d.validFanout tps θ := by
  dsimp only [castStateRelGenCall]; subst h; rfl

private theorem stateRelGen_validFanout_taintCall {tps : List TyParamDecl} {θ : TySubst}
    (g_ids : List LLBCSharp.AbsId)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) →
      (hok : StateRelGenTaintOk_fan g_ids true d) →
      d.validFanout tps θ → (taintStateRelGenCall g_ids d hok).validFanout tps θ
  | _, _, .refl _, _, _ => trivial
  | _, _, .trans h₀₁ h₁₂, hok, hv =>
    ⟨stateRelGen_validFanout_taintCall g_ids hnc hnoImpStatic h₀₁ hok.1 hv.1,
     stateRelGen_validFanout_taintCall g_ids hnc hnoImpStatic h₁₂ hok.2 hv.2⟩
  | _, _, .toSymbolic .., _, _ => trivial
  | _, _, .moveValue .., _, _ => trivial
  | _, _, .toAbs .., _, hv => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]
    exact ⟨fun A hA B hB => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa using hv.1 A hA B₀ hB₀,
      hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩
  | _, _, .toAbsSymB .., _, hv => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]
    exact ⟨fun B hB => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; simpa using hv.1 B₀ hB₀, hv.2⟩
  | _, _, .substSymBAt .., _, _ | _, _, .reborrowMutBorrow .., _, _
  | _, _, .absPerm .., _, _ | _, _, .absClearValue .., _, _
  | _, _, .dropStaticLoanMut .., _, _ | _, _, .dropStaticLoanShr .., _, _
  | _, _, .clearStaticAbs .., _, _ | _, _, .introEmptyAbs .., _, _ => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]; trivial
  | _, _, .dropStaticMut .., _, _ | _, _, .dropStaticShr .., _, _ => trivial
  | _, _, .substLoan .., _, hv => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]
    dsimp only [StateRelGen.validFanout]
    rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic, taintAbsIds_validSubstLoan]; exact hv
  | _, _, .absPermProjs .., _, hv => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]
    dsimp only [StateRelGen.validFanout]
    rw [taintGRegionAbsOf_absId, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    intro idx A_c hfind; rw [taintAbsIds_findAbs?, Option.map_eq_some_iff] at hfind
    rcases hfind with ⟨A₀, hA₀, rfl⟩; simpa using hv idx A₀ hA₀
  | _, _, .absTaintNoPureShr (A := A) .., _, _ => by
    dsimp only [taintStateRelGenCall]
    by_cases hid : A.absId ∈ g_ids <;> simp only [hid, ↓reduceDIte] <;> rw [stateRelGen_validFanout_cast_call] <;> trivial
  | _, _, .mergeAbs .., hok, hv => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]
    exact mergeConcreteValidFanout_taint_call g_ids hnc hnoImpStatic hv (hok rfl)
  | _, _, .mergeAbsWaits .., hok, hv | _, _, .mergeParentChildWaits .., hok, hv => by
    dsimp only [taintStateRelGenCall]; rw [stateRelGen_validFanout_cast_call]
    exact ⟨mergeConcreteValidFanout_taint_call g_ids hnc hnoImpStatic hv.1 (hok rfl), by simpa using hv.2⟩

private theorem list_eq_singleton_headD_call {α : Type _} :
    ∀ (l : List α) (d : α), l.length = 1 → [l.headD d] = l
  | [_], _, _ => rfl

private theorem map_taint_substGStateFanout_call_eq (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (S : List (LLBCSharp.Outcome × GState)) :
    (S.map fun p => (p.1, substGStateFanout tps θ (taintGStateAbsIds g_ids true p.2))) =
      S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)) := by
  simp only [List.map_inj_left]; intro p _
  simp [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]

mutual
private def taintResolvePlaceGen_call (ids : List LLBCSharp.AbsId) :
    {Ω : GState} → {k : LLBCSharp.Cap} → {p : GPlace} → {h : GHole} →
      ResolvePlaceGen Ω k p h → ResolvePlaceGen (taintGStateAbsIds ids true Ω) k p h
  | _, _, _, _, .base hdom => .base (by simpa [GState.inDom, GState.lookupVar?, taintGStateAbsIds_lookupIdent?] using hdom)
  | _, _, _, _, .projPairFst hp hl =>
    .projPairFst (taintResolvePlaceInGen_call ids hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .projPairSnd hp hl hp0 hnt hfst =>
    .projPairSnd (taintResolvePlaceInGen_call ids hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl) hp0 hnt hfst
  | _, _, _, _, .projSumLeft hp hl =>
    .projSumLeft (taintResolvePlaceInGen_call ids hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .projSumRight hp hl =>
    .projSumRight (taintResolvePlaceInGen_call ids hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .derefMutBorrow hk hp hl =>
    .derefMutBorrow hk (taintResolvePlaceInGen_call ids hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .derefSharedBorrow hp hl hln =>
    .derefSharedBorrow (taintResolvePlaceInGen_call ids hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl)
      (by simpa [taintGStateAbsIds_lookupHole?] using hln)

private def taintResolvePlaceInGen_call (ids : List LLBCSharp.AbsId) :
    {Ω : GState} → {k : LLBCSharp.Cap} → {p : GPlace} → {h : GHole} →
      ResolvePlaceInGen Ω k p h → ResolvePlaceInGen (taintGStateAbsIds ids true Ω) k p h
  | _, _, _, _, .sub hp => .sub (taintResolvePlaceGen_call ids hp)
  | _, _, _, _, .sharedLoan hp hl =>
    .sharedLoan (taintResolvePlaceInGen_call ids hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
end

private def taintReadPlaceGen_call (ids : List LLBCSharp.AbsId)
    {Ω : GState} {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} :
    ReadPlaceGen Ω k p v → ReadPlaceGen (taintGStateAbsIds ids true Ω) k p v
  | .mk hnt hres hl hsz =>
    .mk hnt (taintResolvePlaceGen_call ids hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hsz

private def taintUpdatePlaceGen_call (ids : List LLBCSharp.AbsId)
    {Ω : GState} {p : GPlace} {w v_p : GVal} {Ω' : GState} :
    UpdatePlaceGen Ω p w v_p Ω' → UpdatePlaceGen (taintGStateAbsIds ids true Ω) p w v_p (taintGStateAbsIds ids true Ω')
  | .mk hnt hres hl hov hupd hszp hszw htyp htyw =>
    .mk hnt (taintResolvePlaceGen_call ids hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hov
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hszp hszw htyp htyw

private def taintCopyValGen_call (ids : List LLBCSharp.AbsId) {tps : List TyParamDecl} {Ω : GState} :
    {v v' : GVal} → CopyValGen tps Ω v v' → CopyValGen tps (taintGStateAbsIds ids true Ω) v v'
  | _, _, .scalar l => .scalar l
  | _, _, .unit => .unit
  | _, _, .sharedBorrow ℓ τ => .sharedBorrow ℓ τ
  | _, _, .sharedLoan hc => .sharedLoan (taintCopyValGen_call ids hc)
  | _, _, .sumLeft hc => .sumLeft (taintCopyValGen_call ids hc)
  | _, _, .sumRight hc => .sumRight (taintCopyValGen_call ids hc)
  | _, _, .pair h0 h1 hd => .pair (taintCopyValGen_call ids h0) (taintCopyValGen_call ids h1) hd
  | _, _, .sym hfr hc => .sym (by simpa using hfr) hc

private def taintSharedLoanStepGen_call (ids : List LLBCSharp.AbsId) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan} :
    SharedLoanStepGen Ω v v' ℓ → SharedLoanStepGen (taintGStateAbsIds ids true Ω) v v' ℓ
  | .reuse heq => .reuse heq
  | .fresh hnot hfr => .fresh hnot (by simpa using hfr)

private def taintEvalOpGen_call (ids : List LLBCSharp.AbsId) {tps : List TyParamDecl} :
    {Ω : GState} → {op : GOperand} → {v : GVal} → {Ω' : GState} →
      EvalOpGen tps Ω op v Ω' → EvalOpGen tps (taintGStateAbsIds ids true Ω) op v (taintGStateAbsIds ids true Ω')
  | _, _, _, _, .move hnt hres hl hv hupd hsz =>
    .move hnt (taintResolvePlaceGen_call ids hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz
  | _, _, _, _, .copy hr hc => .copy (taintReadPlaceGen_call ids hr) (taintCopyValGen_call ids hc)
  | _, _, _, _, .const l => .const l
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .sumLeft he => .sumLeft (taintEvalOpGen_call ids he)
  | _, _, _, _, .sumRight he => .sumRight (taintEvalOpGen_call ids he)
  | _, _, _, _, .pair h0 h1 hd =>
    .pair (taintEvalOpGen_call ids h0) (taintEvalOpGen_call ids h1) (fun σ hs hno => by
      apply hd σ hs; intro id w hw; exact hno id w (by simpa using hw))

private def taintEvalRvalGen_call (ids : List LLBCSharp.AbsId) {tps : List TyParamDecl} :
    {Ω : GState} → {rv : GRval} → {v : GVal} → {Ω' : GState} →
      EvalRvalGen tps Ω rv v Ω' → EvalRvalGen tps (taintGStateAbsIds ids true Ω) rv v (taintGStateAbsIds ids true Ω')
  | _, _, _, _, .op he => .op (taintEvalOpGen_call ids he)
  | _, _, _, _, .mutBorrow hnt hres hl hv hfr hupd hsz hty =>
    .mutBorrow hnt (taintResolvePlaceGen_call ids hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (by simpa using hfr) (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz hty
  | _, _, _, _, .sharedBorrow hnt hres hl hv hs hupd hunq =>
    .sharedBorrow hnt (taintResolvePlaceGen_call ids hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (taintSharedLoanStepGen_call ids hs) (by simp [taintGStateAbsIds_updateHole?, hupd])
      (by simpa [taintGStateAbsIds_uniqueAbsIn] using hunq)
  | _, _, _, _, .reservedBorrow hnt hres hl hv hs hupd =>
    .reservedBorrow hnt (taintResolvePlaceGen_call ids hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (taintSharedLoanStepGen_call ids hs) (by simp [taintGStateAbsIds_updateHole?, hupd])
  | _, _, _, _, .unOpNeg he => .unOpNeg (taintEvalOpGen_call ids he)
  | _, _, _, _, .unOpNot he => .unOpNot (taintEvalOpGen_call ids he)
  | _, _, _, _, .binOpAdd h0 h1 => .binOpAdd (taintEvalOpGen_call ids h0) (taintEvalOpGen_call ids h1)
  | _, _, _, _, .binOpSub h0 h1 => .binOpSub (taintEvalOpGen_call ids h0) (taintEvalOpGen_call ids h1)
  | _, _, _, _, .binOpMul h0 h1 => .binOpMul (taintEvalOpGen_call ids h0) (taintEvalOpGen_call ids h1)
  | _, _, _, _, .binOpLe h0 h1 => .binOpLe (taintEvalOpGen_call ids h0) (taintEvalOpGen_call ids h1)
  | _, _, _, _, .binOpEq h0 h1 => .binOpEq (taintEvalOpGen_call ids h0) (taintEvalOpGen_call ids h1)

private theorem taintEvalOpGen_moveTyEq_call (ids : List LLBCSharp.AbsId) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {op : GOperand} → {v : GVal} → (he : EvalOpGen tps Ω op v Ω') →
      he.MoveTyEqFanout → (taintEvalOpGen_call ids he).MoveTyEqFanout
  | _, _, _, _, .move .., h => h
  | _, _, _, _, .copy .., _ | _, _, _, _, .const _, _ | _, _, _, _, .unit, _ => trivial
  | _, _, _, _, .sumLeft he, h | _, _, _, _, .sumRight he, h => taintEvalOpGen_moveTyEq_call ids he h
  | _, _, _, _, .pair h0 h1 _, h => ⟨taintEvalOpGen_moveTyEq_call ids h0 h.1, taintEvalOpGen_moveTyEq_call ids h1 h.2⟩

private theorem taintEvalRvalGen_moveTyEq_call (ids : List LLBCSharp.AbsId) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {rv : GRval} → {v : GVal} → (he : EvalRvalGen tps Ω rv v Ω') →
      he.MoveTyEqFanout → (taintEvalRvalGen_call ids he).MoveTyEqFanout
  | _, _, _, _, .op he, h | _, _, _, _, .unOpNeg he, h | _, _, _, _, .unOpNot he, h => taintEvalOpGen_moveTyEq_call ids he h
  | _, _, _, _, .mutBorrow .., _ | _, _, _, _, .sharedBorrow .., _ | _, _, _, _, .reservedBorrow .., _ => trivial
  | _, _, _, _, .binOpAdd h0 h1, h | _, _, _, _, .binOpSub h0 h1, h | _, _, _, _, .binOpMul h0 h1, h
  | _, _, _, _, .binOpLe h0 h1, h | _, _, _, _, .binOpEq h0 h1, h =>
    ⟨taintEvalOpGen_moveTyEq_call ids h0 h.1, taintEvalOpGen_moveTyEq_call ids h1 h.2⟩

private theorem taintGStateAbsIds_noSymBFanout_call (ids : List LLBCSharp.AbsId) (σ : LLBCSharp.SymId) {Ω : GState} :
    (taintGStateAbsIds ids true Ω).noSymBFanout σ ↔ Ω.noSymBFanout σ := by
  simp [GState.noSymBFanout, taintGStateAbsIds_lookupIdent?, taintGStateAbsIds_abs]

private theorem taintGStateAbsIds_symSizeMatchesAtFanout_call (ids : List LLBCSharp.AbsId) (θ : TySubst)
    (σ : LLBCSharp.SymId) (w : GVal) {Ω : GState} :
    (taintGStateAbsIds ids true Ω).symSizeMatchesAtFanout θ σ w ↔ Ω.symSizeMatchesAtFanout θ σ w := by
  simp [GState.symSizeMatchesAtFanout, taintGStateAbsIds_lookupIdent?, taintGStateAbsIds_abs]

private theorem taintGStateAbsIds_erasedAbsEmptyVals_call (ids : List LLBCSharp.AbsId)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (taintGStateAbsIds ids true Ω) := fun A hA hAer => by
  rcases (by simpa [taintGStateAbsIds_abs] using hA : ∃ A₀ ∈ Ω.abs, taintGRegionAbsOf ids true A₀ = A) with ⟨A₀, hA₀, rfl⟩
  simpa using her A₀ hA₀ (by simpa [taintGRegionAbsOf_isErased] using hAer)

private theorem taintGStateAbsIds_pipePairsAdjacent_call (ids : List LLBCSharp.AbsId)
    {Ω : GState} (hadj : PipePairsAdjacent Ω.abs) :
    PipePairsAdjacent (taintGStateAbsIds ids true Ω).abs := fun i j hij B₁ B₃ h1 h3 => by
  simp only [taintGStateAbsIds_abs, List.getElem?_map, Option.map_eq_some_iff] at h1 h3
  rcases h1 with ⟨A₁, hA₁, rfl⟩; rcases h3 with ⟨A₃, hA₃, rfl⟩
  simpa [isFanoutPipeMainPair] using hadj i j hij A₁ A₃ hA₁ hA₃

private theorem taintGStateAbsIds_fanoutStmtInv_call (ids : List LLBCSharp.AbsId)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (hinv : FanoutStmtInv tps θ Ω) :
    FanoutStmtInv tps θ (taintGStateAbsIds ids true Ω) :=
  ⟨taintGStateAbsIds_erasedAbsEmptyVals_call ids hinv.1,
   taintGStateAbsIds_pipePairsAdjacent_call ids hinv.2.1,
   fun aid => (taintGStateAbsIds_uniqueAbsAt ids true Ω aid).mpr (hinv.2.2 aid)⟩

private theorem taintAbsIds_updateAbsListMultiKeepNoPureShr_call (ids : List LLBCSharp.AbsId)
    (Ω : LLBCSharp.State) (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    taintAbsIds ids true (updateAbsListMultiKeepNoPureShr Ω targets v_gb τ_in) =
      updateAbsListMultiKeepNoPureShr (taintAbsIds ids true Ω) targets v_gb τ_in := by
  rcases Ω with ⟨env, abs⟩
  dsimp only [taintAbsIds_true, updateAbsListMultiKeepNoPureShr]
  congr 1
  simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun A _ => ?_
  simp only [taintAbsOf_absId]
  cases targets.find? (fun t => t.pipeId == A.absId) with
  | none => rfl
  | some t =>
    dsimp only [taintAbsOf, taintAbsNoPureShr]
    split <;> rfl

private theorem taintGStateAbsIds_updateGAbsListMulti_call (ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (Ω : GState) (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy) :
    taintGStateAbsIds ids true (updateGAbsListMulti tps Ω targets v_gb τ_in) =
      updateGAbsListMulti tps (taintGStateAbsIds ids true Ω) targets v_gb τ_in :=
  taintGStateAbsIds_updateGAbsListMulti ids true tps Ω targets v_gb τ_in

private theorem expandGSplitTargets_taint_call (ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (τ_in : GTy) (targets : List GSplitPendingTarget) :
    expandGSplitTargets tps θ (taintGStateAbsIds ids true Ω) τ_in targets =
      expandGSplitTargets tps θ Ω τ_in targets := by
  dsimp only [expandGSplitTargets]
  congr 1; funext t
  rw [taintGStateAbsIds_lookupAbs?]
  cases Ω.lookupAbs? t.pipeId <;> simp

private theorem splitPendingTaintOkFanout_taint_call (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget)
    (h : (true = true → ∀ t ∈ targets, t.pipeId ∈ g_ids ∧
            ∀ A_p ∈ Ω₂.abs, A_p.absId = t.pipeId → A_p.regions.contains LLBCSharp.staticRegion = false) ∧
         (true = false → ReorgGen.splitPendingTaintOkFanout false tps θ Ω₂ τ_in v_gb targets)) :
    ReorgGen.splitPendingTaintOkFanout false tps θ (taintGStateAbsIds g_ids true Ω₂) τ_in v_gb targets := by
  dsimp only [ReorgGen.splitPendingTaintOkFanout, taintFloorState]
  simp only [Bool.false_eq_true, ↓reduceIte, expandGSplitTargets_taint_call]
  intro A hA tc hfind
  rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
    taintAbsIds_abs, List.mem_map] at hA
  rcases hA with ⟨A₀, hA₀_mem, rfl⟩
  have hmem_c : tc ∈ expandGSplitTargets tps θ Ω₂ τ_in targets :=
    List.mem_of_find?_eq_some hfind
  have hid_eq : tc.pipeId = (taintAbsOf (expandFanoutAbsIds tps θ g_ids) true A₀).absId := by
    simpa [beq_iff_eq] using List.find?_some hfind
  dsimp only [expandGSplitTargets] at hmem_c
  rw [List.mem_flatMap] at hmem_c
  rcases hmem_c with ⟨t, ht, htc⟩
  cases hAp : Ω₂.lookupAbs? t.pipeId with
  | none => simp [hAp] at htc
  | some A_pipe =>
    simp only [hAp] at htc
    cases hAer : A_pipe.isErased tps θ with
    | true => simp [hAer] at htc
    | false =>
      simp only [hAer, Bool.false_eq_true, ↓reduceIte] at htc
      have ⟨ht_gid, ht_ns⟩ := h.1 rfl t ht
      have ⟨hmem_cids, ⟨idx_tc, htc_id⟩⟩ :
          tc.pipeId ∈ expandFanoutAbsIds tps θ g_ids ∧ ∃ idx, tc.pipeId = fanoutAbsId t.pipeId idx := by
        cases hAf : A_pipe.isFannedOut with
        | true =>
          simp only [hAf, ↓reduceIte, List.mem_filterMap] at htc
          rcases htc with ⟨⟨c, idx⟩, hzip, hif⟩
          split at hif <;> cases hif
          have hidx_lt : idx < (A_pipe.fanoutRegions tps θ).length := by
            simpa using (mem_zipIdx_reorg (A_pipe.fanoutRegions tps θ) 0 c idx hzip).2.1
          have hcnt_lt : idx < maxFanoutCount tps θ := by
            have hcnt : A_pipe.fanoutCount tps θ = (A_pipe.fanoutRegions tps θ).length := by
              simp [GRegionAbs.fanoutCount, hAer, hAf]
            exact Nat.lt_of_lt_of_le (hcnt ▸ hidx_lt) (fanoutCount_le_maxFanoutCount tps θ A_pipe)
          exact ⟨(fanoutAbsId_mem_expand_iff tps θ g_ids t.pipeId hcnt_lt).mpr ht_gid, ⟨idx, rfl⟩⟩
        | false =>
          simp only [hAf, Bool.false_eq_true, ↓reduceIte] at htc
          split at htc
          · cases htc
          · simp only [List.mem_singleton] at htc
            have hpipe_eq : tc.pipeId = fanoutAbsId t.pipeId 0 := by rw [htc]
            have hpos : 0 < maxFanoutCount tps θ := by dsimp only [maxFanoutCount]; omega
            exact ⟨hpipe_eq ▸ (fanoutAbsId_mem_expand_iff tps θ g_ids t.pipeId hpos).mpr ht_gid,
              ⟨0, hpipe_eq⟩⟩
      have hmem_A : A₀.absId ∈ expandFanoutAbsIds tps θ g_ids := by
        have h1 : (taintAbsOf (expandFanoutAbsIds tps θ g_ids) true A₀).absId = A₀.absId :=
          taintAbsOf_absId _ _ _
        rw [← h1, ← hid_eq]; exact hmem_cids
      have hA₀_ns : LLBCSharp.staticRegion ∉ A₀.regions := by
        dsimp only [substGStateFanout, substGStateFanoutWith] at hA₀_mem
        rw [mem_substGAbsListFanout_iff] at hA₀_mem
        obtain ⟨B, hB, hA₀_sub⟩ := hA₀_mem
        have hA₀_id : A₀.absId = fanoutAbsId t.pipeId idx_tc := by
          have h1 : (taintAbsOf (expandFanoutAbsIds tps θ g_ids) true A₀).absId = A₀.absId :=
            taintAbsOf_absId _ _ _
          rw [← h1, ← hid_eq, htc_id]
        have hB_id : ∃ idx_B, A₀.absId = fanoutAbsId B.absId idx_B := by
          obtain ⟨idx_B, cOpt_B, regs_B, hA₀_eq⟩ :=
            mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hA₀_sub
          exact ⟨idx_B, by rw [hA₀_eq]; rfl⟩
        obtain ⟨idx_B, hB_id⟩ := hB_id
        have hBeq : B.absId = t.pipeId := (fanoutAbsId_inj (hB_id.symm.trans hA₀_id)).1
        have hB_ns : B.regions.contains LLBCSharp.staticRegion = false := ht_ns B hB hBeq
        have hfan_ns := fanoutRegions_containsStatic_false hnc hB_ns
        dsimp only [substGRegionAbsFanout?] at hA₀_sub
        split at hA₀_sub
        · cases hA₀_sub
        · split at hA₀_sub
          · obtain ⟨⟨c, idx'⟩, hzip', rfl⟩ := List.mem_map.mp hA₀_sub
            dsimp only [substGRegionAbsOne]
            rw [List.mem_singleton]
            intro hc_st
            have hc_in : c ∈ B.fanoutRegions tps θ :=
              List.mem_of_getElem? (by simpa using (mem_zipIdx_reorg _ 0 c idx' hzip').2.2)
            rw [← hc_st] at hc_in
            rw [List.contains_iff_mem.mpr hc_in] at hfan_ns; cases hfan_ns
          · simp only [List.mem_singleton] at hA₀_sub
            subst hA₀_sub
            dsimp only [substGRegionAbsOne]
            intro hc_in
            rw [List.contains_iff_mem.mpr hc_in] at hfan_ns; cases hfan_ns
      left
      simp [taintAbsOf_noPureShr, hmem_A, hA₀_ns]

private theorem splitPendingValidFanout_taint_call (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (h_loan : GHole) (ℓ : LLBC.Loan) (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget)
    (h : ReorgGen.splitPendingValidFanout false tps θ Ω₂ h_loan ℓ τ_in v_gb targets) :
    ReorgGen.splitPendingValidFanout false tps θ (taintGStateAbsIds g_ids true Ω₂) h_loan ℓ τ_in v_gb targets := by
  rcases h with ⟨hne, hnd, hdisj, hty, hval, hsp, hup, hner, hpipes, hok, hnoOv, hnoNest, hbm⟩
  have hup' :
      taintFloorState false (substGStateFanout tps θ (updateGAbsListMulti tps (taintGStateAbsIds g_ids true Ω₂) targets v_gb τ_in)) =
        taintFloorState false (updateAbsListMultiKeepNoPureShr
          (substGStateFanout tps θ (taintGStateAbsIds g_ids true Ω₂))
          (expandGSplitTargets tps θ (taintGStateAbsIds g_ids true Ω₂) τ_in targets)
          (substGVal θ v_gb) (substGTySym θ τ_in)) := by
    rw [expandGSplitTargets_taint_call, ← taintGStateAbsIds_updateGAbsListMulti_call,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    dsimp only [taintFloorState] at hup ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hup ⊢
    rw [hup, taintAbsIds_updateAbsListMultiKeepNoPureShr_call]
  refine ⟨by rw [expandGSplitTargets_taint_call]; exact hne, by rw [expandGSplitTargets_taint_call]; exact hnd,
    by rw [expandGSplitTargets_taint_call]; exact hdisj, hty, hval, by rw [expandGSplitTargets_taint_call]; exact hsp,
    hup', fun t ht => by obtain ⟨Ap, hAp, hAp_ner⟩ := hner t ht; exact ⟨taintGRegionAbsOf g_ids true Ap, by simp [taintGStateAbsIds_lookupAbs?, hAp], by simpa using hAp_ner⟩,
    fun t ht => by
      rw [expandGSplitTargets_taint_call,
        substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at *
      obtain ⟨Ap, hAp, huniq, hprojs, hw⟩ := hpipes t ht
      exact ⟨taintAbsOf (expandFanoutAbsIds tps θ g_ids) true Ap, by simp [taintAbsIds_findAbs?, hAp],
        by simpa [taintAbsIds_uniqueAbsAt] using huniq, by simpa [taintAbsOf_projs] using hprojs, by simpa [taintAbsOf_waitsOn] using hw⟩,
    by rw [expandGSplitTargets_taint_call]; exact hok,
    fun B hB p hp => by
      rw [expandGSplitTargets_taint_call,
        substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at *
      rw [taintAbsIds_abs, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩; rw [taintAbsOf_absId, taintAbsOf_projs] at hp; exact hnoOv B₀ hB₀ p hp,
    by rw [expandGSplitTargets_taint_call]; exact hnoNest,
    fun ℓ_m hℓ B hB p hp => by
      rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at *
      rw [taintAbsIds_abs, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩; exact hbm ℓ_m hℓ B₀ hB₀ p (by simpa [taintAbsOf_projs] using hp)⟩

private theorem postSplitPendingClearMidStateFanout_taint_call (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (aid : LLBCSharp.AbsId) (pre suf : List GVal) (τ_in : GTy) (v_gb : GVal)
    (targets : List GSplitPendingTarget) :
    postSplitPendingClearMidStateFanout tps θ (taintGStateAbsIds g_ids true Ω₂) aid pre suf τ_in v_gb targets =
      taintAbsIds (expandFanoutAbsIds tps θ g_ids) true
        (postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets) := by
  dsimp only [postSplitPendingClearMidStateFanout]
  split
  · rw [← taintGStateAbsIds_updateGAbsListMulti_call,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
  · rw [taintGStateAbsIds_updateAbsVals,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]

private theorem synthPostSplitPendingClearITreeFanout_taint_call {E : Effect} {R : Type}
    (g_ids : List LLBCSharp.AbsId) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω Ω₂ : GState) (aid : LLBCSharp.AbsId) (idx : Nat) (h_borrow : GHole)
    (ℓ : LLBC.Loan) (τ_in : GTy) (targets : List GSplitPendingTarget) (k_r : LLBCSharp.ContITree E R) :
    synthPostSplitPendingClearITreeFanout tps θ (taintGStateAbsIds g_ids true Ω)
        (taintGStateAbsIds g_ids true Ω₂) aid idx h_borrow ℓ τ_in targets k_r =
      synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid idx h_borrow ℓ τ_in targets k_r := by
  dsimp only [synthPostSplitPendingClearITreeFanout]
  rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
    expandGSplitTargets_taint_call]
  split <;> simp

private theorem symEvalStmtGen_postSplit_fanoutCall_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω₀ Ω Ω₁ Ω₂ : GState} {s : GStmt} {r : LLBCSharp.Outcome}
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal} {h_borrow : GHole}
    {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
    (heval : SymEvalStmtGen tps gprog gexterns Ω₀ s [(r, Ω)])
    (htargets_ne : targets ≠ []) (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (huniqA : Ω.UniqueAbsAt aid)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
    (hborTy : τ_in.hasBorrowsOf tps = true)
    (hsize : sizeEqBool v_gb.ty τ_in = true) (hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
    (hsplit_ign : (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = .ignored τ_in)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.ignored τ_in) = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      A_pipe.waitsOn.contains aid = true)
    (hother_pend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p | none => B.projs),
        ¬ (p.isPendingProjBorrowsGen = true ∧
          (p.containsLoan ℓ = true ∨
            ∃ t ∈ targets, ∃ p' ∈ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2,
              ∃ ℓ', p'.containsLoan ℓ' = true ∧ p.containsLoan ℓ' = true)))
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (hinv₀ : FanoutStmtInv tps θ Ω₀)
    (hvalid₁ : symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval)
    (hvalid₂ : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValidFanout false tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)
    (hsplit_taint : (substGTySym θ τ_in).hasBorrows = true →
      (true = true → ∀ t ∈ targets, t.pipeId ∈ g_ids ∧
        ∀ A_p ∈ Ω₂.abs, A_p.absId = t.pipeId → A_p.regions.contains LLBCSharp.staticRegion = false) ∧
      (true = false → ReorgGen.splitPendingTaintOkFanout false tps θ Ω₂ τ_in v_gb targets))
    (k_r : LLBCSharp.ContITree E R)
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))]
      [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r]
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r])) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true
        (substGStateFanout tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf))))]
      [k_r]
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r]) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hinv_mid := symEvalStmtGen_inv_fanoutCall θ heval hinv₀
    (symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hvalid₁)
    _ List.mem_cons_self
  have hinv_t := taintGStateAbsIds_fanoutStmtInv_call g_ids hinv_mid
  have hpsp := postSplitPendingAndClear_substFanout_itree hnc himp_uniq hinv_t.1 hinv_t.2.2
    htargets_ne htargets_nd htargets_disj hpipe_ne
    (A := taintGRegionAbsOf g_ids true A)
    (by simp [taintGStateAbsIds_lookupAbs?, hA])
    (by dsimp only [taintGRegionAbsOf]; split <;> exact hA_vals)
    (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniqA)
    (by simpa using hnotStatic)
    (by simp [taintGStateAbsIds_lookupHole?, hbor]) hnotInBor hnotInAbs hborTy hsize hty_gb hsplit_ign
    (Ω₁ := taintGStateAbsIds g_ids true Ω₁) (by simp only [taintGStateAbsIds_updateHole?, hupd₁, Option.map_some])
    (Ω₂ := taintGStateAbsIds g_ids true Ω₂) (by simp only [taintGStateAbsIds_updateHole?, hupd₂, Option.map_some])
    (fun t ht => by obtain ⟨Ap, hl, hu, hp, hw⟩ := hpipes t ht; exact ⟨taintGRegionAbsOf g_ids true Ap, by simp [taintGStateAbsIds_lookupAbs?, hl], by simpa [taintGStateAbsIds_uniqueAbsAt] using hu, by simpa [taintGRegionAbsOf_projs] using hp, by simpa [taintGRegionAbsOf_waitsOn] using hw⟩)
    (fun B hB p hp' => by simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; rw [taintGRegionAbsOf_absId, taintGRegionAbsOf_projs] at hp'; exact hother_pend B₀ hB₀ p hp')
    (hfree_end.elim Or.inl fun ⟨hsb, hf⟩ => Or.inr ⟨hsb, fun t ht => by obtain ⟨Ap, hl, hi, hr⟩ := hf t ht; exact ⟨taintGRegionAbsOf g_ids true Ap, by simp [taintGStateAbsIds_lookupAbs?, hl], by simpa [taintGRegionAbsOf_isImplicit] using hi, by simpa [taintGRegionAbsOf_regions] using hr⟩⟩)
    (fun hb => splitPendingValidFanout_taint_call g_ids tps θ hnc hnoImpStatic Ω₂ _ ℓ τ_in v_gb targets (hvalid₂ hb))
    (fun hb => splitPendingTaintOkFanout_taint_call g_ids tps θ hnc hnoImpStatic Ω₂ τ_in v_gb targets (hsplit_taint hb)) k_r
  dsimp only at hpsp
  rw [postSplitPendingClearMidStateFanout_taint_call g_ids tps θ hnc hnoImpStatic,
    synthPostSplitPendingClearITreeFanout_taint_call g_ids tps θ hnc hnoImpStatic,
    ← taintGStateAbsIds_updateGAbsListMulti_call, taintGStateAbsIds_updateAbsVals,
    substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
    substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at hpsp
  have heval_mid : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀)) (substGStmtSym θ s)
      [(r, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets))]
      [k_r] (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r]) :=
    LLBCSharp.SymEvalStmtITree.postReorg heval_c rfl rfl
      (fun i hi => by have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); subst hi0; exact ⟨0, Nat.zero_lt_one, rfl, hpsp.1⟩)
      (fun r' Ω' hm => by rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'; exact ⟨_, k_r, _, List.mem_singleton.mpr rfl, hpsp.1⟩)
  exact LLBCSharp.SymEvalStmtITree.join heval_mid rfl rfl
    (fun i hi => by have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); subst hi0; exact ⟨0, Nat.zero_lt_one, rfl, hpsp.2⟩)
    (fun r' Ω' hm => by rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'; exact ⟨_, k_r, k_r, List.mem_singleton.mpr rfl, hpsp.2⟩)

private theorem symEvalStmtGen_postReorg_fanoutCall_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
    (hreorg : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (hinv : FanoutStmtInv tps θ Ω)
    (hval₁ : symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval)
    (hval_reorg : ∀ (i : Nat) (hi : i < S₀.length),
      (pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout false tps θ)
    (hval_back : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickReorgBack reorgHint (hback q hq)).2.2.2.validFanout false tps θ)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2))) K₀
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K₀)) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2))) ks
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K₀) := by
  have hlen₀ : S₀.length = K₀.length := by simp [hK₀]
  have hinv_S₀ := symEvalStmtGen_inv_fanoutCall θ heval hinv
    (symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hval₁)
  refine LLBCSharp.SymEvalStmtITree.postReorg heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hinv_i := hinv_S₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : K₀[i]'(by omega) = lowerReorgGenContFanout tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      subst hK₀; rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (lowerReorgGenContFanout tps θ w.2.2) hget_ks
    have hre := taintAbsIds_reorgITreeM (expandFanoutAbsIds tps θ g_ids) true
      (reorgGen_substFanout_itree_comp hval false w.2.2 hinv_i.1 hinv_i.2.2 hinv_i.2.1
        (hval_reorg i hi₀) (ks[w.1.1]'(by omega)))
    refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
    simpa [hget_K₀, taintFloorState] using hre
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hmem₁, hEq⟩; cases hEq
    let w := pickReorgBack reorgHint (hback (r', Ω₁) hmem₁)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have hinv_p := hinv_S₀ w.1 w.2.1.down
    have hre := taintAbsIds_reorgITreeM (expandFanoutAbsIds tps θ g_ids) true
      (reorgGen_substFanout_itree_comp (E := E) (R := R) hval false w.2.2.2
        hinv_p.1 hinv_p.2.2 hinv_p.2.1 (hval_back (r', Ω₁) hmem₁) (fun _ => ITree.ub))
    exact ⟨taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ w.1.2), _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, by simpa [taintFloorState] using hre⟩

private theorem symEvalStmtGen_join_fanoutCall_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
    (hjoin : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (hinv : FanoutStmtInv tps θ Ω)
    (hval₁ : symEvalStmtGen_validFanoutCall reorgHint relHint prog θ heval)
    (hval_j : ∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout tps θ)
    (hval_b : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validFanout tps θ)
    (hok_j : ∀ (i : Nat) (hi : i < S₀.length),
      StateRelGenTaintOk_fan g_ids true (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2)
    (hok_b : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      StateRelGenTaintOk_fan g_ids true (pickRelBack relHint (hback q hq)).2.2.2)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2))) K₀
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K₀)) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2))) ks
      (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K₀) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hlen₀ : S₀.length = K₀.length := by simp [hK₀]
  have hinv_S₀ := symEvalStmtGen_inv_fanoutCall θ heval hinv
    (symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval hval₁)
  refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hinv_i := hinv_S₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    have hsr := stateRelGen_substFanout hval himp_uniq (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
      (taintStateRelGenCall g_ids w.2.2 (hok_j i hi₀))
      (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids hinv_i.1)
      ((taintGStateAbsIds_fanoutStmtInv_call g_ids hinv_i).2.1)
      (stateRelGen_validFanout_taintCall g_ids hnc hnoImpStatic w.2.2 (hok_j i hi₀) (hval_j i hi₀))
      (ks[w.1.1]'(by omega))
    rw [synthStateRelGenITreeFanout_taintCall g_ids hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at hsr
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : K₀[i]'(by omega) =
        synthStateRelGenITreeFanout tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      subst hK₀; rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (synthStateRelGenITreeFanout tps θ w.2.2) hget_ks
    refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
    simpa [hget_K₀] using hsr
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
    let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have hinv_p := hinv_S₀ w.1 w.2.1.down
    have hsr := stateRelGen_substFanout hval himp_uniq (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
      (taintStateRelGenCall g_ids w.2.2.2 (hok_b (r', Ω₁) hq_mem))
      (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids hinv_p.1)
      ((taintGStateAbsIds_fanoutStmtInv_call g_ids hinv_p).2.1)
      (stateRelGen_validFanout_taintCall g_ids hnc hnoImpStatic w.2.2.2 (hok_b (r', Ω₁) hq_mem) (hval_b (r', Ω₁) hq_mem))
      (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
    rw [synthStateRelGenITreeFanout_taintCall g_ids hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at hsr
    exact ⟨taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ w.1.2), _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩

private theorem symEvalStmtGen_ifSym_fanoutCall_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} (g_ids : List LLBCSharp.AbsId)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) (hval : ValidTySubstMulti tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt} {S₀ S₁ : List (LLBCSharp.Outcome × GState)}
    (hcond : EvalOpGen tps Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool) (hmt : hcond.MoveTyEqFanout)
    (hnb : Ω'.noSymBFanout σ) (hsz₀ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false))) (her : ErasedAbsEmptyVals tps θ Ω)
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) (ks : List (LLBCSharp.ContITree E R)) (_hlen : ks.length = (S₀ ++ S₁).length)
    {k₀ k₁ : LLBCSharp.ContITree E R}
    (he₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ (Ω'.substSym σ (.lit (.bool true)))))
      (substGStmtSym θ s₀) (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
      (ks.take S₀.length) k₀)
    (he₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ (Ω'.substSym σ (.lit (.bool false)))))
      (substGStmtSym θ s₁) (S₁.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
      (ks.drop S₀.length) k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))
      (substGStmtSym θ (.ite op s₀ s₁)) ((S₀ ++ S₁).map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2))) ks
      (fun ρ => ITree.bind (LLBCSharp.translateOperandITree (substGStateFanout tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have her_t := taintGStateAbsIds_erasedAbsEmptyVals_call g_ids her
  have huniq_t : ∀ aid, (taintGStateAbsIds g_ids true Ω).UniqueAbsAt aid :=
    fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (huniq aid)
  let hcond_t := taintEvalOpGen_call g_ids hcond
  have hif := symEvalStmtGen_ifSymbolic_fanout_lower hval her_t huniq_t hcond_t hsym
    ((taintGStateAbsIds_noSymBFanout_call g_ids σ).mpr hnb)
    ((taintGStateAbsIds_symSizeMatchesAtFanout_call g_ids θ σ _).mpr hsz₀)
    ((taintGStateAbsIds_symSizeMatchesAtFanout_call g_ids θ σ _).mpr hsz₁)
    (evalOpGen_envTypesPreserved_fanout tps θ hcond_t her_t huniq_t (taintEvalOpGen_moveTyEq_call g_ids hcond hmt))
    (by rw [← taintGStateAbsIds_substSym, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]; exact he₀)
    (by rw [← taintGStateAbsIds_substSym, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]; exact he₁)
  rwa [List.take_append_drop, ← List.map_append,
    substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
    taintAbsIds_translateOperandITree] at hif

mutual
theorem symEvalStmtGen_substFanoutCall_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (g_ids : List LLBCSharp.AbsId)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → FanoutStmtInv tps θ Ω →
      symEvalStmtGen_validFanoutCall reorgHint relHint prog θ d →
      SymEvalStmtGenCallTaintOk_fan relHint prog g_ids d →
      SymEvalStmtGenSplitTaintOk_fan θ g_ids true d →
      LLBCSharp.SymEvalStmtITree prog fnEnv
        (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2))) ks
        (synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    have hinv₁ : FanoutStmtInv tps θ _ :=
      ⟨erasedAbsEmptyVals_reorgGen tps θ hreorg her huniq hv.1,
       pipePairsAdjacent_reorgGen hreorg hadj,
       fun aid => uniqueAbsAt_reorgGen hreorg aid (huniq aid)⟩
    have heval_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval ks hlen hinv₁ hv.2 hok hst
    exact LLBCSharp.SymEvalStmtITree.reorg
      (taintAbsIds_reorgITreeM (expandFanoutAbsIds tps θ g_ids) true
        (reorgGen_substFanout_itree_comp hval false hreorg her huniq hadj hv.1 _))
      heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.skip _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, hinv, hv, hok, hst => by
    have hinv₀ := symEvalStmtGen_inv_fanoutCall θ heval₀ hinv
      (symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq htp_nodup heval₀ hv.1)
    have hcont_c := symEvalContGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep hcont ks hlen hinv₀ hv.2 hok.2 hst.2
    have heval_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval₀
      (synthSymEvalContGenITreeFanoutCall reorgHint relHint prog fnEnv θ hcont ks)
      hcont_c.1 hinv hv.1 hok.1 hst.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have ht := taintGStateAbsIds_erasedAbsEmptyVals_call g_ids her
    have hu : ∀ aid, (taintGStateAbsIds g_ids true Ω).UniqueAbsAt aid :=
      fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (huniq aid)
    let hc := taintEvalOpGen_call g_ids hcond
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hc ht hu (taintEvalOpGen_moveTyEq_call g_ids hcond hv.1)
    have hinv' : FanoutStmtInv tps θ _ :=
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval ks hlen hinv' hv.2 hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_call_eq g_ids tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_ifTrue_fanout_lower hval ht hu hc htys he_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have ht := taintGStateAbsIds_erasedAbsEmptyVals_call g_ids her
    have hu : ∀ aid, (taintGStateAbsIds g_ids true Ω).UniqueAbsAt aid :=
      fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (huniq aid)
    let hc := taintEvalOpGen_call g_ids hcond
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hc ht hu (taintEvalOpGen_moveTyEq_call g_ids hcond hv.1)
    have hinv' : FanoutStmtInv tps θ _ :=
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval ks hlen hinv' hv.2 hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_call_eq g_ids tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_ifFalse_fanout_lower hval ht hu hc htys he_c
  | Ω, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) (S₀ := S₀) hcond hsym he₀ he₁,
      ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    simp only [List.length_append] at hlen
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have hadj' := evalOpGen_pipePairsAdjacent_fanout hadj hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    have hinv₀ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool true))) :=
      ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
       pipePairsAdjacent_substSym_fanout hadj' _ _,
       uniqueAbsAt_substSym_fanout huniq' _ _⟩
    have hinv₁ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool false))) :=
      ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
       pipePairsAdjacent_substSym_fanout hadj' _ _,
       uniqueAbsAt_substSym_fanout huniq' _ _⟩
    have h0 := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep he₀
      (ks.take S₀.length) (List.length_take_of_le (by omega)) hinv₀ hv.2.2.2.2.1 hok.1 hst.1
    have h1 := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep he₁
      (ks.drop S₀.length) (by rw [List.length_drop]; omega) hinv₁ hv.2.2.2.2.2 hok.2 hst.2
    exact symEvalStmtGen_ifSym_fanoutCall_tainted g_ids prog fnEnv θ hval hnoImpStatic hcond hsym
      hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 her huniq ks (by simpa using hlen) h0 h1
  | Ω, _, _, .matchSumLeft hr hl he, ks, hlen, hinv, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep he ks hlen hinv hv hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_call_eq g_ids tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_matchSumLeft_fanout_lower tps θ
      (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids hinv.1)
      (fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (hinv.2.2 aid))
      (taintReadPlaceGen_call g_ids hr) hl he_c
  | Ω, _, _, .matchSumRight hr hrg he, ks, hlen, hinv, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep he ks hlen hinv hv hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_call_eq g_ids tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_matchSumRight_fanout_lower tps θ
      (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids hinv.1)
      (fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (hinv.2.2 aid))
      (taintReadPlaceGen_call g_ids hr) hrg he_c
  | Ω, _, _, .output hr hc, ks, hlen, ⟨her, _, huniq⟩, _, _, _ => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen, List.map_singleton,
      ← substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact symEvalStmtGen_output_fanout_lower hval
      (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids her)
      (fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (huniq aid))
      (taintReadPlaceGen_call g_ids hr) (taintCopyValGen_call g_ids hc) (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .assign hrv hupd hfr, ks, hlen, ⟨her, _, huniq⟩, hv, _, _ => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have ht := taintGStateAbsIds_erasedAbsEmptyVals_call g_ids her
    have hu : ∀ aid, (taintGStateAbsIds g_ids true Ω).UniqueAbsAt aid :=
      fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids true Ω aid).mpr (huniq aid)
    let hr := taintEvalRvalGen_call g_ids hrv
    have htys := evalRvalGen_envTypesPreserved_fanout tps θ hr ht hu (taintEvalRvalGen_moveTyEq_call g_ids hrv hv)
    have ha := symEvalStmtGen_assign_fanout_lower (prog := prog) (fnEnv := fnEnv) hval ht hu hr
      (taintUpdatePlaceGen_call g_ids hupd)
      (by simpa [taintGStateAbsIds_lookupIdent?] using hfr) htys (ks.headD (fun _ => ITree.ub))
    rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      taintAbsIds_applyAssignITree, ← taintGStateAbsIds_setIdent,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic] at ha
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen, List.map_singleton]
    exact ha
  | _, _, _, .ret _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.ret _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .panic _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.panic _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .abort _, ks, hlen, _, _, _, _ => by
    cases ks with
    | nil => exact LLBCSharp.SymEvalStmtITree.abort _
    | cons _ _ => simp at hlen
  | _, _, _, .brk _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.brk _ i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.cont _ i (ks.headD (fun _ => ITree.ub))
  | Ω₀, _, _, .callSymbolic (dest := dest) (fnName := fnName) (args := args) (onUnwind := onUnwind)
      (sig := sig) (tyInst := tyInst) (regMap := regMap) (argVals := argVals) (newAbs := newAbs)
      (v_out := v_out) (v_p := v_p) (u := u) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω')
      _ _ _ _ _ _ _ hargs hinst hupd hfresh _, ks, hlen, hinv₀, hv, hok, _ => by
    obtain ⟨hmt, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
      hreg_disj, hp_nt, hp_sh, hp_deep, hp_exp, hp_regs, hp_tv,
      hr_sh, hr_exp, hr_regs, hr_tv, htvar_er, habs_sc, hfreshEdges,
      hnbd_fd, hchild_flat, hchild_dag⟩ := hv
    have hfd_ret_regs := fd_ret_regs_of_subst hval himp himp_none himp_uniq hnoImpStatic
      hfd_regs hfd_retTy hr_sh hr_exp hr_regs
    dsimp only [SymEvalStmtGenCallTaintOk_fan] at hok
    rw [hfd] at hok
    dsimp only at hok
    let needTaint := callNeedTaintFanout fd sig
    let g_callIds := if needTaint then newAbs.map GRegionAbs.absId else []
    let ids_rest := g_ids.filter (fun aid => !g_callIds.contains aid)
    have hdisj_rest : true = true → ∀ B ∈ newAbs, B.absId ∉ ids_rest := by
      intro _ B hB hmem
      simp only [ids_rest, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hmem
      by_cases hnt : needTaint = true
      · have hm_c : B.absId ∈ g_callIds := by simp [g_callIds, hnt]; exact ⟨B, hB, rfl⟩
        exact hmem.2 hm_c
      · have hnt_f : callNeedTaintFanout fd sig = false := Bool.eq_false_iff.mpr hnt
        simp [hnt_f] at hok
        exact hok B hB hmem.1
    have hsub_call : ∀ aid ∈ g_callIds, aid ∈ g_ids := by
      intro aid haid
      by_cases hnt : needTaint = true
      · simp [g_callIds, hnt] at haid
        rcases haid with ⟨B, hB, rfl⟩
        have hnt_t : callNeedTaintFanout fd sig = true := hnt
        simp [hnt_t] at hok
        exact hok B hB
      · simp [g_callIds, hnt] at haid
    have hdisj_Ω₀ : ∀ B ∈ Ω₀.abs, B.absId ∉ g_callIds := by
      intro B hB hm
      by_cases hnt : needTaint = true
      · simp [g_callIds, hnt] at hm
        rcases hm with ⟨C, hC, hBC⟩
        obtain ⟨hfr_C, _⟩ := gInstSig_absIds_mem_and_nodup himp_uniq htp_nodup hinst hreg_disj
        have hfrC := hfr_C C hC
        simp only [GState.FreshAbsId, GState.hasAbsId, List.any_eq_false, beq_iff_eq] at hfrC
        have hBn : B ∈ Ω_n.abs := (evalArgsGen_abs_eq hargs).symm ▸ hB
        exact hfrC B hBn hBC.symm
      · simp [g_callIds, hnt] at hm
    have hcall := symEvalStmtGen_callSymbolic_fanout_lower_with_taint (fnEnv := fnEnv) (onUnwind := onUnwind)
      hval himp himp_none himp_uniq
      htp_uniq htp_nodup htvar_ns htvar_deep hinv₀ hfd hfd_regs hfd_params hfd_retTy hfd_outlives
      hfd_pure hfd_ret_regs hargs hmt hinst hupd hfresh hreg_disj
      hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
      htvar_er habs_sc hfreshEdges hnbd_fd hchild_flat hchild_dag
      ids_rest true hdisj_rest (ks.headD (fun _ => ITree.ub))
    have hpre_eq := taintAbsIds_expand_filter_pre tps θ g_ids g_callIds Ω₀ hdisj_Ω₀
    have hpost_eq := taintAbsIds_expand_filter_post tps θ g_ids g_callIds
      (substGStateFanout tps θ (Ω'.setIdent (.unnamed u) v_p)) hsub_call
    let isDag := !fd.nestedInnerRegionsDag.isEmpty
    let b_call := if !isDag && fd.nestedInnerRegions.isEmpty then false else fd.hasNonStaticMutSignature
    let newAbs_c := (substGAbsListFanout false (fun _ => 0) tps θ newAbs).map
      (fun A => if b_call && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    let k_itree :=
      if isDag then
        LLBCSharp.applyCallSymbolicDagITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u
          (ks.headD (fun _ => ITree.ub))
      else
        LLBCSharp.applyCallSymbolicITree fnEnv (substGStateFanout tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u
          (ks.headD (fun _ => ITree.ub))
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen, List.map_singleton]
    dsimp only [synthSymEvalStmtGenITreeFanoutCall]
    rw [hfd]
    dsimp only
    exact Eq.mp ((congrArg (fun s₀ => LLBCSharp.SymEvalStmtITree prog fnEnv s₀
        (substGStmtSym θ (.call dest fnName args onUnwind))
        [(.unit, taintAbsIds (expandFanoutAbsIds tps θ ids_rest) true
          (taintAbsIds (expandFanoutAbsIds tps θ g_callIds) true
            (substGStateFanout tps θ (Ω'.setIdent (.unnamed u) v_p))))]
        [ks.headD (fun _ => ITree.ub)] k_itree) hpre_eq).trans
      (congrArg (fun s₁ => LLBCSharp.SymEvalStmtITree prog fnEnv
        (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
        (substGStmtSym θ (.call dest fnName args onUnwind))
        [(.unit, s₁)]
        [ks.headD (fun _ => ITree.ub)] k_itree) hpost_eq)) hcall.1
  | Ω₀, _, _, .callSymbolicWithPanic (dest := dest) (fnName := fnName) (args := args)
      (onUnwind := onUnwind) (sig := sig) (tyInst := tyInst) (regMap := regMap)
      (argVals := argVals) (newAbs := newAbs) (newAbs_panic := newAbs_panic)
      (v_out := v_out) (v_p := v_p) (u := u) (S_unw := S_unw)
      (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω_panic_abs := Ω_panic_abs) (Ω' := Ω')
      _ _ _ _ _ _ _ hargs hinst hupd hfresh hinst_panic hunw, ks, hlen, hinv₀, hv, hok, hst => by
    obtain ⟨hmt, ⟨fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
      hreg_disj, hp_nt, hp_sh, hp_deep, hp_exp, hp_regs, hp_tv,
      hr_sh, hr_exp, hr_regs, hr_tv, htvar_er, habs_sc, hfreshEdges,
      hnbd_fd, hchild_flat, hchild_dag, hchild_p_flat, hchild_p_dag⟩, hv_unw⟩ := hv
    have hfd_ret_regs := fd_ret_regs_of_subst hval himp himp_none himp_uniq hnoImpStatic
      hfd_regs hfd_retTy hr_sh hr_exp hr_regs
    rcases hok with ⟨hok_call, hok_unw⟩
    rw [hfd] at hok_call
    dsimp only at hok_call
    have hinv_n : FanoutStmtInv tps θ Ω_n :=
      ⟨evalArgsGen_erasedAbsEmptyVals_fanout tps θ hinv₀.1 hargs,
       evalArgsGen_pipePairsAdjacent_fanout hinv₀.2.1 hargs,
       evalArgsGen_uniqueAbsAt_fanout hinv₀.2.2 hargs⟩
    have hinv_p : FanoutStmtInv tps θ Ω_panic_abs :=
      SubstPanicFanout.gInstSigPanic_fanoutStmtInv himp_uniq htp_nodup hinst_panic hinv_n
        hreg_disj hp_exp hfreshEdges
    have hks_eq : ks.headD (fun _ => ITree.ub) :: ks.drop 1 = ks := by
      cases ks with
      | nil => simp at hlen
      | cons _ _ => rfl
    have hlen_unw : (ks.drop 1).length = S_unw.length := by
      simp only [List.length_cons] at hlen
      rw [List.length_drop]; omega
    have hunw_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep hunw
      (ks.drop 1) hlen_unw hinv_p hv_unw hok_unw hst
    have hok_t : callNeedTaintFanout fd sig = true →
        (∀ B ∈ newAbs, B.absId ∈ g_ids) ∧ (∀ B ∈ newAbs_panic, B.absId ∈ g_ids) :=
      fun h => by rw [h] at hok_call; exact hok_call
    have hok_f : callNeedTaintFanout fd sig = false →
        (∀ B ∈ newAbs, B.absId ∉ g_ids) ∧ (∀ B ∈ newAbs_panic, B.absId ∉ g_ids) :=
      fun h => by rw [h] at hok_call; exact hok_call
    let k_ok := ks.headD (fun _ => ITree.ub)
    let k_unw := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ hunw (ks.drop 1)
    dsimp only [synthSymEvalStmtGenITreeFanoutCall]
    rw [hfd, ← hks_eq]
    by_cases hni : fd.nestedInnerRegionsDag = []
    · have hni' : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := hni
      have hnest_of : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] :=
        nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil hni'
      have hfd_nest_nil : fd.nestedInnerRegions = [] := by
        refine Eq.trans ?_ hnest_of
        simp [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf,
          LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, List.flatMap_map, Function.comp_def]
      have hcnt : callNeedTaintFanout fd sig = false := by
        dsimp only [callNeedTaintFanout]; rw [hni, hfd_nest_nil]; rfl
      have hnin := hok_f hcnt
      have hk_eq := synthCallWithPanicITree_eq_flat fnEnv (substGStateFanout tps θ Ω₀)
        (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ)) fd
        (substGAbsListFanout false (fun _ => 0) tps θ newAbs)
        (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic)
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw hni hfd_nest_nil
      have hflat := symEvalStmtGen_callSymbolicWithPanic_fanout_lower_flat
        (E := E) (R := R) (prog := prog) (fnEnv := fnEnv) (fnRegs := fnRegs)
        (fnName := fnName) (onUnwind := onUnwind) (u := u) (S_unw := S_unw)
        g_ids hval himp himp_none himp_uniq
        htp_uniq htp_nodup htvar_ns htvar_deep hni hinv₀ hfd hfd_regs hfd_params hfd_retTy hfd_outlives
        hfd_pure hfd_ret_regs hargs hmt hinst hupd hfresh hinst_panic hreg_disj
        hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
        htvar_er habs_sc hfreshEdges hnbd_fd (hchild_flat hni) (hchild_p_flat hni)
        hnin.1 hnin.2 k_ok k_unw (ks.drop 1) hunw_c
      exact Eq.mp (congrArg (LLBCSharp.SymEvalStmtITree prog fnEnv
        (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
        (substGStmtSym θ (.call dest fnName args onUnwind))
        ((((.unit, Ω'.setIdent (.unnamed u) v_p)) :: S_unw).map fun p =>
          (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
        (k_ok :: ks.drop 1)) hk_eq.symm) hflat
    · have hne_ne : ∀ (l : List LLBC.RegionVar), l ≠ [] → (!l.isEmpty) = true := by
        rintro (_ | _) h
        · exact absurd rfl h
        · rfl
      have hisDag_t : (!fd.nestedInnerRegionsDag.isEmpty) = true := hne_ne fd.nestedInnerRegionsDag hni
      have hcnt_eq : callNeedTaintFanout fd sig =
          (fd.hasNonStaticMutSignature && (sig.pureShrOk && !sig.emitBack)) := by
        dsimp only [callNeedTaintFanout]; rw [hisDag_t]; rfl
      have hk_eq := synthCallWithPanicITree_eq_dag fnEnv (substGStateFanout tps θ Ω₀)
        (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ)) fd
        (substGAbsListFanout false (fun _ => 0) tps θ newAbs)
        (substGAbsListFanout false (fun _ => 0) tps θ newAbs_panic)
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw hisDag_t
      have hdag := symEvalStmtGen_callSymbolicWithPanic_fanout_lower_dag
        (E := E) (R := R) (prog := prog) (fnEnv := fnEnv) (fnRegs := fnRegs)
        (fnName := fnName) (onUnwind := onUnwind) (u := u) (S_unw := S_unw)
        g_ids hval himp himp_none himp_uniq
        htp_uniq htp_nodup htvar_ns htvar_deep hni hinv₀ hfd hfd_regs hfd_params hfd_retTy hfd_outlives
        hfd_pure hfd_ret_regs hargs hmt hinst hupd hfresh hinst_panic hreg_disj
        hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv
        htvar_er habs_sc hfreshEdges hnbd_fd (hchild_dag hni) (hchild_p_dag hni)
        (fun h => hok_t (hcnt_eq.trans h)) (fun h => hok_f (hcnt_eq.trans h))
        k_ok k_unw (ks.drop 1) hunw_c
      exact Eq.mp (congrArg (LLBCSharp.SymEvalStmtITree prog fnEnv
        (taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ Ω₀))
        (substGStmtSym θ (.call dest fnName args onUnwind))
        ((((.unit, Ω'.setIdent (.unnamed u) v_p)) :: S_unw).map fun p =>
          (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
        (k_ok :: ks.drop 1)) hk_eq.symm) hdag
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg hback, ks, hlen, hinv, hv, hok, hst => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval K₀ (by simp [K₀]) hinv hv.1 hok hst
    exact symEvalStmtGen_postReorg_fanoutCall_tainted g_ids reorgHint relHint prog fnEnv θ hval himp_uniq
      htp_nodup heval hreorg hback ks hlen hinv hv.1 hv.2.1 hv.2.2 K₀ rfl he_c
  | _, _, _, .join (S₀ := S₀) heval hjoin hback, ks, hlen, hinv, hv, hok, hst => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval K₀ (by simp [K₀]) hinv hv.1 hok.1 hst
    exact symEvalStmtGen_join_fanoutCall_tainted g_ids reorgHint relHint prog fnEnv θ hval himp_uniq
      htp_nodup hnoImpStatic heval hjoin hback ks hlen hinv hv.1 hv.2.1 hv.2.2 hok.2.1 hok.2.2 K₀ rfl he_c
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (aid := aid) (pre := pre) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval hne hnd hdisj hpipe_ne hA hA_vals huniqA
      hbor hnotInBor hnotInAbs hborTy _ _ hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend
      hfree_end hnotStatic, ks, hlen, hinv, hv, hok, hst => by
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r
    have he_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep heval [k_mid] rfl hinv hv.1 hok hst.1
    rw [← list_eq_singleton_headD_call ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_postSplit_fanoutCall_tainted g_ids reorgHint relHint prog fnEnv θ hval himp_uniq
      htp_nodup hnoImpStatic heval hne hnd hdisj hpipe_ne hA hA_vals huniqA hnotStatic
      hbor hnotInBor hnotInAbs hborTy hsize hty_gb hsplit_ign
      hupd₁ (hsplit_ign ▸ hupd₂) hpipes hother_pend hfree_end hinv hv.1 hv.2 hst.2 k_r he_c

theorem symEvalContGen_substFanoutCall_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (g_ids : List LLBCSharp.AbsId)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → (∀ p ∈ S₀, FanoutStmtInv tps θ p.2) →
      symEvalContGen_validFanoutCall reorgHint relHint prog θ c →
      SymEvalContGenCallTaintOk_fan relHint prog g_ids c →
      SymEvalContGenSplitTaintOk_fan θ g_ids true c →
      (synthSymEvalContGenITreeFanoutCall reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) true (substGStateFanout tps θ p.2)))
        ks (synthSymEvalContGenITreeFanoutCall reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) he₁ hr, ks, hlen, hinv₀, hv, hok, hst => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen_r : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have he₁_c := symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep he₁
      (ks.take S₁.length) hlen₁ (hinv₀ _ List.mem_cons_self) hv.1 hok.1 hst.1
    have hcr_c := symEvalContGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep hr
      (ks.drop S₁.length) hlen_r (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hv.2 hok.2 hst.2
    refine ⟨by simp [synthSymEvalContGenITreeFanoutCall, hcr_c.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit he₁_c hcr_c.2
    rw [List.take_append_drop, ← List.map_append] at hc
    exact hc
  | _, _, _, .consOther (S := S_rest) hne hr, ks, hlen, hinv₀, hv, hok, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k kr =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hcr_c := symEvalContGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
        hval himp himp_none himp_uniq htp_uniq htp_nodup hnoImpStatic htvar_ns htvar_deep hr
        kr hlen (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hv hok hst
      refine ⟨by simp [synthSymEvalContGenITreeFanoutCall, hcr_c.1], ?_⟩
      exact LLBCSharp.SymEvalContITree.consNonUnit hne hcr_c.2
end

/-! ## Section 4: Top-Level Stage 2b DAG Fan-Out + Call Assembly -/

private theorem implicitRegion_eq_of_id_nodup_call {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup) :
    ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion := by
  induction tps with
  | nil => intro _ h₁; cases h₁
  | cons tp rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro tp₁ h₁ tp₂ h₂ heq
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd ⟨tp₂, h₂', heq.symm⟩ hnd.1
    · exact absurd ⟨tp₁, h₁', heq⟩ hnd.1
    · exact ih hnd.2 tp₁ h₁' tp₂ h₂' heq

private theorem projOutputDag_taint_iff_call {Ω₀ Ω₁ : LLBCSharp.State}
    (hsym : ∀ σ, Ω₀.FreshSym σ ↔ Ω₁.FreshSym σ)
    (hloan : ∀ ℓ, Ω₀.FreshLoan ℓ ↔ Ω₁.FreshLoan ℓ) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBCSharp.Val} {A : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
      {P : LLBC.RegionVar → List LLBCSharp.AbsProj},
      LLBCSharp.ProjOutputDag Ω₀ τ v A P ↔ LLBCSharp.ProjOutputDag Ω₁ τ v A P := by
  have hfwd : ∀ (S₀ S₁ : LLBCSharp.State),
      (∀ σ, S₀.FreshSym σ → S₁.FreshSym σ) →
      (∀ ℓ, S₀.FreshLoan ℓ → S₁.FreshLoan ℓ) →
      ∀ {τ : LLBCSharp.Ty} {v : LLBCSharp.Val} {A : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
        {P : LLBC.RegionVar → List LLBCSharp.AbsProj},
        LLBCSharp.ProjOutputDag S₀ τ v A P → LLBCSharp.ProjOutputDag S₁ τ v A P := by
    intro S₀ S₁ hs hl τ v A P h
    induction h with
    | symbolic hnb hf => exact .symbolic hnb (hs _ hf)
    | pair _ _ hd ih₀ ih₁ => exact .pair ih₀ ih₁ hd
    | shared hfl hf hs_l hnr hnt => exact .shared hfl (hs _ hf) (hl _ hs_l) hnr hnt
    | sharedUnfold hbor hunf hfl _ hdisj ih => exact .sharedUnfold hbor hunf (hl _ hfl) ih hdisj
    | «mut» hnb hf hfl => exact .mut hnb (hs _ hf) (hl _ hfl)
    | refMutNested hbor hshape hns hfl hf hnr => exact .refMutNested hbor hshape hns (hl _ hfl) (hs _ hf) hnr
    | symProj hbor hfl hf hh hnr => exact .symProj hbor hfl (hs _ hf) hh hnr
  intro τ v A P
  exact ⟨hfwd Ω₀ Ω₁ (fun σ => (hsym σ).mp) (fun ℓ => (hloan ℓ).mp),
    hfwd Ω₁ Ω₀ (fun σ => (hsym σ).mpr) (fun ℓ => (hloan ℓ).mpr)⟩

private theorem finalSymDag_swap_mid_taint_call (ids : List LLBCSharp.AbsId) (b : Bool)
    {fd : LLBCSharp.FunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {Ω₀ Ω' Ω₁ : LLBCSharp.State}
    (hfin : LLBCSharp.FinalSymDag fd absIds A_ext Ω₀ (taintAllNoPureShr b Ω') Ω₁) :
    LLBCSharp.FinalSymDag fd absIds A_ext Ω₀ (taintAbsIds ids true Ω') Ω₁ := by
  cases hfin with
  | @mk _ _ v_out A_out_ret_main A_out_ret_pipe _ _ _ _
      hdag hself hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys houter_links hlinksOrder
      houtlLinksValid houtlLinkTys houtlLinksOther houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder
      hnoMutRem hA_sig hstaticDisj hnoStaticReg hretShape =>
    have hre_t := taintAbsIds_eq_taintAllNoPureShr_of_subset b (ids := Ω'.abs.map LLBCSharp.RegionAbs.absId)
      (fun _ hA => List.mem_map_of_mem hA)
    have hret'_0 : LLBCSharp.ProjOutputDag Ω' fd.retTy v_out A_out_ret_main A_out_ret_pipe :=
      (projOutputDag_taint_iff_call
        (fun σ => taintAbsIds_freshSym _ b Ω' σ)
        (fun ℓ => taintAbsIds_freshLoan _ b Ω' ℓ)).mp (hre_t ▸ hret')
    have hret'_1 : LLBCSharp.ProjOutputDag (taintAbsIds ids true Ω') fd.retTy v_out A_out_ret_main A_out_ret_pipe :=
      (projOutputDag_taint_iff_call
        (fun σ => (taintAbsIds_freshSym ids true Ω' σ).symm)
        (fun ℓ => (taintAbsIds_freshLoan ids true Ω' ℓ).symm)).mp hret'_0
    exact LLBCSharp.FinalSymDag.mk hdag hself hlenPipe hnodupAll hpipe₀ hret₀ hret'_1
      hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys
      houtlLinksOther houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder hnoMutRem hA_sig
      hstaticDisj hnoStaticReg hretShape

private theorem finalSymDag_absIds_subset_init_call {fd : LLBCSharp.FunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext₀ A_ext₁ : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {paramVals : List LLBCSharp.Val} {Ω₀ Ω' Ω₁ : LLBCSharp.State}
    (hinit : LLBCSharp.InitSymDag fd absIds A_ext₀ paramVals Ω₀)
    (hfin : LLBCSharp.FinalSymDag fd absIds A_ext₁ Ω₀ Ω' Ω₁) :
    ∀ A ∈ Ω₁.abs, A.isStatic = false → A.absId ∈ Ω₀.abs.map LLBCSharp.RegionAbs.absId := by
  cases hinit with
  | @mk pipeIds₀ A_out₀ P_ext₀ P_out₀ _ A_in₀ sid₀ _ _ _ _ _ _ _ _ _ hA_in _ hndReg _ _ _ _ =>
  cases hfin with
  | @mk pipeIds₁ _ _ _ _ _ _ _ _ _ _ hlenPipe₁ _ hpipe₀ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ _ =>
  intro A hA hnotSt
  rw [LLBCSharp.FunDecl.finalSymState_abs, hA_sig, List.mem_append] at hA
  rcases hA with hA | hA_st
  · rcases LLBCSharp.buildDagAbsList_mem_cases hA with ⟨ρ, _, hρ_ni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have hndNi : fd.nestedInnerRegionsDag.Nodup := hndReg.filter _
      obtain ⟨id_p, _, hlk⟩ := LLBCSharp.lookupDagAbsId?_mem hlenPipe₁ hndNi hρ_ni
      obtain ⟨i, hi, hρ_eq, hid_eq⟩ := (LLBCSharp.lookupDagAbsId?_some_iff hlenPipe₁ hndNi).mp hlk
      have hzip : (id_p, ρ) ∈ pipeIds₁.zip fd.nestedInnerRegionsDag :=
        List.mem_iff_getElem.mpr ⟨i, by simp [hlenPipe₁, hi], by simp [List.getElem_zip, hid_eq, hρ_eq]⟩
      obtain ⟨B, hB_mem, hB_id, _⟩ := hpipe₀ (id_p, ρ) hzip
      refine List.mem_map.mpr ⟨B, hB_mem, ?_⟩
      dsimp only; rw [hlk, Option.getD_some, hB_id]
    · have hm := LLBCSharp.buildDagAbsList_mem_main (pipeVals := fun _ => [])
        (pipeProjs := fun ρ => P_ext₀ ρ ++ P_out₀ ρ)
        (mainVals := fun ρ => (A_ext₀ ρ).1 ++ (A_out₀ ρ).1)
        (mainProjs := fun ρ => (A_ext₀ ρ).2 ++ (A_out₀ ρ).2)
        (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
        (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
        (nestedInner := fd.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds₀)
        (noPureShr := (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) hρ
      have hm' : _ ∈ A_in₀ := hA_in ▸ List.mem_append_left (LLBCSharp.mkStaticOutAbs sid₀ (A_out₀ LLBCSharp.staticRegion).1) hm
      rw [← LLBCSharp.FunDecl.initSymState_abs fd paramVals A_in₀] at hm'
      exact List.mem_map.mpr ⟨_, hm', rfl⟩
  · obtain ⟨_, hA_eq⟩ := LLBCSharp.mem_mkStaticOutAbs hA_st
    have hst : A.isStatic = true := (LLBCSharp.RegionAbs.isStatic_iff A).mpr (by rw [hA_eq])
    rw [hst] at hnotSt; cases hnotSt

private theorem taintAbsIds_init_eq_call_of_sub_init (tps : List TyParamDecl) (θ : TySubst)
    (b : Bool) (Ω₀ : GState) (g_extra : List LLBCSharp.AbsId) (Ω_s : LLBCSharp.State)
    (hdisj_call : ∀ A ∈ Ω₀.abs, A.absId ∉ g_extra)
    (hsub : ∀ A ∈ Ω_s.abs, A.isStatic = false → A.absId ∈ (substGStateFanout tps θ Ω₀).abs.map LLBCSharp.RegionAbs.absId) :
    taintAbsIds (expandFanoutAbsIds tps θ
        ((if b then Ω₀.abs.map GRegionAbs.absId else []) ++ g_extra)) true Ω_s =
      taintAllNoPureShr b Ω_s := by
  let g_init := Ω₀.abs.map GRegionAbs.absId
  let c_tot := expandFanoutAbsIds tps θ ((if b then g_init else []) ++ g_extra)
  cases b with
  | false =>
    rcases Ω_s with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, taintAllNoPureShr_false]
    congr 1
    refine (List.map_congr_left fun A hA => ?_).trans (List.map_id' abs)
    cases hst : A.isStatic with
    | true => exact taintAbsOf_of_isStatic _ _ hst
    | false =>
      obtain ⟨B, hB, hBid⟩ := List.mem_map.mp (hsub A hA hst)
      have hB_exp := substGAbsListFanout_absIds_subset_expand tps θ Ω₀.abs B hB
      rw [hBid, mem_expandFanoutAbsIds_iff] at hB_exp
      rcases hB_exp with ⟨aid₀, haid₀, _, _, hAeq⟩
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp haid₀
      have hnin : A.absId ∉ c_tot := by
        simp only [c_tot, Bool.false_eq_true, ↓reduceIte, List.nil_append, mem_expandFanoutAbsIds_iff]
        rintro ⟨aid₁, haid₁, _, _, heq₁⟩
        exact hdisj_call B₀ hB₀ ((fanoutAbsId_inj (hAeq.symm.trans heq₁)).1 ▸ haid₁)
      exact taintAbsOf_not_mem true hnin
  | true =>
    refine taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset true fun A hA hst => ?_
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp (hsub A hA hst)
    have hB_exp := substGAbsListFanout_absIds_subset_expand tps θ Ω₀.abs B hB
    rw [hBid, mem_expandFanoutAbsIds_iff] at hB_exp
    rcases hB_exp with ⟨aid₀, haid₀, idx₀, hidx₀, hAeq⟩
    simp only [↓reduceIte, mem_expandFanoutAbsIds_iff, List.mem_append]
    exact ⟨aid₀, Or.inl haid₀, idx₀, hidx₀, hAeq⟩

noncomputable def synthGenFnSemDagFanoutCall {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  let Ω₀_c := taintAllNoPureShr b (substGStateFanout gfd.tyParams θ d.Ω₀Of)
  let K_exit := synthExitContsDagFanout finalHint θ d.hexitOf finalPanicHint
  let e_body := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGVal θ)) Ω₀_c.abs e_body

theorem borrowChecksSemDag_of_genDeriv_dag_fanout_call_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWFFanout gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_validFanoutCall reorgHint relHint prog θ d.hevalOf)
    (hexit_v : GenDerivDagExitValidFanout finalHint θ d.hinitOf d.hexitOf)
    (htvar_ns : ∀ tp ∈ gfd.tyParams, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true := by decide)
    (htvar_deep : ∀ tp ∈ gfd.tyParams, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true := by decide)
    (hdisj_call : ∀ A ∈ d.Ω₀Of.abs, A.absId ∉ collectCallTaintIdsFanoutCall prog d.hevalOf := by decide)
    (heval_taint : SymEvalStmtGenCallTaintOk_fan relHint prog
        ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
          then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenCallTaintOk_fan, SymEvalContGenCallTaintOk_fan,
        collectCallTaintIdsFanoutCall, collectCallTaintIdsContFanoutCall, callTaintIdsFanout, callNeedTaintFanout]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (simp [StateRelGenTaintOk_fan]; done)
        | (decide; done)
        | (intro i hi
           try simp only [List.length_cons, List.length_nil] at hi
           rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
           all_goals first
             | omega
             | (dsimp only [pickRelBranch]
                split
                · next res hfind =>
                  dsimp only [findRelIdx?] at hfind
                  (conv at hfind => lhs; whnf)
                  injection hfind with hres; cases hres
                  simp [StateRelGenTaintOk_fan]
                · next hfind =>
                  exfalso; revert hfind
                  dsimp only [findRelIdx?]
                  (conv => arg 1; lhs; whnf)
                  intro h; cases h))
        | (intro a b hq
           try rcases hq with ⟨rfl, rfl⟩
           try ((conv at hq => arg 1; whnf)
                simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at hq
                first | (rcases hq with ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
           all_goals (
             dsimp only [pickRelBack]
             split
             · next res hfind =>
               dsimp only [findRelBack?] at hfind
               (conv at hfind => lhs; whnf)
               injection hfind with hres; cases hres
               simp [StateRelGenTaintOk_fan]
             · next hfind =>
               exfalso; revert hfind
               dsimp only [findRelBack?]
               (conv => arg 1; lhs; whnf)
               intro h; cases h)))
    (hexit_taint : ∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk_fan ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
        then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        true (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2) := by
      intro p hp hret; dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hret ⊢
      (conv at hp => arg 1; whnf)
      try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
           first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
      all_goals try (cases hret; done)
      all_goals simp [pickFinalRet, pickFinal, finalSymRelOf, StateRelGenTaintOk_fan])
    (hsplit_taint : SymEvalStmtGenSplitTaintOk_fan θ
        ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
          then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        true d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenSplitTaintOk_fan,
        SymEvalContGenSplitTaintOk_fan, collectCallTaintIdsFanoutCall, collectCallTaintIdsContFanoutCall,
        callTaintIdsFanout, callNeedTaintFanout]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro _ t ht
             try simp only [List.mem_singleton] at ht; try subst ht
             decide
           · intro hf; cases hf))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivDagPanicExitValidFanout finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid)
    (hexit_panic_taint : ∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
      StateRelGenTaintOk_fan ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
        then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        true (SubstPanicFanout.finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2) := by
      substTopAutoPanicExitTaintFanout) :
    LLBCSharp.BorrowChecksSemDag prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemDagFanoutCall reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, _himp_fn, himp_uniq,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamDag, hretDag,
    hparamAdt, hretAdt, hexpNoNest, htvarSymParam, htvarSymRet,
    hout, htpOut, hdag, hwsDag, hnoMutRem, _,
    hnoStaticReg, htpOutlStatic, hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have htp_uniq := implicitRegion_eq_of_id_nodup_call hnd_id
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have hnc : ∀ tp ∈ gfd.tyParams,
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hparamShape_all : (gfd.params.map Prod.snd).all (GTy.staticShapeOkOf gfd.tyParams) = true := by
    rw [List.all_eq_true]; intro τ hτ; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparamShape p hp
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hvalid hexit_v hexit_panic_v hdisj_call heval_taint hexit_taint hexit_panic_taint hsplit_taint ⊢
  let hext := initExternOf hinit
  have ⟨hlenAbs, hnodupRegs, hnoImpStatic⟩ :
      absIds.length = gfd.regions.length ∧
      (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup ∧
      gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
    have hinit_extract := hinit
    cases hinit_extract with
    | @mk _ _ _ _ _ _ _ h1 _ _ _ _ h2 _ _ _ _ _ _ _ _ h4 _ _ => exact ⟨h1, h2, h4⟩
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  let absIds_c := SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds (SubstInitFinalDagFanout.initMainImpIdsOf hinit)
  let A_ext_c := SubstInitFinalDagFanout.lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGStateFanout gfd.tyParams θ Ω₀
  let g_ids := (if b then Ω₀.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog heval
  let c_ids := expandFanoutAbsIds gfd.tyParams θ g_ids
  let Ω₀_t := taintAbsIds c_ids true Ω₀_c
  let S_t := S.map fun p => (p.1, taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ p.2))
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsDagFanout finalHint θ hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITreeFanoutCall reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsDagFanout]
  have hlen_c : S_t.length = K_c.length := by simp [S_t, hlenK]
  have hΩ₀_eq : Ω₀_t = taintAllNoPureShr b Ω₀_c :=
    taintAbsIds_init_eq_call_of_sub_init gfd.tyParams θ b Ω₀
      (collectCallTaintIdsFanoutCall prog heval) Ω₀_c hdisj_call
      (fun A hA _ => List.mem_map_of_mem hA)
  have hinit_raw := SubstInitFinalDagFanout.initSymGen_subst_dag_fanout gfd θ hinit
    hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
    hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymParam hout htpOut hdag hwsDag
  have htaint_eq : ∀ s : LLBCSharp.State, SubstInitFinalDagFanout.taintAllNoPureShr b s = taintAllNoPureShr b s :=
    fun s => by
      cases b
      · rfl
      · simp [SubstInitFinalDagFanout.taintAllNoPureShr, taintAllNoPureShr_true, taintAbsNoPureShr]
  dsimp only at hinit_raw
  rw [htaint_eq] at hinit_raw
  have hinit_c : LLBCSharp.InitSymDag fd absIds_c A_ext_c paramVals_c Ω₀_t := hΩ₀_eq ▸ hinit_raw
  have hinv₀ : FanoutStmtInv gfd.tyParams θ Ω₀ :=
    ⟨initSymGen_erasedAbsEmptyVals_fan hinit,
     initSymGen_pipePairsAdjacent_fan hinit,
     initSymGen_uniqueAbsAt_fan hinit⟩
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_t fd.body S_t K_c e_body :=
    symEvalStmtGen_substFanoutCall_tainted reorgHint relHint prog fnEnv θ g_ids
      hval himp himp_none himp_uniq htp_uniq hnd_id hnoImpStatic htvar_ns htvar_deep
      heval K_c hlenK hinv₀ hvalid heval_taint hsplit_taint
  have hstaticWF : fd.regionsStaticWF = true :=
    regionsStaticWF_substGFunDecl_fanout gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp
      hparamShape hlocalShape hretShape hbodyShape
  have hids_map_eq : Ω₀_t.abs.map LLBCSharp.RegionAbs.absId = Ω₀_c.abs.map LLBCSharp.RegionAbs.absId := by
    simp [Ω₀_t]
  have hids_nonst_eq : ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) =
      ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) := by
    rw [show Ω₀_t.abs = Ω₀_c.abs.map (taintAbsOf c_ids true) from taintAbsIds_abs c_ids true Ω₀_c,
      List.filter_map, List.map_map]
    have hf1 : ((!·.isStatic) ∘ taintAbsOf c_ids true) = (!·.isStatic) :=
      funext fun A => by simp
    have hf2 : (LLBCSharp.RegionAbs.absId ∘ taintAbsOf c_ids true) = LLBCSharp.RegionAbs.absId :=
      funext fun A => taintAbsOf_absId c_ids true A
    rw [hf1, hf2]
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_t, S_t, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_⟩
  · intro args
    dsimp only [synthGenFnSemDagFanoutCall, GenDeriv.paramValsOf, GenDeriv.Ω₀Of,
      GenDeriv.hevalOf, GenDeriv.hexitOf, paramVals_c, e_body, K_c]
    rw [← hΩ₀_eq]; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_t] using hi
    have hS_get : S_t[i]'hi =
        ((S[i]'hi_S).1, taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2)) := by
      simp [S_t]
    have hinv_exit := symEvalStmtGen_inv_fanoutCall θ heval hinv₀
      (symEvalStmtGen_invPreserved_fanoutCall reorgHint relHint prog θ himp_uniq hnd_id heval hvalid)
      (S[i]'hi_S) (List.getElem_mem hi_S)
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have hfin_p_raw := SubstPanicFanout.substFinalSymPanicFanout_dag gfd θ wp.2
        hlenAbs hnodupRegs hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut
        (SubstInitFinalDagFanout.initSymGen_pipe_isImplicit hinit hnodupRegs)
        hext hparamShape_all hdag hwsDag hv_pan.2.2.1 hv_pan.2.2.2.1 hv_pan.2.2.2.2
        (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2))
      have habs_p_eq :
          SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds
            (SubstPanicFanout.finalPanicMainImpIdsOf wp.2) = absIds_c :=
        congrArg (SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds) hv_pan.1
      dsimp only at hfin_p_raw
      rw [habs_p_eq, ← hΩ₀_eq] at hfin_p_raw
      have hsub_fin_p := SubstPanicFanout.finalSymDagPanic_absIds_subset_init_fanout hinit_c hfin_p_raw
      have hΩ₁_p_eq : taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1) =
          taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ wp.1) := by
        symm
        refine taintAbsIds_init_eq_call_of_sub_init gfd.tyParams θ b Ω₀
          (collectCallTaintIdsFanoutCall prog heval) (substGStateFanout gfd.tyParams θ wp.1)
          hdisj_call fun A hA hnotSt => ?_
        have hmem_t : taintAbsNoPureShr b A ∈
            (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)).abs := by
          cases b
          · simpa [taintAbsNoPureShr] using hA
          · exact List.mem_map_of_mem hA
        have hid_t : A.absId ∈ Ω₀_t.abs.map LLBCSharp.RegionAbs.absId := by
          simpa [taintAbsNoPureShr] using hsub_fin_p (taintAbsNoPureShr b A) hmem_t (by simpa using hnotSt)
        rw [hids_map_eq] at hid_t
        exact hid_t
      have hfin_p_c : LLBCSharp.FinalSymDagPanic fd absIds_c A_ext_c Ω₀_t
          (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ wp.1)) := hΩ₁_p_eq ▸ hfin_p_raw
      have hsr_p := stateRelGen_substFanout hval himp_uniq
        (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
        (taintStateRelGenCall g_ids (SubstPanicFanout.finalPanicSymRelOf wp.2)
          (hexit_panic_taint _ (List.getElem_mem hi_S) hpan))
        (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids hinv_exit.1)
        ((taintGStateAbsIds_fanoutStmtInv_call g_ids hinv_exit).2.1)
        (stateRelGen_validFanout_taintCall g_ids hnc hnoImpStatic
          (SubstPanicFanout.finalPanicSymRelOf wp.2)
          (hexit_panic_taint _ (List.getElem_mem hi_S) hpan) hv_pan.2.1)
        (LLBCSharp.finalContDagPanicITree (E := E) fd
          ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ wp.1)))
      rw [synthStateRelGenITreeFanout_taintCall g_ids hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids true gfd.tyParams θ hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids true gfd.tyParams θ hnc hnoImpStatic] at hsr_p
      refine ⟨taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ wp.1), ?_, hfin_p_c, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · have hk1 :
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree (E := E) fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1))) =
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree (E := E) fd
                  ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ wp.1))) := by
            rw [hΩ₁_p_eq, ← hids_nonst_eq]
          rw [hk1]; exact hsr_p
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hfin_raw := SubstInitFinalDagFanout.finalSymGen_subst_dag_fanout gfd θ w.2
        hlenAbs hnodupRegs hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymRet hout htpOut
        (SubstInitFinalDagFanout.initSymGen_pipe_isImplicit hinit hnodupRegs)
        hext hdag hwsDag hv_ex.2.2.1 hv_ex.2.2.2.1 hv_ex.2.2.2.2 hnoMutRem
      have habs_eq :
          SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds
            (SubstInitFinalDagFanout.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds) hv_ex.1
      dsimp only at hfin_raw
      rw [habs_eq, htaint_eq, htaint_eq, htaint_eq, ← hΩ₀_eq] at hfin_raw
      have hfin_c := finalSymDag_swap_mid_taint_call c_ids b hfin_raw
      have hsub_fin := finalSymDag_absIds_subset_init_call hinit_c hfin_c
      have hΩ₁_eq : taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1) =
          taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ w.1) := by
        symm
        refine taintAbsIds_init_eq_call_of_sub_init gfd.tyParams θ b Ω₀
          (collectCallTaintIdsFanoutCall prog heval) (substGStateFanout gfd.tyParams θ w.1)
          hdisj_call fun A hA hnotSt => ?_
        have hmem_t : taintAbsNoPureShr b A ∈
            (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)).abs := by
          cases b
          · simpa [taintAbsNoPureShr] using hA
          · exact List.mem_map_of_mem hA
        have hid_t : A.absId ∈ Ω₀_t.abs.map LLBCSharp.RegionAbs.absId := by
          simpa [taintAbsNoPureShr] using hsub_fin (taintAbsNoPureShr b A) hmem_t (by simpa using hnotSt)
        rw [hids_map_eq] at hid_t
        exact hid_t
      have hfin_c' : LLBCSharp.FinalSymDag fd absIds_c A_ext_c Ω₀_t
          (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ w.1)) := hΩ₁_eq ▸ hfin_c
      have hsr := stateRelGen_substFanout hval himp_uniq
        (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
        (taintStateRelGenCall g_ids (finalSymRelOf w.2) (hexit_taint _ (List.getElem_mem hi_S) hret))
        (taintGStateAbsIds_erasedAbsEmptyVals_call g_ids hinv_exit.1)
        ((taintGStateAbsIds_fanoutStmtInv_call g_ids hinv_exit).2.1)
        (stateRelGen_validFanout_taintCall g_ids hnc hnoImpStatic (finalSymRelOf w.2)
          (hexit_taint _ (List.getElem_mem hi_S) hret) hv_ex.2.1)
        (LLBCSharp.finalContDagITree (E := E) fd
          ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ w.1)))
      rw [synthStateRelGenITreeFanout_taintCall g_ids hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids true gfd.tyParams θ hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids true gfd.tyParams θ hnc hnoImpStatic] at hsr
      refine ⟨taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ w.1), ?_, hfin_c', ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · have hk1 :
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree (E := E) fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1))) =
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree (E := E) fd
                  ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAbsIds c_ids true (substGStateFanout gfd.tyParams θ w.1))) := by
            rw [hΩ₁_eq, ← hids_nonst_eq]
          rw [hk1]; exact hsr
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_dag_fanout_call_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWFFanout gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_validFanoutCall reorgHint relHint prog θ d.hevalOf)
    (hexit_v : GenDerivDagExitValidFanout finalHint θ d.hinitOf d.hexitOf)
    (htvar_ns : ∀ tp ∈ gfd.tyParams, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true := by decide)
    (htvar_deep : ∀ tp ∈ gfd.tyParams, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true := by decide)
    (hdisj_call : ∀ A ∈ d.Ω₀Of.abs, A.absId ∉ collectCallTaintIdsFanoutCall prog d.hevalOf := by decide)
    (heval_taint : SymEvalStmtGenCallTaintOk_fan relHint prog
        ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
          then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenCallTaintOk_fan, SymEvalContGenCallTaintOk_fan,
        collectCallTaintIdsFanoutCall, collectCallTaintIdsContFanoutCall, callTaintIdsFanout, callNeedTaintFanout]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (simp [StateRelGenTaintOk_fan]; done)
        | (decide; done)
        | (intro i hi
           try simp only [List.length_cons, List.length_nil] at hi
           rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
           all_goals first
             | omega
             | (dsimp only [pickRelBranch]
                split
                · next res hfind =>
                  dsimp only [findRelIdx?] at hfind
                  (conv at hfind => lhs; whnf)
                  injection hfind with hres; cases hres
                  simp [StateRelGenTaintOk_fan]
                · next hfind =>
                  exfalso; revert hfind
                  dsimp only [findRelIdx?]
                  (conv => arg 1; lhs; whnf)
                  intro h; cases h))
        | (intro a b hq
           try rcases hq with ⟨rfl, rfl⟩
           try ((conv at hq => arg 1; whnf)
                simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at hq
                first | (rcases hq with ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
           all_goals (
             dsimp only [pickRelBack]
             split
             · next res hfind =>
               dsimp only [findRelBack?] at hfind
               (conv at hfind => lhs; whnf)
               injection hfind with hres; cases hres
               simp [StateRelGenTaintOk_fan]
             · next hfind =>
               exfalso; revert hfind
               dsimp only [findRelBack?]
               (conv => arg 1; lhs; whnf)
               intro h; cases h)))
    (hexit_taint : ∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk_fan ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
        then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        true (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2) := by
      intro p hp hret; dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hret ⊢
      (conv at hp => arg 1; whnf)
      try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
           first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
      all_goals try (cases hret; done)
      all_goals simp [pickFinalRet, pickFinal, finalSymRelOf, StateRelGenTaintOk_fan])
    (hsplit_taint : SymEvalStmtGenSplitTaintOk_fan θ
        ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
          then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        true d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenSplitTaintOk_fan,
        SymEvalContGenSplitTaintOk_fan, collectCallTaintIdsFanoutCall, collectCallTaintIdsContFanoutCall,
        callTaintIdsFanout, callNeedTaintFanout]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro _ t ht
             try simp only [List.mem_singleton] at ht; try subst ht
             decide
           · intro hf; cases hf))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivDagPanicExitValidFanout finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid)
    (hexit_panic_taint : ∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
      StateRelGenTaintOk_fan ((if (substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee
        then d.Ω₀Of.abs.map GRegionAbs.absId else []) ++ collectCallTaintIdsFanoutCall prog d.hevalOf)
        true (SubstPanicFanout.finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2) := by
      substTopAutoPanicExitTaintFanout) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemDagFanoutCall reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  borrowChecksSafeNested_of_dag_compiled hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (borrowChecksSemDag_of_genDeriv_dag_fanout_call_with reorgHint relHint prog fnEnv θ
      hwf d finalHint hvalid hexit_v htvar_ns htvar_deep hdisj_call heval_taint hexit_taint hsplit_taint
      finalPanicHint hexit_panic_v hexit_panic_taint)

end LeanDev.LLBCSharp.Generic
