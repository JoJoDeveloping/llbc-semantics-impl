import LeanDev.LLBCSharp.Generic.SubstInitFinalDagFanoutTop
import LeanDev.LLBCSharp.Generic.SubstGInstSigFanoutFinal
import LeanDev.LLBCSharp.Generic.SubstStmtHelpersFanout
import LeanDev.LLBCSharp.Generic.TaintFloor

/-!
# Multi-Region Fan-Out Lowering for `GInstSigPanic` & `FinalSymGenPanic` (`Generic/SubstPanicFanout.lean`)

Pure (`LinkedProgNested`-free) companion module for Wave W5a lowering generic panic-edge call and
exit judgments (`GInstSigPanic`, `FinalSymGenPanic`) under multi-region fan-out (`ValidTySubstMulti`).
-/

namespace LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp

/-- Alias for `ValidTySubstMulti` matching `PLAN_PANIC_UNWIND.md` §5.2 terminology. -/
abbrev ValidTySubstFanout := ValidTySubstMulti

namespace SubstPanicFanout
open SubstGInstSigFanout SubstInitFinalDagFanout

/-! ## Section 1: `FinalSymGenPanic` Accessors, `taintAllNoPureShr` Bridge, & Panic Slot Helpers -/

section Accessors
variable {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
  {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
  {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState}

def finalPanicMainImpIdsOf : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mids) .. => mids
def finalPanicPipeIdsOf : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (pipeIds := pids) .. => pids
def finalPanicImpLinksOf :
    FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → (LLBC.RegionVar → List GInternalLink)
  | .mk (impLinks := ls) .. => ls
def finalPanicSymRelOf :
    FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → StateRelGen gfd.tyParams Ω' Ω₁
  | .mk (hrel := hr) .. => hr
end Accessors

theorem substInitFinalDagFanout_taintAllNoPureShr_eq (b : Bool) (S : LLBCSharp.State) :
    SubstInitFinalDagFanout.taintAllNoPureShr b S =
      LeanDev.LLBCSharp.Generic.taintAllNoPureShr b S := by
  cases b <;> rfl

/-- Whole-slot pair preservation on `.panic`: `fd.remSlotTysPanicFor ρ = subtractSlotDataTys _ []`. -/
theorem remSlotTysPanicFor_eq_subtract_nil (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hρ : ρ ∈ fd.nestedInnerRegionsDag) :
    fd.remSlotTysPanicFor ρ =
      LLBCSharp.subtractSlotDataTys
        ((fd.params.map Prod.snd).flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag ρ)) [] := by
  simpa using fd.remSlotTysPanicFor_of_mem hρ

/-- Unconditional discharge of `FinalSymDagPanic.mk`'s `hnoMutRemEmpty` side condition. -/
theorem noMutRemEmpty_panic_of_outlivesChildren_nil
    {fd : LLBCSharp.FunDecl}
    (hparamShape : ∀ p ∈ fd.params, p.2.staticShapeOk = true)
    (hretShape : fd.retTy.staticShapeOk = true)
    (houtl_nil : ∀ r_long,
      LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long = []) :
    fd.hasNonStaticMutSignature = false →
      (∀ ρ ∈ fd.nestedInnerRegionsDag, fd.remSlotTysPanicFor ρ = []) ∧
      (∀ r_long ∈ fd.regions,
        ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives r_long,
          fd.remEdgeSlotTysPanicFor r_short r_long = []) := by
  intro hnoMut
  refine ⟨fun ρ hρ => ?_, fun r_long _ r_short hrs => ?_⟩
  · rw [hasNonStaticMutSignature_substGFunDecl_true_of_nestedInner_fanout hρ hparamShape hretShape] at hnoMut
    cases hnoMut
  · rw [houtl_nil r_long] at hrs; cases hrs

/-! ## Section 2: `GInstSigPanic` Invariant Preservation (`FanoutStmtInv`) -/

theorem gInstSigPanic_erasedAbsEmptyVals_fanout {tps : List TyParamDecl} {θ : TySubst}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    ErasedAbsEmptyVals tps θ Ω' := by
  cases hsig
  next paramTys retTy _ _ _ A_in_vals A_in_projs P_in
      hparamTys hretTy _ _ _ _ _ _ _ hin _ _ _ _ _ hnewAbs hΩ' _ _ _ _ =>
    subst hparamTys hretTy hΩ' hnewAbs
    intro B hB hBer
    simp only [GState.pushAbsList, List.mem_append] at hB
    rcases hB with hB | hB
    · exact her B hB hBer
    · dsimp only [buildCallAbsList] at hB
      rw [List.mem_flatMap] at hB
      rcases hB with ⟨r, hr, hmem⟩
      obtain ⟨hpi⟩ := hin r hr
      have he_r : (mapRegion tps θ r).isEmpty = true := by
        split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        · subst hmem
          dsimp only [GRegionAbs.isErased] at hBer
          simp only [Bool.and_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hBer
          exact hBer.2
        · rcases hmem with rfl | rfl <;>
          · dsimp only [GRegionAbs.isErased] at hBer
            simp only [Bool.and_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hBer
            exact hBer.2
      have hnil : mapRegion tps θ r = [] := by
        cases hmr : mapRegion tps θ r
        · rfl
        · rw [hmr] at he_r; cases he_r
      obtain ⟨hinv, hinm, hinp⟩ := projInputsGen_mapRegion_nil_empty hnil hpi hp_exp
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem; exact ⟨by simp [hinv], fun p hp => hinm p (by simpa using hp)⟩
      · rcases hmem with rfl | rfl
        · exact ⟨rfl, fun p hp => hinp p (by simpa using hp)⟩
        · exact ⟨by simp [hinv], fun p hp => hinm p (by simpa using hp)⟩

private theorem find?_zip_fst_mem_panic {α β : Type _} [BEq β] [LawfulBEq β] :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      ∀ {r : β}, r ∈ ys → ∃ id ∈ xs, ((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst = some id
  | [], [], _, _, hr => by cases hr
  | _ :: _, [], hlen, _, _ | [], _ :: _, hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, r, hr => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.zip_cons_cons, List.find?_cons]
    cases hry : y == r
    · have hr' : r ∈ ys := by
        rcases List.mem_cons.mp hr with rfl | htl
        · rw [beq_self_eq_true] at hry; cases hry
        · exact htl
      obtain ⟨id, hid, hfind⟩ := find?_zip_fst_mem_panic hlen hr'
      exact ⟨id, List.mem_cons_of_mem x hid, hfind⟩
    · exact ⟨x, List.mem_cons_self, rfl⟩

private theorem find?_zip_inj_panic {α β : Type _} [BEq β] [LawfulBEq β] :
    ∀ {xs : List α} {ys : List β}, xs.Nodup → xs.length = ys.length →
      ∀ {r₁ r₂ : β}, r₁ ∈ ys → r₂ ∈ ys →
        ((xs.zip ys).find? (fun p => p.2 == r₁)).map Prod.fst =
        ((xs.zip ys).find? (fun p => p.2 == r₂)).map Prod.fst → r₁ = r₂
  | [], [], _, _, _, _, hr₁, _, _ => by cases hr₁
  | [], _ :: _, _, hlen, _, _, _, _, _ | _ :: _, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hnd, hlen, r₁, r₂, hr₁, hr₂, heq => by
    simp only [List.nodup_cons, List.length_cons, Nat.succ.injEq] at hnd hlen
    rw [List.zip_cons_cons, List.find?_cons, List.find?_cons] at heq
    by_cases h1 : y == r₁ <;> by_cases h2 : y == r₂
    · exact (beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)
    · simp only [h1, h2, Option.map_some] at heq
      have hr₂' := (List.mem_cons.mp hr₂).resolve_left (fun h => h2 (h ▸ beq_self_eq_true r₂))
      obtain ⟨_, hid₂, hfind₂⟩ := find?_zip_fst_mem_panic hlen hr₂'
      rw [hfind₂] at heq; cases heq; exact absurd hid₂ hnd.1
    · simp only [h1, h2, Option.map_some] at heq
      have hr₁' := (List.mem_cons.mp hr₁).resolve_left (fun h => h1 (h ▸ beq_self_eq_true r₁))
      obtain ⟨_, hid₁, hfind₁⟩ := find?_zip_fst_mem_panic hlen hr₁'
      rw [hfind₁] at heq; cases heq; exact absurd hid₁ hnd.1
    · simp only [h1, h2] at heq
      exact find?_zip_inj_panic hnd.2 hlen
        ((List.mem_cons.mp hr₁).resolve_left (fun h => h1 (h ▸ beq_self_eq_true r₁)))
        ((List.mem_cons.mp hr₂).resolve_left (fun h => h2 (h ▸ beq_self_eq_true r₂))) heq

theorem gInstSigPanic_absIds_mem_and_nodup_fanout {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω')
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r) :
    (∀ B ∈ newAbs, Ω.FreshAbsId B.absId) ∧ (newAbs.map GRegionAbs.absId).Nodup := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in
      _ _ hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs _ _ _ _ _ _ _ hnewAbs _ _ _ _ _ =>
    let regions := sig.regions.map regMap
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let pipePairs := pipeIds.zip nestedRegs
    have hzip_main : mainPairs = (absIds ++ mainImpIds).zip allRegs := (List.zip_append hlenAbs).symm
    have hlen_main : (absIds ++ mainImpIds).length = allRegs.length := by
      simp [allRegs, regions, imps, hlenAbs, hlenImp]
    have hid_main_mem : ∀ r ∈ allRegs,
        ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ mainImpIds ∧
        (mainPairs.find? (fun p => p.2 == r)).map Prod.fst =
          some (((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0) := fun r hr => by
      obtain ⟨id, hid, hfind⟩ := find?_zip_fst_mem_panic hlen_main hr
      rw [hzip_main, hfind]; exact ⟨hid, rfl⟩
    have hid_pipe_mem : ∀ r ∈ nestedRegs,
        ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ pipeIds ∧
        (pipePairs.find? (fun p => p.2 == r)).map Prod.fst =
          some (((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0) := fun r hr => by
      obtain ⟨id, hid, hfind⟩ := find?_zip_fst_mem_panic hlenPipe hr
      dsimp only [pipePairs]; rw [hfind]; exact ⟨hid, rfl⟩
    refine ⟨fun B hB => ?_, ?_⟩
    · rw [hnewAbs] at hB
      exact hfreshAbs _ (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds
        paramTys retTy A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => [])
        (!(sig.pureShrOk && !sig.emitBack)) hlenAbs hlenImp hnd_all hlenPipe B hB).1
    · have hnd_main : (absIds ++ mainImpIds).Nodup := by
        rw [List.nodup_append] at hnodupAbs ⊢
        have h1 := List.nodup_append.mp hnodupAbs.1
        exact ⟨h1.1, hnodupAbs.2.1, fun a ha b hb => hnodupAbs.2.2 a (List.mem_append_left _ ha) b hb⟩
      have hnd_pipe : pipeIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodupAbs).1).2.1
      have hdisj_pm : ∀ id_p ∈ pipeIds, ∀ id_m ∈ absIds ++ mainImpIds, id_p ≠ id_m := by
        rintro id_p hp id_m hm rfl
        rw [List.nodup_append] at hnodupAbs
        rcases List.mem_append.mp hm with ha | hi
        · exact (List.nodup_append.mp hnodupAbs.1).2.2 id_p ha id_p hp rfl
        · exact hnodupAbs.2.2 id_p (List.mem_append_right _ hp) id_p hi rfl
      have hinj_main : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs,
          ((mainPairs.find? (fun p => p.2 == r₁)).map Prod.fst).getD 0 =
          ((mainPairs.find? (fun p => p.2 == r₂)).map Prod.fst).getD 0 → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hm₁ := (hid_main_mem r₁ hr₁).2; have hm₂ := (hid_main_mem r₂ hr₂).2
        rw [heq] at hm₁; rw [hzip_main] at hm₁ hm₂
        exact find?_zip_inj_panic hnd_main hlen_main hr₁ hr₂ (hm₁.trans hm₂.symm)
      have hinj_pipe : ∀ r₁ ∈ nestedRegs, ∀ r₂ ∈ nestedRegs,
          ((pipePairs.find? (fun p => p.2 == r₁)).map Prod.fst).getD 0 =
          ((pipePairs.find? (fun p => p.2 == r₂)).map Prod.fst).getD 0 → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hp₁ := (hid_pipe_mem r₁ hr₁).2; have hp₂ := (hid_pipe_mem r₂ hr₂).2
        rw [heq] at hp₁
        exact find?_zip_inj_panic hnd_pipe hlenPipe hr₁ hr₂ (hp₁.trans hp₂.symm)
      rw [hnewAbs]; dsimp only [buildCallAbsList]; rw [List.map_flatMap]
      let mkIds : LLBC.RegionVar → List LLBCSharp.AbsId := fun r =>
        let id_m := ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
        if (outerOf r).isEmpty then [id_m]
        else [((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0, id_m]
      have haux : ∀ rs : List LLBC.RegionVar, rs.Nodup → (∀ r ∈ rs, r ∈ allRegs) →
          (rs.flatMap mkIds).Nodup := by
        intro rs hrs_nd hrs_sub; induction rs with
        | nil => exact .nil
        | cons r rs ih =>
          rw [List.nodup_cons] at hrs_nd
          have hr_all := hrs_sub r List.mem_cons_self
          have ih' := ih hrs_nd.2 (fun r' hr' => hrs_sub r' (List.mem_cons_of_mem r hr'))
          have hdisj_tl : ∀ id ∈ mkIds r, id ∉ rs.flatMap mkIds := fun id hid hmem => by
            obtain ⟨r', hr', hid'⟩ := List.mem_flatMap.mp hmem
            have hr'_all := hrs_sub r' (List.mem_cons_of_mem r hr')
            have hne : r ≠ r' := fun h => hrs_nd.1 (h ▸ hr')
            dsimp only [mkIds] at hid hid'
            split at hid <;> split at hid'
            · simp only [List.mem_singleton] at hid hid'
              exact hne (hinj_main r hr_all r' hr'_all (hid.symm.trans hid'))
            · next hn' =>
              have hr'_n : r' ∈ nestedRegs := List.mem_filter.mpr ⟨hr'_all, by simp [hn']⟩
              simp only [List.mem_singleton] at hid
              rcases List.mem_cons.mp hid' with h2 | h2
              · exact hdisj_pm _ (hid_pipe_mem r' hr'_n).1 _ (hid_main_mem r hr_all).1 (hid.symm.trans h2).symm
              · simp only [List.mem_singleton] at h2; exact hne (hinj_main r hr_all r' hr'_all (hid.symm.trans h2))
            · next hn _ =>
              have hr_n : r ∈ nestedRegs := List.mem_filter.mpr ⟨hr_all, by simp [hn]⟩
              simp only [List.mem_singleton] at hid'
              rcases List.mem_cons.mp hid with h1 | h1
              · exact hdisj_pm _ (hid_pipe_mem r hr_n).1 _ (hid_main_mem r' hr'_all).1 (h1.symm.trans hid')
              · simp only [List.mem_singleton] at h1; exact hne (hinj_main r hr_all r' hr'_all (h1.symm.trans hid'))
            · next hn hn' =>
              have hr_n : r ∈ nestedRegs := List.mem_filter.mpr ⟨hr_all, by simp [hn]⟩
              have hr'_n : r' ∈ nestedRegs := List.mem_filter.mpr ⟨hr'_all, by simp [hn']⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hid hid'
              rcases hid with h1 | h1 <;> rcases hid' with h2 | h2
              · exact hne (hinj_pipe r hr_n r' hr'_n (h1.symm.trans h2))
              · exact hdisj_pm _ (hid_pipe_mem r hr_n).1 _ (hid_main_mem r' hr'_all).1 (h1.symm.trans h2)
              · exact hdisj_pm _ (hid_pipe_mem r' hr'_n).1 _ (hid_main_mem r hr_all).1 (h1.symm.trans h2).symm
              · exact hne (hinj_main r hr_all r' hr'_all (h1.symm.trans h2))
          rw [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨?_, ih', fun a ha b hb heq => hdisj_tl a ha (heq ▸ hb)⟩
          dsimp only [mkIds]; split
          · simp
          · next hn => simp [hdisj_pm _ (hid_pipe_mem r (List.mem_filter.mpr ⟨hr_all, by simp [hn]⟩)).1 _ (hid_main_mem r hr_all).1]
      refine (SubstGInstSigFanout.flatMap_congr_mem _ mkIds allRegs fun r _ => ?_).symm ▸
        haux allRegs hnd_all (fun _ h => h)
      dsimp only [mkIds]; split <;> rfl

section StmtInvHelpers
variable {tps : List TyParamDecl} {θ : TySubst}
  (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
  (htp_nodup : (tps.map TyParamDecl.id).Nodup)
  {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
  {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState}
  (hsig : GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω')

include himp_uniq htp_nodup hsig in
theorem gInstSigPanic_uniqueAbsAt_fanout
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) : ∀ aid, Ω'.UniqueAbsAt aid := by
  obtain ⟨hfr, hnd⟩ := gInstSigPanic_absIds_mem_and_nodup_fanout himp_uniq htp_nodup hsig hreg_disj
  cases hsig
  next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΩ' _ _ _ _ =>
    rw [hΩ']; intro aid; dsimp only [GState.UniqueAbsAt, GState.pushAbsList]
    rw [List.filter_append, List.length_append]
    have hle_list : ∀ xs : List GRegionAbs, (xs.map GRegionAbs.absId).Nodup →
        (xs.filter (fun B => B.absId == aid)).length ≤ 1 := fun xs hxs => by
      induction xs with
      | nil => simp
      | cons B Bs ih =>
        simp only [List.map_cons, List.nodup_cons] at hxs; simp only [List.filter_cons]
        cases hB : B.absId == aid
        · simpa using ih hxs.2
        · have hBeq := beq_iff_eq.mp hB
          have hzero : Bs.filter (fun C => C.absId == aid) = [] :=
            List.filter_eq_nil_iff.mpr fun C hC => by
              simp only [beq_iff_eq]; intro hCeq; exact hxs.1 (hBeq ▸ hCeq ▸ List.mem_map_of_mem hC)
          simp [hzero]
    have hle_new := hle_list newAbs hnd
    by_cases hmem : ∃ B ∈ newAbs, B.absId = aid
    · rcases hmem with ⟨B, hB, rfl⟩
      have hnil : Ω.abs.filter (fun C => C.absId == B.absId) = [] :=
        List.filter_eq_nil_iff.mpr fun C hC => by
          simp only [beq_iff_eq]; intro hCeq; have hfrB := hfr B hB
          simp only [GState.FreshAbsId, GState.hasAbsId, List.any_eq_false, beq_iff_eq] at hfrB
          exact hfrB C hC hCeq
      simp [hnil]; omega
    · have hnil : newAbs.filter (fun B => B.absId == aid) = [] :=
        List.filter_eq_nil_iff.mpr fun B hB => by
          simp only [beq_iff_eq]; intro hBeq; exact hmem ⟨B, hB, hBeq⟩
      have hu := huniq aid; dsimp only [GState.UniqueAbsAt] at hu; simp [hnil]; omega

private theorem pipePairsAdjacent_append_panic {xs ys : List GRegionAbs}
    (hx : PipePairsAdjacent xs) (hy : PipePairsAdjacent ys)
    (hcross : ∀ B₁ ∈ xs, ∀ B₃ ∈ ys, isFanoutPipeMainPair B₁ B₃ = false) :
    PipePairsAdjacent (xs ++ ys) := fun i j hij B₁ B₃ h1 h3 => by
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h1
    by_cases hj : j < xs.length
    · rw [List.getElem?_append_left hj] at h3; exact hx i j hij B₁ B₃ h1 h3
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h3
      exact hcross B₁ (List.mem_of_getElem? h1) B₃ (List.mem_of_getElem? h3)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h1
    rw [List.getElem?_append_right (by omega : xs.length ≤ j)] at h3
    exact hy (i - xs.length) (j - xs.length) (by omega) B₁ B₃ h1 h3

private theorem pipePairsAdjacent_flatMap_panic {α : Type _} (f : α → List GRegionAbs) :
    ∀ (xs : List α), (∀ x ∈ xs, PipePairsAdjacent (f x)) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ B₁ ∈ f x, ∀ B₃ ∈ f y, isFanoutPipeMainPair B₁ B₃ = false) →
      xs.Nodup → PipePairsAdjacent (xs.flatMap f)
  | [], _, _, _ => fun _ _ _ _ _ h1 => by cases h1
  | x :: xs, hf, hcross, hnd => by
    simp only [List.nodup_cons] at hnd; rw [List.flatMap_cons]
    refine pipePairsAdjacent_append_panic (hf x List.mem_cons_self)
      (pipePairsAdjacent_flatMap_panic f xs (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun a ha b hb => hcross a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hnd.2) ?_
    intro B₁ hB₁ B₃ hB₃; obtain ⟨y, hy, hB₃y⟩ := List.mem_flatMap.mp hB₃
    exact hcross x List.mem_cons_self y (List.mem_cons_of_mem x hy) (fun h => hnd.1 (h ▸ hy)) B₁ hB₁ B₃ hB₃y

include himp_uniq htp_nodup hsig in
theorem gInstSigPanic_pipePairsAdjacent_fanout
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hadj : PipePairsAdjacent Ω.abs)
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id) :
    PipePairsAdjacent Ω'.abs := by
  obtain ⟨hfr, _⟩ := gInstSigPanic_absIds_mem_and_nodup_fanout himp_uniq htp_nodup hsig hreg_disj
  cases hsig
  next _ _ _ _ _ _ _ _ _ _ hnodupRegs _ _ _ _ _ _ _ _ _ _ _ _ hnewAbs hΩ' _ _ _ _ =>
    have hadj_new : PipePairsAdjacent newAbs := by
      have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
      rw [hnewAbs, buildCallAbsList]
      refine pipePairsAdjacent_flatMap_panic _ _ (fun r _ => ?_) (fun r₁ _ r₂ _ hne B₁ h1 B₃ h3 => ?_) hnd_all
      · split
        · intro i j hij _ _ h1 h3; rcases i with _ | i <;> rcases j with _ | j <;> simp at h1 h3 <;> omega
        · intro i j hij _ _ h1 h3; rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at h1 h3 <;> omega
      · split at h1 <;> split at h3 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h3
        · subst h1 h3; simp [isFanoutPipeMainPair]
        · subst h1; simp [isFanoutPipeMainPair]
        · subst h3; rcases h1 with rfl | rfl <;> simp [isFanoutPipeMainPair, beq_iff_eq, hne]
        · rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp [isFanoutPipeMainPair, beq_iff_eq, hne]
    rw [hΩ']; refine pipePairsAdjacent_append_panic hadj hadj_new fun B₁ hB₁ B₃ hB₃ => ?_
    dsimp only [isFanoutPipeMainPair]
    cases hedge : B₁.edgeOutIds.contains B₃.absId
    · simp
    · exact False.elim (hfreshEdges B₁ hB₁ B₃.absId
        (List.mem_append_right _ (List.mem_of_elem_eq_true hedge)) (hfr B₃ hB₃))

include himp_uniq htp_nodup hsig in
theorem gInstSigPanic_fanoutStmtInv (hinv : FanoutStmtInv tps θ Ω)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id) :
    FanoutStmtInv tps θ Ω' :=
  ⟨gInstSigPanic_erasedAbsEmptyVals_fanout hsig hinv.1 hp_exp,
   gInstSigPanic_pipePairsAdjacent_fanout himp_uniq htp_nodup hsig hreg_disj hinv.2.1 hfreshEdges,
   gInstSigPanic_uniqueAbsAt_fanout himp_uniq htp_nodup hsig hreg_disj hinv.2.2⟩
end StmtInvHelpers

/-! ## Section 3: `GInstSigPanic → InstSigPanic / InstSigDagPanic` Fan-Out Lowering -/

theorem instSigPanic_mk_liftNoPureShr {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar}
    {paramTys : List LLBCSharp.Ty} {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty}
    {A_in : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {absIds : List LLBCSharp.AbsId}
    (hlen : absIds.length = regions.length) (hnodupAbs : absIds.Nodup)
    (hfreshAbs : ∀ id ∈ absIds, Ω.FreshAbsId id)
    (htyped : LLBCSharp.WellTypedArgs Ω regions argVals paramTys)
    (hin : ∀ ρ ∈ regions, LLBCSharp.ProjInputs Ω ρ argVals paramTys (A_in ρ).1 (A_in ρ).2)
    (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
      ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
    (hprojPart : LLBCSharp.InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = true)
    (hnested : LLBCSharp.nestedInnerRegionsOf regions paramTys retTy = [])
    (hself : LLBCSharp.hasSelfNestedMutTys paramTys retTy = false)
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hparamShape : paramTys.all LLBCSharp.Ty.staticShapeOk = true)
    (hretShape : retTy.staticShapeOk = true)
    (noPureShr b : Bool) :
    LLBCSharp.InstSigPanic Ω regions paramTys argVals retTy
      (((absIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := (A_in ρ).1,
           projs := (A_in ρ).2, noPureShr := noPureShr } : LLBCSharp.RegionAbs))).map
        (fun A : LLBCSharp.RegionAbs =>
          if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)) := by
  have hmk := LLBCSharp.InstSigPanic.mk hlen hnodupAbs hfreshAbs htyped hin hshrValid
    hprojPart hnested hself (b || noPureShr) hnoStaticReg hparamShape hretShape
  cases b with
  | false => simpa [Function.comp_def] using hmk
  | true =>
    rw [List.map_map]
    have hcongr : List.map ((fun A : LLBCSharp.RegionAbs =>
          if true && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) ∘
        (fun (id, ρ) =>
          ({ absId := id, regions := [ρ], vals := (A_in ρ).1,
             projs := (A_in ρ).2, noPureShr := noPureShr } : LLBCSharp.RegionAbs))) (absIds.zip regions) =
        (absIds.zip regions).map (fun (id, ρ) =>
          ({ absId := id, regions := [ρ], vals := (A_in ρ).1,
             projs := (A_in ρ).2, noPureShr := true } : LLBCSharp.RegionAbs)) := by
      refine List.map_congr_left fun ⟨id, ρ⟩ hp => ?_
      have hρ := snd_mem_of_mem_zip hp
      have hne : LLBCSharp.staticRegion ≠ ρ := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg; cases hnoStaticReg
      simp [hne]
    rw [hcongr]; simpa using hmk

theorem instSigDagPanic_liftNoPureShr {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar}
    {paramTys : List LLBCSharp.Ty} {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty}
    {outlives : List (LLBC.RegionVar × LLBC.RegionVar)} {As : List LLBCSharp.RegionAbs}
    (b : Bool)
    (hdag : LLBCSharp.InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    LLBCSharp.InstSigDagPanic Ω regions paramTys argVals retTy outlives
      (As.map (fun A =>
        if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)) := by
  cases hdag with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 pCT olET nps hns hps hrs =>
    rw [buildDagAbsList_map_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ hns]
    exact LLBCSharp.InstSigDagPanic.mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      pCT olET (b || nps) hns hps hrs

section CallPanicFanout
variable {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
  (hval : ValidTySubstMulti tps fnRegs θ)
  (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
  (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
  (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
  (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
  (htp_nodup : (tps.map TyParamDecl.id).Nodup)
  (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
  (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
  {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
  {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState}
  (hsig : GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω')
  (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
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
    SubstGInstSigFanout.tvarSymProjOk tps θ τ = true)
  (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
  (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
    ExplicitRegScoped tps θ ρ)
  (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
    r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
  (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
    ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
    ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
      LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
        some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
  (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
    τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
    (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
    (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
    (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
  (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
  (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
    noNestBeforeDirDagList c
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true)

include hval himp himp_none himp_uniq htp_uniq htp_nodup htvar_ns htvar_deep hsig her huniq
  hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd in
theorem substGInstSigPanicFanout_liftNoPureShr (b : Bool) :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let baseAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let newAbs_c := baseAbs_c.map (fun A =>
      if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    let argVals_c := argVals.map (substGValWith false (fun _ => 0) θ)
    (if LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = [] then
      LLBCSharp.InstSigPanic (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c newAbs_c
     else
      LLBCSharp.InstSigDagPanic (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c [] newAbs_c) ∧
    substGStateFanout tps θ Ω' = (substGStateFanout tps θ Ω).pushAbsList baseAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = (b || !(sig.pureShrOk && !sig.emitBack)) ∧
      A.childOutTys = [] ∧ A.isStatic = false) := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped
      hin hshrValid hprojPart hself hws2 hord hnewAbs hΩ'
      hnoStaticReg hnoImpStatic hparamShape hretShape =>
    rw [← hparamTys] at hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hnbd ⊢
    rw [← hretTy] at hr_sh hr_exp hr_regs htvar_er hnbd ⊢
    subst hΩ' hnewAbs
    intro regions_c paramTys_c retTy_c baseAbs_c newAbs_c argVals_c
    let regions := sig.regions.map regMap
    let allRegs := regions ++ implicitRegsGen tps
    let noPureShr := !(sig.pureShrOk && !sig.emitBack)
    let callAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => []) noPureShr
    let Ωc := substGStateFanout tps θ Ω
    have hself_c := hasSelfNestedMutTys_of_gen hval himp himp_none himp_uniq htp_uniq
      hp_sh hr_sh hp_exp hr_exp hself
    have hself_p : ∀ τ_c ∈ paramTys_c, τ_c.hasSelfNestedMut = false := by
      intro τ_c hτ_c
      have hs := hself_c
      dsimp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut] at hs
      rw [Bool.or_eq_false_iff, List.any_eq_false] at hs
      exact Bool.eq_false_iff.mpr (hs.1 ("", τ_c) (List.mem_map.mpr ⟨τ_c, hτ_c, rfl⟩))
    have hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r :=
      fun r hr => scopedReg_of_mem_allRegs hreg_disj hr
    let pre := fun c : LLBC.RegionVar => allRegs.find? (fun r => (mapRegion tps θ r).contains c)
    have hex_of : ∀ c : LLBC.RegionVar, ∃ p : List LLBCSharp.Val × List LLBCSharp.Val,
        ∀ r, pre c = some r →
          LLBCSharp.ProjInputsDag Ωc c argVals_c paramTys_c p.1 p.2
            ((A_in_projs r).filterMap (substGAbsProjAt? tps θ c))
            ((P_in r).filterMap (substGAbsProjAt? tps θ c)) ∧
          (noNestBeforeDirDagList c paramTys_c = true →
            p.1 ++ p.2 = (A_in_vals r).map (substGValWith false (fun _ => 0) θ)) := by
      intro c; cases hpre : pre c with
      | none => exact ⟨([], []), fun _ h => by cases h⟩
      | some r =>
        have hr_mem := List.mem_of_find?_eq_some hpre
        have hc_mem := List.contains_iff_mem.mp (List.find?_some (p := fun r => (mapRegion tps θ r).contains c) hpre)
        obtain ⟨hpi⟩ := hin r hr_mem
        obtain ⟨dirs, nests, hpd, heq⟩ := projInputsGen_substDagFanout hval himp himp_none himp_uniq
          htp_uniq huniq her (hall_sc r hr_mem) hc_mem hpi htyped hp_nt hp_sh hp_exp hp_tv
        exact ⟨(dirs, nests), fun _ hr' => by cases Option.some.inj hr'; exact ⟨hpd, heq⟩⟩
    let A_in_dir := fun c => (Classical.choose (hex_of c)).1
    let A_in_nest := fun c => (Classical.choose (hex_of c)).2
    let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
      (A_in_dir c ++ A_in_nest c,
        match pre c with | some r => (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) | none => [])
    let P_in_c : LLBC.RegionVar → List LLBCSharp.AbsProj := fun c =>
      match pre c with | some r => (P_in r).filterMap (substGAbsProjAt? tps θ c) | none => []
    have hp_sh_c : ∀ τ_c ∈ paramTys_c, τ_c.nestedMutShapeOk = true := by
      intro τ_c hτ_c; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
      exact substGTySym_nestedMutShapeOk_multi hval τ (hp_sh τ hτ)
    have hnbd_all : ∀ c ∈ regions_c, noNestBeforeDirDagList c paramTys_c = true := by
      intro c hc
      by_cases hcn : c ∈ LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c
      · exact hnbd c hcn
      · have his_f : LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
          cases hb : LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c
          · rfl
          · exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hcn
        dsimp only [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag] at his_f
        rw [List.flatMap_map] at his_f; dsimp only at his_f
        have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegionsDag c)) ++
            retTy_c.collectNestedOuterRegionsDag c).eraseDups = [] := by
          cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegionsDag c)) ++
              retTy_c.collectNestedOuterRegionsDag c).eraseDups
          · rfl
          · rw [he] at his_f; cases his_f
        have happ := List.append_eq_nil_iff.mp (list_eraseDups_eq_nil_iff he_nil)
        exact collectNestedOuterRegionsDag_nil_imp_noNestBeforeDirDagList c
          (fun τ_c hτ_c => List.flatMap_eq_nil_iff.mp happ.1 τ_c hτ_c) hp_sh_c hself_p
    have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
        (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) := by
      intro r hr c hc
      have hpre := preimage_some_of_mem_multi hval himp_uniq htp_uniq hall_sc hr hc
      have hpre' : pre c = some r := hpre
      have hspec := (Classical.choose_spec (hex_of c)) r hpre
      have hvals := hspec.2 (hnbd_all c (List.mem_flatMap.mpr ⟨r, hr, mem_mapRegionDedup_iff.mpr hc⟩))
      refine ⟨by dsimp only [A_in_c, A_in_dir, A_in_nest]; simpa [substGVal] using hvals,
        by dsimp only [A_in_c]; rw [hpre']⟩
    have hP_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        P_in_c c = (P_in r).filterMap (substGAbsProjAt? tps θ c) := fun r hr c hc => by
      have hpre' : pre c = some r := preimage_some_of_mem_multi hval himp_uniq htp_uniq hall_sc hr hc
      dsimp only [P_in_c]; rw [hpre']
    have hin_dag : ∀ c ∈ regions_c,
        LLBCSharp.ProjInputsDag Ωc c argVals_c paramTys_c (A_in_dir c) (A_in_nest c) (A_in_c c).2 (P_in_c c) := by
      intro c hc; obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc
      have hpre := preimage_some_of_mem_multi hval himp_uniq htp_uniq hall_sc hr (mem_mapRegionDedup_iff.mp hcr)
      have hpre' : pre c = some r := hpre
      have hm : (match pre c with | some r => (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) | none => []) =
          (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) := by rw [hpre']
      have hp : (match pre c with | some r => (P_in r).filterMap (substGAbsProjAt? tps θ c) | none => []) =
          (P_in r).filterMap (substGAbsProjAt? tps θ c) := by rw [hpre']
      dsimp only [A_in_c, P_in_c, A_in_dir, A_in_nest]; rw [hm, hp]
      exact ((Classical.choose_spec (hex_of c)) r hpre).1
    have hin_sc : ∀ r ∈ allRegs, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A_in_projs r →
        τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') ∧
        (∀ r' ∈ R, ScopedReg tps θ r') ∧ (∀ r' ∈ R, r' = r) ∧ τ.containsRegion tps r = true := by
      intro r hr σ τ R hm; obtain ⟨hpi⟩ := hin r hr
      exact projInputsGen_projBorrows_scoped_multi (hall_sc r hr) hpi hp_sh hp_exp
        (fun τ' hτ' r' hr' => (hp_regs τ' hτ' r' hr').elim
          (fun heq => heq ▸ scopedReg_staticRegion_multi hval hnoImpStatic) (hall_sc r')) σ τ R hm
    have hpart_c := projPartitionOkGen_substFanout hval himp himp_none himp_uniq htp_uniq
      hin_sc habs_sc (fun c => (A_in_c c).2)
      (fun r hr c hc => (hA_in r hr c (mem_mapRegionDedup_iff.mp hc)).2) hprojPart
    have hws_outer := ws2_outer_facts_multi hval himp himp_none himp_uniq htp_uniq hreg_disj hp_sh hr_sh hp_exp hr_exp hws2
    have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
    have hnd_reg_c := flatMap_mapRegionDedup_nodup_multi hval himp_uniq htp_uniq hnd_all hall_sc
    have hnoStaticReg_c := flatMap_mapRegionDedup_containsStatic_false hval hnoStaticReg.2 hnoImpStatic
    have hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true := List.all_eq_true.mp hparamShape
    have hp_shape_c : paramTys_c.all LLBCSharp.Ty.staticShapeOk = true := List.all_eq_true.mpr fun _ hτ_c => by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c; exact substGTySym_staticShapeOk_multi hval (hp_st τ hτ)
    have hr_shape_c : retTy_c.staticShapeOk = true := substGTySym_staticShapeOk_multi hval hretShape
    let staticId := Ω.freshStaticId (absIds ++ pipeIds ++ mainImpIds)
    have hpush_raw := gInstSig_substGStateFanout_pushAbsList (θ := θ) (staticId := staticId)
      hfreshEdges paramTys retTy A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => []) noPureShr
      hlenAbs hlenImp hnd_all hlenPipe hfreshAbs (Ω.freshStaticId_spec (absIds ++ pipeIds ++ mainImpIds)).2
      (fun r hr hne ρ hρ => List.mem_append_left _ (hws_outer.2.1 r hr hne ρ hρ).1)
    have hpush : substGStateFanout tps θ (Ω.pushAbsList callAbs) = Ωc.pushAbsList baseAbs_c := by
      have hmk_nil : mkStaticOutGAbs staticId [] = [] := rfl
      simpa only [hmk_nil, List.append_nil] using hpush_raw
    have hA_in_imp : ∀ r ∈ implicitRegsGen tps, A_in_vals r = [] := fun r hr => by
      obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hr; obtain ⟨hpi⟩ := hin r (List.mem_append_right _ hr)
      exact projInputsGen_implicit_vals_nil (fun hx => hx.1 tp htp himp_r) hpi hp_exp
    have hA_in_exp : ∀ r ∈ regions, (A_in_projs r).filterMap (substGAbsProjDedup? tps θ) =
        (A_in_projs r).filterMap (substGAbsProjAt? tps θ r) := fun r hr => by
      obtain ⟨hpi⟩ := hin r (List.mem_append_left _ hr)
      exact (projInputsGen_projs_subst_eq_at hval himp himp_none himp_uniq (hreg_disj r hr) hpi hp_sh hp_exp).1
    have hP_in_exp : ∀ r ∈ regions, (P_in r).filterMap (substGAbsProjDedup? tps θ) =
        (P_in r).filterMap (substGAbsProjAt? tps θ r) := fun r hr => by
      obtain ⟨hpi⟩ := hin r (List.mem_append_left _ hr)
      exact (projInputsGen_projs_subst_eq_at hval himp himp_none himp_uniq (hreg_disj r hr) hpi hp_sh hp_exp).2
    have hdag_res := buildCallAbsList_substGAbsListFanout_dag hval himp_uniq htp_uniq hreg_disj
      hnodupRegs htp_nodup hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs noPureShr
      (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
      (A_in_c := A_in_c) (A_out_c := fun _ => ([], [])) (P_in_c := P_in_c) (P_out_c := fun _ => [])
      hA_in_imp (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) hA_in hA_in_exp hP_in hP_in_exp
      (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ _ _ => rfl) hws_outer.1 hws_outer.2.1 hws_outer.2.2
    dsimp only at hdag_res
    have hnoPure_call := mem_substGAbsListFanout_noPureShr_childOutTys false (fun _ => 0) tps θ callAbs noPureShr
      (fun B hB => (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => []) noPureShr
        hlenAbs hlenImp hnd_all hlenPipe B hB).2)
    have hnoPure : ∀ A ∈ newAbs_c,
        A.noPureShr = (b || noPureShr) ∧ A.childOutTys = [] ∧ A.isStatic = false := by
      intro A hA
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      have h0 := hnoPure_call A₀ hA₀
      have hA₀' : A₀ ∈ substGAbsListFanout false (fun _ => 0) tps θ callAbs := hA₀
      rw [hdag_res.2.2.2.2.2] at hA₀'
      obtain ⟨ρ, hρ, hregs_eq⟩ := mem_buildDagAbsList_regions hA₀'
      have hne : ρ ≠ LLBCSharp.staticRegion := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg_c; cases hnoStaticReg_c
      have hnot_cont : A₀.regions.contains LLBCSharp.staticRegion = false := by
        rw [hregs_eq]; simp [hne.symm]
      have hnot_st : A₀.isStatic = false := by
        dsimp only [LLBCSharp.RegionAbs.isStatic]; rw [hregs_eq]; simp [hne]
      cases b with
      | false => simpa using ⟨h0.1, h0.2, hnot_st⟩
      | true =>
        simp only [hnot_cont, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.true_or]
        exact ⟨trivial, h0.2, hnot_st⟩
    refine ⟨?_, hpush, hnoPure⟩
    have hshr := shrValid_substFanout her huniq hshrValid
    have hwt_dag := wellTypedArgsDag_mono_regions
      (fun _ h => mem_flatMap_mapRegionDedup_iff.mpr h)
      (wellTypedArgsGen_substDagFanout hval himp himp_none himp_uniq her huniq
        htyped hp_sh hp_nt hp_exp hp_tv)
    by_cases hni : LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = []
    · simp only [hni, ↓reduceIte]
      have hflat_res := buildCallAbsList_substGAbsListFanout_flat hval himp_uniq htp_uniq hreg_disj
        hnodupRegs htp_nodup hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs noPureShr
        (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
        (A_in_c := A_in_c) (A_out_c := fun _ => ([], [])) (P_in_c := P_in_c) (P_out_c := fun _ => [])
        hA_in_imp (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
        hA_in hA_in_exp hP_in hP_in_exp
        (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        hws_outer.1 hws_outer.2.1 hws_outer.2.2 hni
      dsimp only at hflat_res
      dsimp only [newAbs_c, baseAbs_c]; rw [hflat_res.2.2.2]; simp only [List.append_nil]
      have hcol_nil := nestedInnerRegionsDagOf_nil_imp_collectOuter_nil hni
      have hp_shape_fn := List.all_eq_true.mp hp_shape_c
      have hp_regs_c : ∀ τ_c ∈ paramTys_c, ∀ c', τ_c.containsRegion c' = true →
          c' = LLBCSharp.staticRegion ∨ c' ∈ regions_c := fun τ_c hτ_c c' hc' => by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
        exact (substGTySym_containsRegion_in_regions_c hval himp himp_none himp_uniq hnoImpStatic
          (hp_sh τ hτ) (hp_exp τ hτ) (hp_regs τ hτ) c' hc').imp_right mem_flatMap_mapRegionDedup_iff.mpr
      have hp_allregs_c : ∀ τ_c ∈ paramTys_c, ∀ c' ∈ τ_c.allRegions,
          c' = LLBCSharp.staticRegion ∨ c' ∈ regions_c := fun τ_c hτ_c c' hc' =>
        hp_regs_c τ_c hτ_c c' ((containsRegion_llbc_iff_mem_allRegions τ_c c').mpr hc')
      have hin_flat : ∀ c ∈ regions_c,
          LLBCSharp.ProjInputs Ωc c argVals_c paramTys_c (A_in_c c).1 (A_in_c c).2 := fun c hc => by
        have hpr := projInputsDag_to_projInputs (hin_dag c hc) hp_shape_fn hp_regs_c
          (fun τ_c hτ_c c' hc' => (hcol_nil c' hc').1 τ_c hτ_c)
        change LLBCSharp.ProjInputs Ωc c argVals_c paramTys_c (A_in_dir c ++ A_in_nest c) (A_in_c c).2
        rw [hpr.2.1, List.append_nil]; exact hpr.1
      exact instSigPanic_mk_liftNoPureShr hflat_res.1 hflat_res.2.1
        (fun id hid => by
          obtain ⟨aid, haid, idx, rfl⟩ := hflat_res.2.2.1 id hid
          exact substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ (hfreshAbs aid haid) idx)
        (wellTypedArgsDag_to_wellTypedArgs hwt_dag hp_shape_fn hp_allregs_c
          (fun τ_c hτ_c c hc => (hcol_nil c hc).1 τ_c hτ_c))
        hin_flat hshr hpart_c (nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil hni)
        hself_c hnoStaticReg_c hp_shape_c hr_shape_c noPureShr b
    · have hni_f : (LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = []) ↔ False :=
        iff_false_intro hni
      simp only [hni_f, ↓reduceIte]
      dsimp only [newAbs_c, baseAbs_c]; rw [hdag_res.2.2.2.2.2]; simp only [List.append_nil]
      exact instSigDagPanic_liftNoPureShr b
        (LLBCSharp.InstSigDagPanic.mk (A_in := A_in_c) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
          (P_in := P_in_c) (fun h => hni h.1) hself_c hnd_reg_c
          hdag_res.2.1 hdag_res.2.2.1 hdag_res.2.2.2.1
          (fun id hid => by
            obtain ⟨aid, haid, idx, rfl⟩ := hdag_res.2.2.2.2.1 id hid
            exact substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ (hfreshAbs aid haid) idx)
          hwt_dag hin_dag (fun _ _ => rfl) hshr hpart_c
          (wellShapedDagSig_subst_multi hval himp himp_none himp_uniq htp_uniq htvar_ns htvar_deep
            hnoImpStatic hreg_disj hp_sh hp_deep hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs
            htvar_er hself hws2)
          (nestedArgMutOrderOkDag_mono_regions (fun _ h => mem_flatMap_mapRegionDedup_iff.mp h)
            (nestedArgMutOrderOkDag_subst_multi hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj
              htyped hp_exp hp_regs hord))
          (fun _ => []) (fun _ _ => []) noPureShr hnoStaticReg_c hp_shape_c hr_shape_c)

include hval himp himp_none himp_uniq htp_uniq htp_nodup htvar_ns htvar_deep hsig her huniq
  hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd in
theorem substGInstSigPanicFanout :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let newAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let argVals_c := argVals.map (substGValWith false (fun _ => 0) θ)
    (if LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = [] then
      LLBCSharp.InstSigPanic (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c newAbs_c
     else
      LLBCSharp.InstSigDagPanic (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c [] newAbs_c) ∧
    substGStateFanout tps θ Ω' = (substGStateFanout tps θ Ω).pushAbsList newAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = !(sig.pureShrOk && !sig.emitBack) ∧ A.childOutTys = [] ∧ A.isStatic = false) := by
  simpa using substGInstSigPanicFanout_liftNoPureShr hval himp himp_none himp_uniq htp_uniq
    htp_nodup htvar_ns htvar_deep hsig her huniq hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs
    hp_tv hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd false
end CallPanicFanout

/-! ## Section 4: `FinalSymGenPanic → FinalSymDagPanic / FinalSymPanic` Fan-Out Lowering -/

private theorem buildDagAbsList_nil_flat
    (regions absIds : List LLBC.RegionVar) (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (pipeVals : LLBC.RegionVar → List LLBCSharp.Val)
    (pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (mainVals : LLBC.RegionVar → List LLBCSharp.Val)
    (mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (noPureShr : Bool) (hlen : absIds.length = regions.length) (hnd : regions.Nodup) :
    LLBCSharp.buildDagAbsList regions [] absIds [] outerOf []
      pipeVals pipeProjs mainVals mainProjs (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr =
      (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          noPureShr := noPureShr }) := by
  induction regions generalizing absIds with
  | nil => cases absIds with | nil => rfl | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.nodup_cons] at hnd
      have hhead : (LLBCSharp.lookupDagAbsId? ((a, r) :: as.zip rs) r).getD 0 = a := by
        simp [LLBCSharp.lookupDagAbsId?]
      have hne_list : ∀ ρ ∈ rs,
          LLBCSharp.lookupDagAbsId? ((a, r) :: as.zip rs) ρ =
            LLBCSharp.lookupDagAbsId? (as.zip rs) ρ := fun ρ hρ => by
        simp [LLBCSharp.lookupDagAbsId?, show r ≠ ρ from fun hEq => hnd.1 (hEq ▸ hρ)]
      have hih := ih as hlen hnd.2
      dsimp only [LLBCSharp.buildDagAbsList] at hih ⊢
      rw [List.flatMap_cons, List.zip_cons_cons, List.map_cons]
      have hw0 : ∀ xs ρ, LLBCSharp.outlivesChildrenFor xs [] outerOf [] ρ = [] := fun _ _ => rfl
      have hff : ∀ (xs : List LLBC.RegionVar), xs.filter (fun _ => false) = [] :=
        fun xs => List.filter_eq_nil_iff.mpr (fun _ _ h => Bool.noConfusion h)
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, hhead, hw0,
        List.filter_nil, hff, List.filterMap_nil, List.nil_append,
        List.singleton_append, List.cons.injEq]
      refine ⟨trivial, ?_⟩
      rw [← hih]
      refine SubstGInstSigFanout.flatMap_congr_mem _ _ rs fun ρ hρ => ?_
      simp [hne_list ρ hρ, hw0, hff]

section FinalPanicFanout
variable (gfd : GFunDecl) (θ : TySubst) {absIds : List LLBCSharp.AbsId}
  {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
  {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState}
  (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
  (hlenAbs : absIds.length = gfd.regions.length)
  (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
  (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ) (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
  (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
  (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
  (hparamTvars : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarIn gfd.tyParams p.2 = true)
  (hretTvars : SubstInitFinalDagFanout.tvarIn gfd.tyParams gfd.retTy = true)
  (hparamExp : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.explicitRegsIn gfd.regions p.2 = true)
  (hretExp : SubstInitFinalDagFanout.explicitRegsIn gfd.regions gfd.retTy = true)
  (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams p.2 = true)
  (hretDag : SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
  (hparamAdt : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams p.2 = true)
  (hretAdt : SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
  (hexpNoNest : SubstInitFinalDagFanout.explicitNotNestedInMut gfd = true) (hout : gfd.outlives = [])
  (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
    ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)

include hfin hlenAbs hnodupRegs hval hnd_id hnone himp_complete hparamTvars hretTvars
  hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut in
theorem substFinalSymPanicFanout_dag
    (hpipeImp₀ : ∀ A ∈ Ω₀.abs, (∃ r ∈ gfd.implicitRegions.map Prod.snd, A.regions = [r]) → A.isImplicit = true)
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hparamShape : (gfd.params.map Prod.snd).all (GTy.staticShapeOkOf gfd.tyParams) = true)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl; ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (himpLinksValid : ∀ p ∈ gfd.implicitRegions, ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      gfd.outerRegionsOfImplicit p.2 ≠ [] → ∀ l ∈ finalPanicImpLinksOf hfin p.2,
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
         (SubstInitFinalDagFanout.gLinkLLBCTy? θ c l).isSome = true) ∧
        (match l with | .symProj _ τ => (substGTySym θ τ).containsRegion c = true | .mutLoan _ _ => True))
    (hbig_noMut : ∀ p ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ finalPanicImpLinksOf hfin p.2, match l with | .mutLoan _ _ => False | .symProj _ _ => True)
    (hremMatch : ∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor c =
        ((SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ (finalPanicImpLinksOf hfin) c).filterMap
          (LLBCSharp.InternalLink.dataTy c)))
    (Ω'_c : LLBCSharp.State := LeanDev.LLBCSharp.Generic.taintAllNoPureShr
      ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
      (substGStateFanout gfd.tyParams θ Ω')) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
    LLBCSharp.FinalSymDagPanic fd (fanoutDagAbsIds gfd θ absIds (finalPanicMainImpIdsOf hfin))
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext)
      (LeanDev.LLBCSharp.Generic.taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)) Ω'_c
      (LeanDev.LLBCSharp.Generic.taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₁)) := by
  intro fd b
  rw [← substInitFinalDagFanout_taintAllNoPureShr_eq b (substGStateFanout gfd.tyParams θ Ω₀),
      ← substInitFinalDagFanout_taintAllNoPureShr_eq b (substGStateFanout gfd.tyParams θ Ω₁)]
  cases hfin with
  | @mk pipeIds mainImpIds impLinks A_sig hlenPipe hlenImp hnodupAll
      hpipe₀ hlinksOrder houter_links hA_sig hΩ₁ _ hnoStaticReg hnoImpStatic hretShape =>
  change LLBCSharp.FinalSymDagPanic fd (fanoutDagAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne
    (show ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧ fd.outlives = []) from hdag) hwsDag
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hnest_eq := dagNestedInner_substGFunDecl_eq_multi hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hlenPipe' := fanoutDagPipeIds_length gfd θ hval hnd_id hnodupRegs hnone himp_complete hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hlenPipe
  have hnodupAll' := fanoutDagAllAbsIds_nodup gfd θ hlenPipe hlenImp hnodupAll
  have hpipe₀_c : ∀ p ∈ (fanoutDagPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (SubstInitFinalDagFanout.taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs,
        A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans = lowerFanoutDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro ⟨id_p, c⟩ hp; rw [hnest_eq] at hp
    obtain ⟨pid, tp, r_tp, idx, hmem_zip, hzip_c, rfl, hne_list⟩ :=
      mem_fanoutDagPipeIds_zip_nested_inv pipeIds gfd.implicitRegions hlenPipe hp
    have himp_mem := (List.of_mem_zip hmem_zip).2
    have htp := mem_implicitRegions_iff.mp himp_mem
    have hp_zip_snd : (pid, r_tp) ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
      have hzm : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
          (pid, (tp, r_tp)) ∈ xs.zip ys → (pid, r_tp) ∈ xs.zip (ys.map Prod.snd) := by
        intro xs ys h; induction xs generalizing ys with
        | nil => cases h
        | cons x xs ih =>
          cases ys with | nil => cases h | cons y ys =>
            exact (List.mem_cons.mp h).elim (fun h1 => by cases h1; exact List.mem_cons_self)
              (fun h' => List.mem_cons_of_mem _ (ih h'))
      exact hzm hmem_zip
    obtain ⟨A, hA_mem, hAid, hAregs, hAprojs⟩ := hpipe₀ (pid, r_tp) hp_zip_snd hne_list
    have hA_imp : A.isImplicit = true := hpipeImp₀ A hA_mem ⟨r_tp, List.mem_map_of_mem himp_mem, hAregs⟩
    have hc_mem : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
      have hmf : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
        intro zs m hm; induction zs generalizing m with
        | nil => cases hm
        | cons z zs ihz =>
          exact (List.mem_cons.mp hm).elim (fun h1 => by cases h1; exact List.mem_cons_self)
            (fun hm' => List.mem_cons_of_mem _ (ihz hm'))
      exact List.mem_eraseDups.mp (hmf hzip_c)
    have hmap_rt := mapRegion_implicit hnodupRegs hnone θ htp.1 htp.2.2
    have hun := unmapRegion_implicit_eq hval hnd_id htp.1 htp.2.1 htp.2.2 hc_mem
    have hfanned : A.isFannedOut = true := by simp [GRegionAbs.isFannedOut, hA_imp, hAregs]
    have her : A.isErased gfd.tyParams θ = false := by
      have hne_all : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.isEmpty = false := by
        cases hall : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions with
        | nil => rw [hall] at hc_mem; cases hc_mem | cons _ _ => rfl
      simp [GRegionAbs.isErased, hAregs, hmap_rt, hne_all]
    let metaList := mkFanoutMeta gfd.tyParams θ Ω₀.abs
    let A_c := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList A idx [c] (some c)
    have hfr_eq : A.fanoutRegions gfd.tyParams θ = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
      simp only [GRegionAbs.fanoutRegions, hAregs, List.flatMap_singleton, mapRegionDedup, hmap_rt]
      exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
    have hAc_sub : A_c ∈ substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList A := by
      dsimp only [substGRegionAbsFanout?]; rw [her, hfanned, hfr_eq]
      exact List.mem_map.mpr ⟨(c, idx), hzip_c, rfl⟩
    have hAc_fan : A_c ∈ (substGStateFanout gfd.tyParams θ Ω₀).abs := by
      dsimp only [substGStateFanout, substGStateFanoutWith]; rw [mem_substGAbsListFanout_iff]; exact ⟨A, hA_mem, hAc_sub⟩
    have hAc_props : A_c.absId = fanoutAbsId pid idx ∧ A_c.regions = [c] ∧
        A_c.projs.filter LLBCSharp.AbsProj.isPendingProjLoans = lowerFanoutDagPipeMap gfd.tyParams θ P_ext c := by
      refine ⟨by simp [A_c, substGRegionAbsOne, hAid], rfl, ?_⟩
      dsimp only [A_c, substGRegionAbsOne, fanoutMappedProjs]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [filter_isPendingProjLoans_filterMap_substGAbsProjAt?, hAprojs]; simp [lowerFanoutDagPipeMap, hun]
    cases hb : b
    · rw [SubstInitFinalDagFanout.taintAllNoPureShr_false]; exact ⟨A_c, hAc_fan, hAc_props⟩
    · refine ⟨{ A_c with noPureShr := true }, ?_, hAc_props⟩
      rw [SubstInitFinalDagFanout.taintAllNoPureShr_abs]; simp only [↓reduceIte, List.mem_map]
      have hc_not_st : A_c.regions.contains LLBCSharp.staticRegion = false := by
        change [c].contains LLBCSharp.staticRegion = false; rw [Bool.eq_false_iff]; intro hm
        have hst : LLBCSharp.staticRegion = c := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
        rw [← hst] at hc_mem
        exact Bool.noConfusion ((SubstInitFinalDagFanout.mem_allRegions_iff_containsRegion.mp hc_mem).symm.trans
          (hval.not_containsStatic htp.1))
      exact ⟨A_c, hAc_fan, by rw [hc_not_st]; simp⟩
  have hnested_unfold : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∃ tp r_tp, (tp, r_tp) ∈ gfd.implicitRegions ∧ tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧
        tp.implicitRegion = some r_tp ∧ gfd.outerRegionsOfImplicit r_tp ≠ [] ∧
        ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
    intro ρ hρ; rw [hnest_eq, List.mem_flatMap] at hρ
    rcases hρ with ⟨⟨tp, r_tp⟩, hm, hsub⟩
    have htp := mem_implicitRegions_iff.mp hm
    cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hsub
      exact ⟨tp, r_tp, hm, htp.1, htp.2.1, htp.2.2, fun h0 => by simp [h0] at he,
        List.mem_eraseDups.mp hsub⟩
    · simp [he] at hsub
  have hlinksValid : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∀ l ∈ lowerPipeLinks gfd.tyParams θ impLinks ρ,
        fd.hasNonStaticMutSignature = true ∨ (l.dataTy ρ).isSome = true := by
    intro ρ hρ l hl
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, hne, hmem_ρ⟩ := hnested_unfold ρ hρ
    simp only [lowerPipeLinks, unmapRegion_implicit_eq hval hnd_id htp hnb hreg hmem_ρ, List.mem_map] at hl
    rcases hl with ⟨gl, hgl, rfl⟩
    exact ((himpLinksValid (tp, r_tp) hm ρ hmem_ρ hne gl hgl).1).imp_right
      dataTy_substGInternalLink_isSome_of_gLinkLLBCTy?
  have hlinkTys : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ((lowerPipeLinks gfd.tyParams θ impLinks ρ).filterMap (LLBCSharp.InternalLink.dataTy ρ)) =
        fd.remSlotTysPanicFor ρ := fun c hc => (hremMatch c hc).symm
  have houter_links_c : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag →
      lowerPipeLinks gfd.tyParams θ impLinks ρ = [] := by
    intro ρ hnot; dsimp only [lowerPipeLinks]
    cases hun : unmapRegion gfd.tyParams θ ρ with
    | none => rfl
    | some pair =>
      rcases pair with ⟨tp, r_tp⟩
      obtain ⟨htp, hnb, hreg, hmem_ρ⟩ := unmapRegion_some_mem hun
      have himp := mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩
      by_cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
      · simp [houter_links r_tp (.inr (List.isEmpty_iff.mp he))]
      · exfalso; exact hnot (hnest_eq ▸ List.mem_flatMap.mpr ⟨(tp, r_tp), himp, by simp [he, hmem_ρ]⟩)
  have hlinksOrder_c : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      LLBCSharp.InternalLink.mutBeforeSymProjDag (lowerPipeLinks gfd.tyParams θ impLinks ρ) = true := by
    intro ρ hρ; obtain ⟨tp, r_tp, hm, htp, hnb, hreg, _, hmem_ρ⟩ := hnested_unfold ρ hρ
    simp only [lowerPipeLinks, unmapRegion_implicit_eq hval hnd_id htp hnb hreg hmem_ρ]
    exact mutBeforeSymProjDag_substGInternalLink_multi hval (hlinksOrder (tp, r_tp) hm)
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil_multi hval hnd_id hnone
    himp_complete hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
    hparamDag hretDag hexpNoNest hout htpOut
  have hnil_fl : ∀ {α β : Type _} (l : List α), l.flatMap (fun _ => ([] : List β)) = [] :=
    fun _ => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hparam_tv : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.tvarIn gfd.tyParams τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx
  have hparam_exp : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.explicitRegsIn gfd.regions τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx
  have hparam_adt : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx
  have hA_exp := initExternGenList_explicitProjs hval hnd_id hnodupRegs hnone hext hparam_tv hparam_exp hparam_adt
  obtain ⟨hAe_meta, hPe_meta, hMe_meta⟩ := initExternGenList_regions_meta hext hparam_exp
  have himp_symProj_cr : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      ∀ l ∈ impLinks p.2, match l with
        | .symProj _ τ => (substGTySym θ τ).containsRegion c = true | .mutLoan _ _ => True := by
    intro ⟨tp, r_tp⟩ hm c hc_mem l hl; cases l with
    | mutLoan _ _ => trivial
    | symProj σ τ =>
      by_cases h0 : gfd.outerRegionsOfImplicit r_tp = []
      · rw [houter_links r_tp (.inr h0)] at hl; cases hl
      · exact (himpLinksValid (tp, r_tp) hm c hc_mem h0 (.symProj σ τ) hl).2
  have hA_sig_build := buildGenAbsList_subst_dag_fanout b absIds pipeIds mainImpIds
    A_ext P_ext M_ext impLinks hlenAbs hlenPipe hlenImp hnodupAll hval hnd_id hnodupRegs hnone
    himp_complete hnoStaticReg hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
    hparamDag hretDag hexpNoNest hout htpOut hA_exp hAe_meta hPe_meta hMe_meta houter_links hbig_noMut himp_symProj_cr
  dsimp only at hA_sig_build
  have hΩ₁_eq := substGStateFanoutWith_finalSymState false (fun _ => 0) b gfd θ
    (.bot gfd.retTy) A_sig _ (hA_sig ▸ hA_sig_build)
  change SubstInitFinalDagFanout.taintAllNoPureShr b (substGStateFanout gfd.tyParams θ _) = _ at hΩ₁_eq
  rw [← hΩ₁] at hΩ₁_eq
  have hbot_eq : substGValWith false (fun _ => 0) θ (.bot gfd.retTy) = .bot fd.retTy := rfl
  rw [hΩ₁_eq, hbot_eq]
  have hnoStaticReg' : fd.regions.contains LLBCSharp.staticRegion = false := by
    rw [substGFunDecl_regions]; exact instRegions_not_contains_static θ hnoStaticReg
  have hretShape' : fd.retTy.staticShapeOk = true := substGTySym_staticShapeOk_multi hval hretShape
  have hparamShape' : ∀ p ∈ fd.params, p.2.staticShapeOk = true := fun ⟨_, _⟩ hp => by
    rw [substGFunDecl_params] at hp; obtain ⟨⟨x₀, gτ⟩, hg, heq⟩ := List.mem_map.mp hp; cases heq
    exact substGTySym_staticShapeOk_multi hval
      (List.all_eq_true.mp hparamShape gτ (List.mem_map.mpr ⟨(_, gτ), hg, rfl⟩))
  exact LLBCSharp.FinalSymDagPanic.mk (outlLinks := fun _ => []) hdag hself hlenPipe' hnodupAll'
    hpipe₀_c hlinksValid hlinkTys houter_links_c hlinksOrder_c
    (fun r_long _ r_short hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun r_long _ r_short hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ _ => rfl)
    (fun r_long _ r_short hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ => by dsimp only; rw [hnil_fl]; rfl)
    (fun _ _ => by dsimp only; rw [hnil_fl]; rfl)
    (noMutRemEmpty_panic_of_outlivesChildren_nil hparamShape' hretShape' houtl_nil)
    (by
      dsimp only; simp only [List.flatMap_nil]
      congr 1 <;> (funext ρ; rw [hnil_fl, hnil_fl]; simp only [List.append_nil]))
    hnoStaticReg' hretShape'

include hfin hlenAbs hnodupRegs hval hnd_id hnone himp_complete hparamTvars hretTvars
  hparamExp hretExp hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut in
theorem substFinalSymPanicFanout_flat
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hni_nil : (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag = [])
    (hout_c : (substGFunDecl θ gfd).toSymbolicFunDecl.outlives = [])
    (Ω₀_c Ω'_c : LLBCSharp.State) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    LLBCSharp.FinalSymPanic fd (fanoutDagAbsIds gfd θ absIds (finalPanicMainImpIdsOf hfin))
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext) Ω₀_c Ω'_c
      (LeanDev.LLBCSharp.Generic.taintAllNoPureShr (!fd.isPureShrCallee)
        (substGStateFanout gfd.tyParams θ Ω₁)) := by
  intro fd
  have hni_fd : fd.nestedInnerRegionsDag = [] := hni_nil
  rw [← substInitFinalDagFanout_taintAllNoPureShr_eq (!fd.isPureShrCallee)
      (substGStateFanout gfd.tyParams θ Ω₁)]
  cases hfin with
  | @mk pipeIds mainImpIds impLinks A_sig hlenPipe hlenImp hnodupAll
      _ _ houter_links hA_sig hΩ₁ _ hnoStaticReg hnoImpStatic hretShape =>
  change LLBCSharp.FinalSymPanic fd (fanoutDagAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hnest_eq := dagNestedInner_substGFunDecl_eq_multi hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hlenPipe' := fanoutDagPipeIds_length gfd θ hval hnd_id hnodupRegs hnone himp_complete hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hlenPipe
  have hpipe_nil : fanoutDagPipeIds gfd θ pipeIds = [] :=
    List.eq_nil_of_length_eq_zero (by rw [hlenPipe', hni_fd]; rfl)
  have hno_active_outer : ∀ tp r_tp c, (tp, r_tp) ∈ gfd.implicitRegions →
      c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions → gfd.outerRegionsOfImplicit r_tp = [] := by
    intro tp r_tp c hm hc_mem
    by_cases h0 : gfd.outerRegionsOfImplicit r_tp = []
    · exact h0
    · exfalso
      have he : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
        cases hb : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · rfl
        · exact absurd (List.isEmpty_iff.mp hb) h0
      have hmem_dag : c ∈ fd.nestedInnerRegionsDag :=
        hnest_eq ▸ List.mem_flatMap.mpr ⟨(tp, r_tp), hm, by simp [he, hc_mem]⟩
      rw [hni_fd] at hmem_dag; cases hmem_dag
  have hlinks_nil : ∀ ρ, lowerPipeLinks gfd.tyParams θ impLinks ρ = [] := fun ρ => by
    dsimp only [lowerPipeLinks]
    cases hun : unmapRegion gfd.tyParams θ ρ with
    | none => rfl
    | some pair =>
      obtain ⟨htp, hnb, hreg, hmem_ρ⟩ := unmapRegion_some_mem hun
      simp [houter_links pair.2 (.inr (hno_active_outer pair.1 pair.2 ρ
        (mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩) hmem_ρ))]
  have himp_symProj_cr : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions, ∀ l ∈ impLinks p.2,
      match l with | .symProj _ τ => (substGTySym θ τ).containsRegion c = true | .mutLoan _ _ => True :=
    fun ⟨tp, r_tp⟩ hm c hc_mem l hl => by
      rw [houter_links r_tp (.inr (hno_active_outer tp r_tp c hm hc_mem))] at hl; cases hl
  have hbig_noMut : ∀ p ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ impLinks p.2, match l with | .mutLoan _ _ => False | .symProj _ _ => True :=
    fun ⟨tp, r_tp⟩ hm hgt l hl => by
      cases hall : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups with
      | nil => rw [hall] at hgt; cases hgt
      | cons c _ =>
        have hc := List.mem_eraseDups.mp (by rw [hall]; exact List.mem_cons_self)
        rw [houter_links r_tp (.inr (hno_active_outer tp r_tp c hm hc))] at hl; cases hl
  have hparam_tv : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.tvarIn gfd.tyParams τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx
  have hparam_exp : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.explicitRegsIn gfd.regions τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx
  have hparam_adt : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx
  have hA_exp := initExternGenList_explicitProjs hval hnd_id hnodupRegs hnone hext hparam_tv hparam_exp hparam_adt
  obtain ⟨hAe_meta, hPe_meta, hMe_meta⟩ := initExternGenList_regions_meta hext hparam_exp
  have hA_sig_build := buildGenAbsList_subst_dag_fanout (!fd.isPureShrCallee) absIds pipeIds mainImpIds
    A_ext P_ext M_ext impLinks hlenAbs hlenPipe hlenImp hnodupAll hval hnd_id hnodupRegs hnone
    himp_complete hnoStaticReg hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
    hparamDag hretDag hexpNoNest hout htpOut hA_exp hAe_meta hPe_meta hMe_meta houter_links hbig_noMut himp_symProj_cr
  dsimp only at hA_sig_build
  have hlenMain' := fanoutDagAbsIds_length gfd θ hval hnd_id hnodupRegs himp_complete hlenAbs hlenImp
  have hndRegs' : fd.regions.Nodup := by
    rw [substGFunDecl_regions]; exact instRegions_nodup θ (List.nodup_append.mp hnodupRegs).1
  have hΩ₁_eq := substGStateFanoutWith_finalSymState false (fun _ => 0) (!fd.isPureShrCallee) gfd θ
    (.bot gfd.retTy) A_sig
    (((fanoutDagAbsIds gfd θ absIds mainImpIds).zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ],
        vals := (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1,
        projs := (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2,
        noPureShr := !fd.isPureShrCallee }))
    (by
      have hm1 : (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals) =
          (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1) := by funext ρ; simp [hlinks_nil ρ]
      have hm2 : (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ)) =
          (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2) := by funext ρ; simp [hlinks_nil ρ]
      rw [hA_sig, hA_sig_build, hni_fd, hpipe_nil, hout_c, hm1, hm2]
      exact buildDagAbsList_nil_flat fd.regions (fanoutDagAbsIds gfd θ absIds mainImpIds)
        fd.outerRegionsOfInnerDag _ _ _ _ (!fd.isPureShrCallee) hlenMain' hndRegs')
  change SubstInitFinalDagFanout.taintAllNoPureShr (!fd.isPureShrCallee)
    (substGStateFanout gfd.tyParams θ _) = _ at hΩ₁_eq
  rw [← hΩ₁] at hΩ₁_eq
  have hbot_eq : substGValWith false (fun _ => 0) θ (.bot gfd.retTy) = .bot fd.retTy := rfl
  rw [hΩ₁_eq, hbot_eq]
  have hni_s1 : fd.nestedInnerRegions = [] := by
    have hdag_nil : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by
      dsimp only [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.FunDecl.nestedInnerRegionsDag] at hni_fd ⊢
      rw [List.filter_eq_nil_iff] at hni_fd ⊢; intro a ha
      have h0 := hni_fd a ha
      dsimp only [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag] at h0 ⊢
      simpa [List.flatMap_map] using h0
    have hs1_nil := nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil hdag_nil
    dsimp only [LLBCSharp.nestedInnerRegionsOf, LLBCSharp.FunDecl.nestedInnerRegions] at hs1_nil ⊢
    rw [List.filter_eq_nil_iff] at hs1_nil ⊢; intro a ha
    have h0 := hs1_nil a ha
    dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner] at h0 ⊢
    simpa [List.flatMap_map] using h0
  have hnoStaticReg' : fd.regions.contains LLBCSharp.staticRegion = false := by
    rw [substGFunDecl_regions]; exact instRegions_not_contains_static θ hnoStaticReg
  exact LLBCSharp.FinalSymPanic.mk rfl hni_s1 hout_c hnoStaticReg'
    (substGTySym_staticShapeOk_multi hval hretShape)
end FinalPanicFanout

theorem finalSymDagPanic_absIds_subset_init_fanout
    {fd : LLBCSharp.FunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext₀ A_ext₁ : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {paramVals : List LLBCSharp.Val} {Ω₀ Ω' Ω₁ : LLBCSharp.State}
    (hinit : LLBCSharp.InitSymDag fd absIds A_ext₀ paramVals Ω₀)
    (hfin : LLBCSharp.FinalSymDagPanic fd absIds A_ext₁ Ω₀ Ω' Ω₁) :
    ∀ A ∈ Ω₁.abs, A.isStatic = false → A.absId ∈ Ω₀.abs.map LLBCSharp.RegionAbs.absId := by
  cases hinit with
  | mk _ _ hlenAbs _ _ _ _ _ _ hA_in _ hndRegs _ _ _ _ =>
  cases hfin with
  | @mk pipeIds₁ _ _ _ A_sig _ _ hlenPipe₁ hnodup₁ hpipe₀ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ =>
  intro A hA _
  simp only [LLBCSharp.FunDecl.finalSymState, LLBCSharp.State.pushAbsList,
    LLBCSharp.State.set, LLBCSharp.State.abs_bindBotVars, LLBCSharp.State.empty,
    List.nil_append] at hA
  dsimp only at hA_sig
  rw [hA_sig] at hA
  have hmem₁ := (LLBCSharp.buildDagAbsList_nodup_absId fd.regions fd.nestedInnerRegionsDag
    absIds pipeIds₁ fd.outerRegionsOfInnerDag fd.outlives _ _ _ _ _ _ _ _
    hndRegs (fun _ h => (List.mem_filter.mp h).1) (hndRegs.filter _) hlenAbs hlenPipe₁ hnodup₁).2 A hA
  rcases List.mem_append.mp hmem₁ with hid_abs | hid_pipe
  · obtain ⟨i, hi, hid_eq⟩ := List.mem_iff_getElem.mp hid_abs
    rw [← hid_eq]
    have hi_reg : i < fd.regions.length := hlenAbs ▸ hi
    let ρ := fd.regions[i]'hi_reg
    have hlk : LLBCSharp.lookupDagAbsId? (absIds.zip fd.regions) ρ = some (absIds[i]'hi) :=
      (LLBCSharp.lookupDagAbsId?_some_iff hlenAbs hndRegs).mpr ⟨i, hi_reg, rfl, rfl⟩
    simp only [LLBCSharp.FunDecl.initSymState, LLBCSharp.State.pushAbsList,
      LLBCSharp.State.set, LLBCSharp.State.abs_bindBotVars, LLBCSharp.State.abs_bindVars,
      LLBCSharp.State.empty, List.nil_append, hA_in]
    dsimp only [LLBCSharp.buildDagAbsList]
    rw [List.map_append]; refine List.mem_append_left _ ?_
    rw [List.map_flatMap, List.mem_flatMap]; refine ⟨ρ, List.getElem_mem hi_reg, ?_⟩
    cases fd.nestedInnerRegionsDag.contains ρ <;> simp [hlk]
  · obtain ⟨i, hi, hid_eq⟩ := List.mem_iff_getElem.mp hid_pipe; rw [← hid_eq]
    have hi_ni : i < fd.nestedInnerRegionsDag.length := hlenPipe₁ ▸ hi
    obtain ⟨B, hB, hBid, _, _⟩ := hpipe₀ (pipeIds₁[i]'hi, fd.nestedInnerRegionsDag[i]'hi_ni)
      (List.mem_iff_getElem.mpr ⟨i, by simp [hlenPipe₁, hi_ni], by simp⟩)
    exact List.mem_map.mpr ⟨B, hB, hBid⟩
end SubstPanicFanout

export SubstPanicFanout (gInstSigPanic_erasedAbsEmptyVals_fanout gInstSigPanic_absIds_mem_and_nodup_fanout
  gInstSigPanic_uniqueAbsAt_fanout gInstSigPanic_pipePairsAdjacent_fanout gInstSigPanic_fanoutStmtInv
  instSigPanic_mk_liftNoPureShr instSigDagPanic_liftNoPureShr substGInstSigPanicFanout_liftNoPureShr
  substGInstSigPanicFanout substFinalSymPanicFanout_dag substFinalSymPanicFanout_flat
  finalSymDagPanic_absIds_subset_init_fanout)
end LeanDev.LLBCSharp.Generic
