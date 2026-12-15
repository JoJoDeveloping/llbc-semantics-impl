import LeanDev.LLBCSharp.Generic.SubstGInstSigMain
import LeanDev.LLBCSharp.Generic.SubstPanicFanout

/-!
# Core Single-Region Lowering for `GInstSigPanic` & `FinalSymGenPanic` (`Generic/SubstPanicCore.lean`)

Pure (`LinkedProgNested`-free) companion module for Wave W5a lowering generic panic-edge call and
exit judgments (`GInstSigPanic`, `FinalSymGenPanic`) under single-region-per-parameter
`ValidTySubst` (`substGState` / `substGStateWith`):
1. Pure lowering maps (`keptImpMainIds`, `flatAbsIds`, `keptPipeIds`, `dagAllAbsIds`,
   `lowerFlatAbsMap`, `lowerDagPipeMap`, `lowerPipeLinks`), `rfl`-compatible with
   `SubstInitFinal` & `SubstInitFinalDag`.
2. Call-site panic lowering (`gInstSigPanic_erasedAbsEmptyVals`, `instSigPanic_liftNoPureShr`,
   `substGInstSigPanic`, `substGInstSigPanic_liftNoPureShr`, `gInstSigPanic_childOutTys_flat`).
3. Exit-site panic lowering (`substFinalSymPanic_dag`, `substFinalSymPanic_flat`,
   `finalSymDagPanic_absIds_subset_init`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

namespace SubstPanicCore

open SubstInstSig SubstGInstSig SubstGInstSigMain SubstInitFinalDagFanout SubstPanicFanout
open SubstInitFinalDagFanout.SingleRegBridge hiding
  keptImpMainIds flatAbsIds keptPipeIds dagAllAbsIds lowerFlatAbsMap lowerDagPipeMap lowerPipeLinks

/-! ## Section 1: Pure Lowering Definitions (`rfl`-compatible with `SubstInitFinal` / `SubstInitFinalDag`) -/

abbrev keptImpMainIds := @SingleRegBridge.keptImpMainIds
abbrev flatAbsIds := @SingleRegBridge.flatAbsIds
abbrev keptPipeIds := @SingleRegBridge.keptPipeIds
abbrev dagAllAbsIds := @SingleRegBridge.dagAllAbsIds
abbrev lowerFlatAbsMap := @SingleRegBridge.lowerFlatAbsMap
abbrev lowerDagPipeMap := @SingleRegBridge.lowerDagPipeMap
abbrev lowerPipeLinks := @SingleRegBridge.lowerPipeLinks
abbrev finalSymDagPanic_absIds_subset_init := @finalSymDagPanic_absIds_subset_init_fanout

/-! ## Section 2: `GInstSigPanic → InstSigPanic` Lowering (`ValidTySubst`, `expandRefMut = false`) -/

theorem gInstSigPanic_erasedAbsEmptyVals {tps : List TyParamDecl} {θ : TySubst}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) :
    ErasedAbsEmptyVals tps θ Ω' :=
  gInstSigPanic_erasedAbsEmptyVals_fanout hsig her hp_exp

private theorem buildNestedAbsList_map_noPureShr
    (regions nestedInner : List LLBC.RegionVar) (absIds pipeIds : List LLBCSharp.AbsId)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (pipeVals : LLBC.RegionVar → List LLBCSharp.Val)
    (pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (mainVals : LLBC.RegionVar → List LLBCSharp.Val)
    (mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (pipeChildTys : LLBC.RegionVar → List LLBCSharp.DataTy)
    (outerEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List LLBCSharp.DataTy)
    (noPureShr b : Bool) (hnoStatic : regions.contains LLBCSharp.staticRegion = false) :
    (LLBCSharp.buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr).map
      (fun A => if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) =
    LLBCSharp.buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys (b || noPureShr) := by
  cases b with
  | false => simp
  | true =>
    dsimp only [LLBCSharp.buildNestedAbsList]; rw [List.map_flatMap]
    refine SubstGInstSigFanout.flatMap_congr_mem _ _ regions fun ρ hρ => ?_
    have hne : LLBCSharp.staticRegion ≠ ρ := fun heq => by
      subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
    split <;> simp [hne]

theorem instSigPanic_liftNoPureShr {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar}
    {paramTys : List LLBCSharp.Ty} {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty}
    {As : List LLBCSharp.RegionAbs} (b : Bool)
    (hinst : LLBCSharp.InstSigPanic Ω regions paramTys argVals retTy As) :
    LLBCSharp.InstSigPanic Ω regions paramTys argVals retTy
      (As.map (fun A =>
        if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)) := by
  cases hinst with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 h9 nps hns hps hrs =>
    exact instSigPanic_mk_liftNoPureShr h1 h2 h3 h4 h5 h6 h7 h8 h9 hns hps hrs nps b
  | mkNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 pCT nps hns hps hrs =>
    rw [buildNestedAbsList_map_noPureShr _ _ _ _ _ _ _ _ _ _ _ nps b hns]
    exact LLBCSharp.InstSigPanic.mkNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      pCT (b || nps) hns hps hrs

section CallPanicCore
variable {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
  (hval : ValidTySubst tps fnRegs θ)
  (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
  (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
  (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
  (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
  (htp_nodup : (tps.map TyParamDecl.id).Nodup)
  (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
  (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
  {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
  {Ω : GState} {argVals : List GVal} {newAbs : List GRegionAbs} {Ω' : GState}
  (hsig : GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω')
  (her : ErasedAbsEmptyVals tps θ Ω)
  (hreg_disj : ∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r)
  (hp_nv : ∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true)
  (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
    τ.noRawPtrRegionsOf tps = true)
  (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
    τ.nestedMutShapeOkGen tps = true)
  (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
    ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
  (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
    ∀ r, τ.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
  (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
  (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
    SubstInstSig.ExplicitRegScoped tps θ ρ)
  (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
    r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
  (hr_proj :
    LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) ≠ [] →
    isProjOutputShapeGen tps (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
  (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
    ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
    ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
      LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
        some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
  (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
    τ.nestedMutShapeOkGen tps = true ∧
    (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
    (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
    (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
  (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
  (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
    SubstInstSig.noNestBeforeDirList c
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true)

include hval himp himp_none himp_uniq htp_uniq htp_nodup hflat_tvar htvar_ns hsig her
  hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs hr_proj htvar_er habs_sc hfreshEdges hnbd in
theorem substGInstSigPanic :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    LLBCSharp.InstSigPanic (substGState tps θ Ω) regions_c paramTys_c (argVals.map (substGVal θ)) retTy_c newAbs_c ∧
    substGState tps θ Ω' = (substGState tps θ Ω).pushAbsList newAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = !(sig.pureShrOk && !sig.emitBack) ∧ A.childOutTys = [] ∧ A.isStatic = false) := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped
      hin hshrValid hprojPart hself hws2 hord hnewAbs hΩ'
      hnoStaticReg hnoImpStatic hparamShape hretShape =>
    let regions := sig.regions.map regMap
    let allRegs := regions ++ implicitRegsGen tps
    let regions_c := allRegs.flatMap (mapRegion tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    let noPureShr := !(sig.pureShrOk && !sig.emitBack)
    let callAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => []) noPureShr
    let keepIds_call := (callAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    rw [← hparamTys] at hp_nt hp_sh hp_exp hp_regs hr_proj hnbd ⊢
    rw [← hretTy] at hr_sh hr_exp hr_regs hr_proj htvar_er hnbd ⊢
    subst hΩ' hnewAbs
    have hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true := List.all_eq_true.mp hparamShape
    have hp_shape_c : paramTys_c.all LLBCSharp.Ty.staticShapeOk = true :=
      List.all_eq_true.mpr fun _ hτ_c => by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
        exact substGTySym_staticShapeOk_of_validTySubst hval (hp_st τ hτ)
    have hr_shape_c : retTy_c.staticShapeOk = true :=
      substGTySym_staticShapeOk_of_validTySubst hval hretShape
    have hnoStaticReg_c : regions_c.contains LLBCSharp.staticRegion = false :=
      flatMap_mapRegion_containsStatic_false_m hval hnoStaticReg.2 hnoImpStatic
    have hnd_all := SubstGInstSigMain.allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
    have hall_sc := SubstGInstSigMain.allRegs_scoped hreg_disj
    have hnd_reg_c := SubstGInstSigMain.regions_c_nodup hval himp_uniq htp_uniq hnd_all hall_sc
    let staticId := Ω.freshStaticId (absIds ++ pipeIds ++ mainImpIds)
    have hpush_raw := gInstSig_substGState_pushAbsList (θ := θ) (staticId := staticId)
      hfreshEdges paramTys retTy A_in_vals A_in_projs P_in
      (fun _ => ([], [])) (fun _ => []) (fun _ => []) noPureShr
      hlenAbs hlenImp hnd_all hlenPipe hfreshAbs (Ω.freshStaticId_spec (absIds ++ pipeIds ++ mainImpIds)).2
    have hpush : substGState tps θ (Ω.pushAbsList callAbs) =
        (substGState tps θ Ω).pushAbsList (callAbs.filterMap (substGRegionAbs? tps θ keepIds_call)) := by
      simpa only [mkStaticOutGAbs_nil, List.append_nil] using hpush_raw
    have hnoPure : ∀ A ∈ callAbs.filterMap (substGRegionAbs? tps θ keepIds_call),
        A.noPureShr = noPureShr ∧ A.childOutTys = [] ∧ A.isStatic = false := fun A hA => by
      have hnot_st := not_isStatic_of_mem_callAbs_filterMap hval hnoStaticReg.2 hnoImpStatic hA
      obtain ⟨B, hB, hres⟩ := List.mem_filterMap.mp hA
      have hB_nps := (SubstGInstSigMain.buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds
        paramTys retTy A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => [])
        noPureShr hlenAbs hlenImp hnd_all hlenPipe B hB).2
      have hA_f := substGRegionAbs?_fields hres
      exact ⟨hA_f.1.trans hB_nps, hA_f.2, hnot_st⟩
    have hshr := gInstSig_shrValid_subst her hshrValid
    have hself_c := SubstGInstSigMain.hasSelfNestedMutTys_of_gen hval himp himp_none himp_uniq
      hp_sh hr_sh hp_exp hr_exp hself
    have hin_sc : ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ allRegs.flatMap A_in_projs →
        τ.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) := by
      intro σ τ R hm; obtain ⟨r, hr, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨hpi⟩ := hin r hr
      exact projInputs_projBorrows_scoped (hall_sc r hr) hpi hp_exp
        (fun τ' hτ' r' hr' => (hp_regs τ' hτ' r' hr').elim
          (fun h => h ▸ SubstGInstSig.scopedReg_staticRegion hval hnoImpStatic) (hall_sc r')) σ τ R hmr
    have hpart_c := projPartitionOkGen_subst hval himp himp_none himp_uniq htp_uniq her hin_sc habs_sc hprojPart
    have hws_outer := outerOf_eq_collectNestedOuterRegions_of_ws2 hval himp himp_none himp_uniq htp_uniq
      hnoImpStatic hreg_disj hp_sh hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs hself hws2
    let pre := fun c : LLBC.RegionVar => allRegs.find? (fun r => (mapRegion tps θ r).contains c)
    refine ⟨?_, hpush, hnoPure⟩
    cases hni : LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c with
    | nil =>
      have hcol_nil := nestedInnerRegionsOf_nil_imp_collectOuter_nil hni
      have hp_cnil : ∀ τ ∈ paramTys, ∀ c ∈ regions_c, (substGTySym θ τ).collectNestedOuterRegions c = [] :=
        fun τ hτ c hc => (hcol_nil c hc).1 (substGTySym θ τ) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
        match pre c with
        | some r => ((A_in_vals r).map (substGVal θ), (A_in_projs r).filterMap (substGAbsProj? tps θ))
        | none => ([], [])
      have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
          (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
          (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ) := fun r hr c hc => by
        dsimp only [A_in_c, pre]; rw [preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc]; exact ⟨rfl, rfl⟩
      have hflat_res := buildCallAbsList_filterMap_flat hval himp_uniq hreg_disj hnodupRegs htp_nodup
        hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs
        (A_out := fun _ => ([], [])) (P_in := P_in) (P_out := fun _ => []) (M_out := fun _ => [])
        noPureShr (A_in_c := A_in_c) (A_out_c := fun _ => ([], []))
        hA_in (fun _ _ _ _ => ⟨rfl, rfl⟩) (hws_outer.2.1 hni)
      dsimp only at hflat_res
      have hflat_eq : callAbs.filterMap (substGRegionAbs? tps θ keepIds_call) =
          ((allRegs.filterMap (fun r =>
              if (mapRegion tps θ r).isEmpty then none
              else some ((((absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)).find?
                (fun p => p.2 == r)).map Prod.fst).getD 0))).zip regions_c).map
            (fun (id, ρ) => { absId := id, regions := [ρ], vals := (A_in_c ρ).1,
                              projs := (A_in_c ρ).2, noPureShr := noPureShr }) := by
        simpa only [List.append_nil] using hflat_res.2.2.2
      rw [hflat_eq]
      exact LLBCSharp.InstSigPanic.mk (A_in := A_in_c) hflat_res.1 hflat_res.2.1
        (fun id hid => substGStateWith_freshAbsId false (fun _ => 0) tps θ
          (hfreshAbs id (hflat_res.2.2.1 id hid)))
        (wellTypedArgsGen_subst hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her htyped
          hp_nv hp_nt hp_sh hp_st hp_exp hp_regs hp_cnil)
        (fun c hc => by
          have hc_reg := hc; obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc; obtain ⟨hpi⟩ := hin r hr
          have hin_c := projInputsGen_subst hval himp himp_none himp_uniq htp_uniq
            hflat_tvar hnoImpStatic hreg_disj her hall_sc hr hcr hc_reg hpi htyped
            hp_nv hp_nt hp_sh hp_st hp_exp hp_regs hp_cnil
          rw [(hA_in r hr c hcr).1, (hA_in r hr c hcr).2]; exact hin_c.1)
        hshr
        (by rw [← flatMap_A_in_projs_eq hval himp_uniq hp_exp hin (fun r hr c hc => (hA_in r hr c hc).2)
              (fun _ hx => hx) hall_sc] at hpart_c; exact hpart_c)
        hni hself_c noPureShr hnoStaticReg_c hp_shape_c hr_shape_c
    | cons _ _ =>
      have hni_ne : LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c ≠ [] := by
        intro h; rw [hni] at h; cases h
      have hp_sh_c : ∀ τ_c ∈ paramTys_c, τ_c.nestedMutShapeOk = true := fun τ_c hτ_c => by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
        exact substGTySym_nestedMutShapeOk_of_gen hval (hp_sh τ hτ)
      let packOf : ∀ c : LLBC.RegionVar,
          { p : List LLBCSharp.Val × List LLBCSharp.Val × List LLBCSharp.AbsProj × List LLBCSharp.AbsProj //
            ∀ r, pre c = some r →
              LLBCSharp.ProjInputsNested (substGState tps θ Ω) c
                (argVals.map (substGVal θ)) paramTys_c p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
              (SubstInstSig.noNestBeforeDirList c paramTys_c = true →
                p.1 ++ p.2.1 = (A_in_vals r).map (substGVal θ)) ∧
              p.2.2.1 = (A_in_projs r).filterMap (substGAbsProj? tps θ) ∧
              p.2.2.2 = (P_in r).filterMap (substGAbsProj? tps θ) } := fun c =>
        match hpre : pre c with
        | none => ⟨([], [], [], []), fun _ h => by cases h⟩
        | some r₀ =>
          have hpre_eq : allRegs.find? (fun r => (mapRegion tps θ r).contains c) = some r₀ := hpre
          have hr₀ : r₀ ∈ allRegs := List.mem_of_find?_eq_some hpre_eq
          have hc₀ : c ∈ mapRegion tps θ r₀ :=
            List.contains_iff_mem.mp (List.find?_some (p := fun r => (mapRegion tps θ r).contains c) hpre_eq)
          have hex := projInputsGen_substNested hval himp himp_none himp_uniq htp_uniq
            hflat_tvar hreg_disj hr₀ hc₀ (Classical.choice (hin r₀ hr₀)) htyped hp_nv hp_nt hp_sh hp_exp
          let dirs := Classical.choose hex
          let hex1 := Classical.choose_spec hex
          let nests := Classical.choose hex1
          have hspec := Classical.choose_spec hex1
          ⟨(dirs, nests, (A_in_projs r₀).filterMap (substGAbsProj? tps θ),
              (P_in r₀).filterMap (substGAbsProj? tps θ)),
            fun r' hr' => by cases Option.some.inj hr'; exact ⟨hspec.1, hspec.2.2.2, rfl, rfl⟩⟩
      let A_in_dir := fun c => (packOf c).1.1
      let A_in_nest := fun c => (packOf c).1.2.1
      let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj :=
        fun c => (A_in_dir c ++ A_in_nest c, (packOf c).1.2.2.1)
      let P_in_c := fun c => (packOf c).1.2.2.2
      have hnbd_all : ∀ c ∈ regions_c, SubstInstSig.noNestBeforeDirList c paramTys_c = true := by
        intro c hc
        by_cases hcn : c ∈ LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c
        · exact hnbd c hcn
        · have his_f : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
            cases hb : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c
            · rfl
            · exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hcn
          dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner] at his_f
          rw [List.flatMap_map] at his_f; dsimp only at his_f
          have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
              retTy_c.collectNestedOuterRegions c).eraseDups = [] := by
            cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
                retTy_c.collectNestedOuterRegions c).eraseDups
            · rfl
            · rw [he] at his_f; cases his_f
          have happ := SubstGInstSigMain.list_eraseDups_eq_nil_iff he_nil
          rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at happ
          exact collectNestedOuterRegions_nil_imp_noNestBeforeDirList c happ.1 hp_sh_c
      have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
          (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
          (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ) := fun r hr c hc => by
        have hpk := (packOf c).2 r (preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc)
        exact ⟨hpk.2.1 (hnbd_all c (List.mem_flatMap.mpr ⟨r, hr, hc⟩)), hpk.2.2.1⟩
      have hP_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
          P_in_c c = (P_in r).filterMap (substGAbsProj? tps θ) := fun r hr c hc =>
        ((packOf c).2 r (preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc)).2.2.2
      have hnest_outer := hws_outer.2.2 hni_ne
      have hnest_res := buildCallAbsList_filterMap_nested hval himp_uniq htp_uniq hreg_disj hnodupRegs htp_nodup
        hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs
        (A_out := fun _ => ([], [])) (P_in := P_in) (P_out := fun _ => []) (M_out := fun _ => [])
        noPureShr (A_in_c := A_in_c) (A_out_c := fun _ => ([], [])) (P_in_c := P_in_c) (P_out_c := fun _ => [])
        hA_in hP_in (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
        hnest_outer.1 hnest_outer.2
      dsimp only at hnest_res
      have hnest_eq : callAbs.filterMap (substGRegionAbs? tps θ keepIds_call) =
          LLBCSharp.buildNestedAbsList regions_c
            (LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c)
            (allRegs.filterMap (fun r =>
              if (mapRegion tps θ r).isEmpty then none
              else some ((((absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)).find?
                (fun p => p.2 == r)).map Prod.fst).getD 0)))
            ((allRegs.filter (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++
                retTy.collectOuterOf r tps).eraseDups).isEmpty)).filterMap (fun r =>
              if (mapRegion tps θ r).isEmpty then none
              else some ((((pipeIds.zip (allRegs.filter (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++
                retTy.collectOuterOf r tps).eraseDups).isEmpty))).find? (fun p => p.2 == r)).map Prod.fst).getD 0)))
            (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c)
            (fun _ => []) P_in_c (fun ρ => (A_in_c ρ).1) (fun ρ => (A_in_c ρ).2)
            (fun _ => []) (fun _ _ => []) noPureShr := by
        simpa only [List.append_nil] using hnest_res.2.2.2.2.2
      have hws2_c := wellShapedNested2SigGen_subst hval himp himp_none himp_uniq htp_uniq htvar_ns
        hnoImpStatic hnodupRegs hreg_disj hp_sh hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs
        (hr_proj hni_ne) htvar_er hws2
      have hord_c := nestedArgMutOrderOkGen_subst hval himp himp_none himp_uniq htp_uniq
        hnoImpStatic hreg_disj htyped hp_exp hp_regs hord
      rw [hnest_eq]
      exact LLBCSharp.InstSigPanic.mkNested (A_in := A_in_c) (A_in_dir := A_in_dir)
        (A_in_nest := A_in_nest) (P_in := P_in_c)
        hni_ne hself_c hnd_reg_c hnest_res.2.1 hnest_res.2.2.1 hnest_res.2.2.2.1
        (fun id hid => substGStateWith_freshAbsId false (fun _ => 0) tps θ
          (hfreshAbs id (hnest_res.2.2.2.2.1 id hid)))
        (wellTypedArgsGen_substNested hval himp himp_none himp_uniq hflat_tvar her htyped
          hp_nv hp_nt hp_sh hp_exp hall_sc)
        (fun c hc => by
          obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc
          exact ((packOf c).2 r (preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hcr)).1)
        (fun _ _ => rfl) hshr
        (by rw [← flatMap_A_in_projs_eq hval himp_uniq hp_exp hin (fun r hr c hc => (hA_in r hr c hc).2)
              (fun _ hx => hx) hall_sc] at hpart_c; exact hpart_c)
        hws2_c hord_c (fun _ => []) noPureShr hnoStaticReg_c hp_shape_c hr_shape_c

include hval himp himp_none himp_uniq htp_uniq htp_nodup hflat_tvar htvar_ns hsig her
  hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs hr_proj htvar_er habs_sc hfreshEdges hnbd in
theorem substGInstSigPanic_liftNoPureShr (b : Bool) :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let baseAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    let newAbs_c := baseAbs_c.map (fun A =>
      if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    LLBCSharp.InstSigPanic (substGState tps θ Ω) regions_c paramTys_c (argVals.map (substGVal θ)) retTy_c newAbs_c ∧
    substGState tps θ Ω' = (substGState tps θ Ω).pushAbsList baseAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = (b || !(sig.pureShrOk && !sig.emitBack)) ∧ A.childOutTys = [] ∧ A.isStatic = false) := by
  obtain ⟨hinst, hpush, hmeta⟩ := substGInstSigPanic hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hsig her hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs hr_proj htvar_er habs_sc hfreshEdges hnbd
  refine ⟨instSigPanic_liftNoPureShr b hinst, hpush, fun A hA => ?_⟩
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  have hm := hmeta A₀ hA₀
  cases b with
  | false => simpa using hm
  | true =>
    have hnot_cont : A₀.regions.contains LLBCSharp.staticRegion = false := by
      generalize newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)) = baseAbs at hinst hA₀
      cases hinst with
      | mk _ _ _ _ _ _ _ _ _ _ hns _ _ =>
        obtain ⟨⟨_, ρ⟩, hp, rfl⟩ := List.mem_map.mp hA₀
        have hne : LLBCSharp.staticRegion ≠ ρ := fun heq => by
          subst heq; rw [List.contains_iff_mem.mpr (List.of_mem_zip hp).2] at hns; cases hns
        simp [hne]
      | mkNested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hns _ _ =>
        dsimp only [LLBCSharp.buildNestedAbsList] at hA₀
        obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA₀
        have hne : LLBCSharp.staticRegion ≠ ρ := fun heq => by
          subst heq; rw [List.contains_iff_mem.mpr hρ] at hns; cases hns
        split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        · rcases hmem with rfl | rfl <;> simp [hne]
        · subst hmem; simp [hne]
    rw [hnot_cont]; exact ⟨rfl, hm.2.1, hm.2.2⟩

include hval himp himp_none himp_uniq htp_uniq htp_nodup hsig hreg_disj hp_sh hr_sh hp_exp hr_exp hp_regs hr_regs in
theorem gInstSigPanic_childOutTys_flat
    (hni : LLBCSharp.nestedInnerRegionsOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) = []) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    (newAbs_c.filter (!·.isStatic)).map LLBCSharp.RegionAbs.childOutTys =
      List.replicate ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ)).length [] := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs _ _ _ _ _ hself hws2 _ hnewAbs _
      hnoStaticReg hnoImpStatic hparamShape hretShape =>
    let allRegs := sig.regions.map regMap ++ implicitRegsGen tps
    rw [← hparamTys] at hp_sh hp_exp hp_regs hni; rw [← hretTy] at hr_sh hr_exp hr_regs hni
    subst hnewAbs
    have hall_sc := SubstGInstSigMain.allRegs_scoped hreg_disj
    have hflat_o := (outerOf_eq_collectNestedOuterRegions_of_ws2 hval himp himp_none himp_uniq htp_uniq
      hnoImpStatic hreg_disj hp_sh hr_sh (List.all_eq_true.mp hparamShape) hretShape
      hp_exp hr_exp hp_regs hr_regs hself hws2).2.1 hni
    let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
      match allRegs.find? (fun r => (mapRegion tps θ r).contains c) with
      | some r => ((A_in_vals r).map (substGVal θ), (A_in_projs r).filterMap (substGAbsProj? tps θ))
      | none => ([], [])
    have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
        (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ) := fun r hr c hc => by
      dsimp only [A_in_c]; rw [preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc]; exact ⟨rfl, rfl⟩
    have hflat_res := buildCallAbsList_filterMap_flat hval himp_uniq hreg_disj hnodupRegs htp_nodup
      hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs
      (A_out := fun _ => ([], [])) (P_in := P_in) (P_out := fun _ => []) (M_out := fun _ => [])
      (!(sig.pureShrOk && !sig.emitBack)) (A_in_c := A_in_c) (A_out_c := fun _ => ([], []))
      hA_in (fun _ _ _ _ => ⟨rfl, rfl⟩) hflat_o
    dsimp only at hflat_res ⊢
    rw [List.filter_eq_self.mpr (fun A hA => by
      simp [not_isStatic_of_mem_callAbs_filterMap hval hnoStaticReg.2 hnoImpStatic hA]),
      hflat_res.2.2.2]
    exact SubstGInstSigMain.map_childOutTys_zip_eq_replicate
      (fun ρ => (A_in_c ρ).1 ++ []) (fun ρ => (A_in_c ρ).2 ++ [])
      (!(sig.pureShrOk && !sig.emitBack)) hflat_res.1
end CallPanicCore

/-! ## Section 3: `FinalSymGenPanic → FinalSymDagPanic / FinalSymPanic` Single-Region Lowering -/

private theorem substGStateWith_finalSymState_taint
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (b : Bool) (gfd : GFunDecl) (θ : TySubst)
    (v_out : GVal) (A_sig : List GRegionAbs) (A_sig_c : List LLBCSharp.RegionAbs)
    (habs : (A_sig.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
        ((A_sig.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId))).map
          (LeanDev.LLBCSharp.Generic.taintAbsNoPureShr b) = A_sig_c) :
    LeanDev.LLBCSharp.Generic.taintAllNoPureShr b (substGStateWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out |>.pushAbsList A_sig)) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.finalSymState
        (substGValWith expandRefMut loanOf θ v_out) A_sig_c := by
  have hfan := substGStateFanoutWith_finalSymState expandRefMut loanOf b gfd θ v_out A_sig
    (SubstInitFinalDagFanout.taintAllNoPureShr b { LLBCSharp.State.empty with
      abs := substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_sig }).abs rfl
  apply LLBCSharp.State.ext
  · intro id
    have h1 : ∀ S : LLBCSharp.State, (LeanDev.LLBCSharp.Generic.taintAllNoPureShr b S) id = S id := by
      intro S; cases b <;> rfl
    have h2 : ∀ S : LLBCSharp.State, (SubstInitFinalDagFanout.taintAllNoPureShr b S) id = S id := by
      intro S; cases b <;> rfl
    have h_id := congrArg (fun S : LLBCSharp.State => S id) hfan
    rw [h2] at h_id; rw [h1]; exact h_id
  · have hbase_abs : ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out).abs = [] := by
      have hbot : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState), Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
        intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
      exact hbot _ _ (hbot _ _ rfl)
    rw [LLBCSharp.FunDecl.finalSymState_abs, ← habs]
    cases b with
    | false =>
      have hid : LeanDev.LLBCSharp.Generic.taintAbsNoPureShr false = id :=
        funext fun A => LeanDev.LLBCSharp.Generic.taintAbsNoPureShr_false A
      simp [substGStateWith, GState.pushAbsList, hbase_abs, hid]
    | true =>
      simp [LeanDev.LLBCSharp.Generic.taintAllNoPureShr_true, substGStateWith, GState.pushAbsList, hbase_abs]

section FinalPanicCore
variable (gfd : GFunDecl) (θ : TySubst) {absIds : List LLBCSharp.AbsId}
  {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
  {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState}
  (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
  (hlenAbs : absIds.length = gfd.regions.length)
  (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
  (hval : ValidTySubst gfd.tyParams gfd.regions θ) (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
  (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
  (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)

include hnodupRegs hnone in
private theorem pm_proj_eq_at
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    {r_tp c : LLBC.RegionVar} (hmr : mapRegion gfd.tyParams θ r_tp = [c]) {p : GAbsProj}
    (hp : p ∈ P_ext r_tp ++ M_ext r_tp) :
    substGAbsProjAt? gfd.tyParams θ c p = substGAbsProj? gfd.tyParams θ p := by
  obtain ⟨tp', htp', _, hreg', hty, hpr⟩ := initExternGenList_PM_tvar hext r_tp p hp
  have hall : (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions = [c] :=
    (mapRegion_implicit hnodupRegs hnone θ htp' hreg').symm.trans hmr
  have hcr : (substGTySym θ p.ty).containsRegion c = true := by
    rw [hty]; apply mem_allRegions_iff_containsRegion.mp
    change c ∈ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions
    rw [hall]; exact List.mem_cons_self
  exact substGAbsProjAt?_eq_substGAbsProj?_of_singleton hmr hpr hcr

include hfin hlenAbs hnodupRegs hval hnd_id hnone himp_complete in
theorem substFinalSymPanic_dag
    (ids : List LLBCSharp.AbsId)
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hparamTvars : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarIn gfd.tyParams p.2 = true)
    (hretTvars : SubstInitFinalDagFanout.tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.explicitRegsIn gfd.regions p.2 = true)
    (hretExp : SubstInitFinalDagFanout.explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : SubstInitFinalDagFanout.explicitNotNestedInMut gfd = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hparamShape : (gfd.params.map Prod.snd).all (GTy.staticShapeOkOf gfd.tyParams) = true)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl; ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (himpLinksValid : ∀ p ∈ gfd.implicitRegions, ∀ c,
      (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions = [c] →
      gfd.outerRegionsOfImplicit p.2 ≠ [] → ∀ l ∈ finalPanicImpLinksOf hfin p.2,
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
         (SubstInitFinalDagFanout.gLinkLLBCTy? θ c l).isSome = true) ∧
        (match l with | .symProj _ τ => (substGTySym θ τ).containsRegion c = true | .mutLoan _ _ => True))
    (hremMatch : ∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor c =
        ((lowerPipeLinks gfd.tyParams θ (finalPanicImpLinksOf hfin) c).filterMap
          (LLBCSharp.InternalLink.dataTy c)))
    (Ω'_c : LLBCSharp.State := LeanDev.LLBCSharp.Generic.taintAbsIds ids
      ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
      (substGState gfd.tyParams θ Ω')) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
    LLBCSharp.FinalSymDagPanic fd (flatAbsIds gfd θ absIds (finalPanicMainImpIdsOf hfin))
      (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext)
      (LeanDev.LLBCSharp.Generic.taintAbsIds ids b (substGState gfd.tyParams θ Ω₀)) Ω'_c
      (LeanDev.LLBCSharp.Generic.taintAllNoPureShr b (substGState gfd.tyParams θ Ω₁)) := by
  intro fd b
  have hval_m : ValidTySubstMulti gfd.tyParams gfd.regions θ := ValidTySubstMulti.of_validTySubst hval
  cases hfin with
  | @mk pipeIds mainImpIds impLinks A_sig hlenPipe hlenImp hnodupAll
      hpipe₀ hlinksOrder houter_links hA_sig hΩ₁ _ hnoStaticReg hnoImpStatic hretShape =>
  change LLBCSharp.FinalSymDagPanic fd (flatAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne
    (show ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧ fd.outlives = []) from hdag) hwsDag
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hnest_eq := dagNestedInner_substGFunDecl_eq_multi hval_m hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hpipe_map := fanoutDagPipeIds_eq_map_keptPipeIds hval pipeIds
  have habs_map := fanoutDagAbsIds_eq_map_flatAbsIds hval absIds mainImpIds
  have hlenPipe' : (keptPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length := by
    have h0 := fanoutDagPipeIds_length gfd θ hval_m hnd_id hnodupRegs hnone himp_complete hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hlenPipe
    rw [hpipe_map, List.length_map] at h0; exact h0
  have hnodupAll' : (flatAbsIds gfd θ absIds mainImpIds ++ keptPipeIds gfd θ pipeIds).Nodup := by
    have h0 := fanoutDagAllAbsIds_nodup gfd θ hlenPipe hlenImp hnodupAll
    dsimp only [fanoutDagAllAbsIds] at h0
    rw [habs_map, hpipe_map, ← List.map_append] at h0
    exact list_nodup_of_map (fanoutAbsId · 0) h0
  have hlinks_eq : SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ impLinks =
      lowerPipeLinks gfd.tyParams θ impLinks := by
    funext ρ; dsimp only [SubstInitFinalDagFanout.lowerPipeLinks, lowerPipeLinks, SingleRegBridge.lowerPipeLinks]
    rw [unmapRegion_eq_find?_of_validTySubst hval himp_complete ρ]
    cases gfd.tyParams.find? _ with
    | none => rfl
    | some tp => dsimp only [Option.bind, Option.map]; cases tp.implicitRegion <;> rfl
  have hparam_tv : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.tvarIn gfd.tyParams τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx
  have hparam_exp : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.explicitRegsIn gfd.regions τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx
  have hparam_adt : ∀ τ ∈ gfd.params.map Prod.snd, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams τ = true :=
    fun _ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx
  have hA_exp := initExternGenList_explicitProjs hval_m hnd_id hnodupRegs hnone hext hparam_tv hparam_exp hparam_adt
  obtain ⟨hAe_meta, hPe_meta, hMe_meta⟩ := initExternGenList_regions_meta hext hparam_exp
  have hpipe_map_eq : lowerFanoutDagPipeMap gfd.tyParams θ P_ext =
      lowerDagPipeMap gfd.tyParams θ P_ext := by
    funext ρ
    have hun := unmapRegion_eq_find?_of_validTySubst hval himp_complete ρ
    cases hf : gfd.tyParams.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
    | none =>
      have hun_none : unmapRegion gfd.tyParams θ ρ = none := by rw [hun, hf]; rfl
      dsimp only [lowerFanoutDagPipeMap, lowerDagPipeMap, SingleRegBridge.lowerDagPipeMap]; rw [hun_none, hf]
      exact unmapRegion_none_imp_proj_filterMap_nil hnodupRegs hnone hPe_meta hun_none
    | some tp =>
      have htp := List.mem_of_find?_eq_some hf
      have hsat := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsat
      cases hreg : tp.implicitRegion with
      | none => exfalso; have := himp_complete tp htp hsat.1; rw [hreg] at this; cases this
      | some r_tp =>
        have hun_some : unmapRegion gfd.tyParams θ ρ = some (tp, r_tp) := by
          rw [hun, hf]; dsimp only [Option.bind]; rw [hreg]; rfl
        dsimp only [lowerFanoutDagPipeMap, lowerDagPipeMap, SingleRegBridge.lowerDagPipeMap]
        rw [hun_some, hf]; dsimp only; rw [hreg]
        have hmr : mapRegion gfd.tyParams θ r_tp = [ρ] :=
          (mapRegion_implicit hnodupRegs hnone θ htp hreg).trans hsat.2
        exact SingleRegBridge.list_filterMap_congr fun p hp =>
          pm_proj_eq_at gfd θ hnodupRegs hnone hext hmr (List.mem_append_left _ hp)
  have hmain_map_eq : ∀ ρ ∈ fd.regions,
      lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ =
        lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ := by
    intro ρ hρ_fd
    have hun := unmapRegion_eq_find?_of_validTySubst hval himp_complete ρ
    cases hf : gfd.tyParams.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
    | none =>
      have hun_none : unmapRegion gfd.tyParams θ ρ = none := by rw [hun, hf]; rfl
      dsimp only [lowerFanoutAbsMap, lowerFlatAbsMap, SingleRegBridge.lowerFlatAbsMap]
      rw [hun_none, hf]; dsimp only
      rw [List.filterMap_append, unmapRegion_none_imp_proj_filterMap_nil hnodupRegs hnone hMe_meta hun_none,
        List.append_nil, substGVal]
      exact Prod.ext rfl (SingleRegBridge.list_filterMap_congr fun p hp => (hA_exp ρ p hp).symm)
    | some tp =>
      have htp := List.mem_of_find?_eq_some hf
      have hsat := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsat
      cases hreg : tp.implicitRegion with
      | none => exfalso; have := himp_complete tp htp hsat.1; rw [hreg] at this; cases this
      | some r_tp =>
        have hun_some : unmapRegion gfd.tyParams θ ρ = some (tp, r_tp) := by
          rw [hun, hf]; dsimp only [Option.bind]; rw [hreg]; rfl
        dsimp only [lowerFanoutAbsMap, lowerFlatAbsMap, SingleRegBridge.lowerFlatAbsMap]
        rw [hun_some, hf]; dsimp only; rw [hreg]
        have hA_nil := hAe_meta r_tp
          (implicitRegion_not_in_regions_or_static hnodupRegs hnoImpStatic htp hsat.1 hreg)
        dsimp only; rw [hA_nil]
        simp only [List.map_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        have hmr : mapRegion gfd.tyParams θ r_tp = [ρ] :=
          (mapRegion_implicit hnodupRegs hnone θ htp hreg).trans hsat.2
        exact Prod.ext rfl (SingleRegBridge.list_filterMap_congr fun p hp =>
          pm_proj_eq_at gfd θ hnodupRegs hnone hext hmr (List.mem_append_right _ hp))
  have hpipe₀_c : ∀ p ∈ (keptPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (LeanDev.LLBCSharp.Generic.taintAbsIds ids b (substGState gfd.tyParams θ Ω₀)).abs,
        A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans = lowerDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro ⟨id_p, c⟩ hp
    have hp_fan : (fanoutAbsId id_p 0, c) ∈ (fanoutDagPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag := by
      rw [hpipe_map]
      have hz : ∀ (xs : List LLBCSharp.AbsId) (ys : List LLBC.RegionVar),
          (id_p, c) ∈ xs.zip ys → (fanoutAbsId id_p 0, c) ∈ (xs.map (fanoutAbsId · 0)).zip ys := by
        intro xs; induction xs with
        | nil => intro _ h; cases h
        | cons _ _ ih =>
          intro ys h; cases ys with
          | nil => cases h
          | cons _ ys =>
            exact (List.mem_cons.mp h).elim (fun heq => by cases heq; exact List.mem_cons_self)
              (fun htl => List.mem_cons_of_mem _ (ih ys htl))
      exact hz _ _ hp
    rw [hnest_eq] at hp_fan
    obtain ⟨pid, tp, r_tp, idx, hmem_zip, hzip_c, hid_eq, hne_list⟩ :=
      mem_fanoutDagPipeIds_zip_nested_inv pipeIds gfd.implicitRegions hlenPipe hp_fan
    rcases fanoutAbsId_inj hid_eq with ⟨rfl, rfl⟩
    have htp := mem_implicitRegions_iff.mp (List.of_mem_zip hmem_zip).2
    rcases allRegions_cases_of_validTySubst hval htp.1 with ⟨_, hr⟩ | ⟨c', _, hr⟩
    · rw [hr] at hzip_c; cases hzip_c
    · rw [hr] at hzip_c
      have hcz : ([c'] : List LLBC.RegionVar).eraseDups.zipIdx = [(c', 0)] := rfl
      rw [hcz, List.mem_singleton] at hzip_c; injection hzip_c with hcc _; subst hcc
      have hp_zip_snd : (id_p, r_tp) ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
        have hzm : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
            (id_p, (tp, r_tp)) ∈ xs.zip ys → (id_p, r_tp) ∈ xs.zip (ys.map Prod.snd) := by
          intro xs ys h; induction xs generalizing ys with
          | nil => cases h
          | cons _ _ ih =>
            cases ys with | nil => cases h | cons _ _ =>
              exact (List.mem_cons.mp h).elim (fun h1 => by cases h1; exact List.mem_cons_self)
                (fun h' => List.mem_cons_of_mem _ (ih h'))
        exact hzm hmem_zip
      obtain ⟨B, hB_mem, hBid, hBregs, hBprojs⟩ := hpipe₀ (id_p, r_tp) hp_zip_snd hne_list
      have hmr : mapRegion gfd.tyParams θ r_tp = [c] :=
        (mapRegion_implicit hnodupRegs hnone θ htp.1 htp.2.2).trans hr
      have hner : B.isErased gfd.tyParams θ = false := by simp [GRegionAbs.isErased, hBregs, hmr]
      let kept₀ := (Ω₀.abs.filter (fun X => !X.isErased gfd.tyParams θ)).map GRegionAbs.absId
      cases hsub : substGRegionAbs? gfd.tyParams θ kept₀ B with
      | none => simp [substGRegionAbs?, substGRegionAbsWith?, hner] at hsub
      | some A_c =>
        have hAc_mem : A_c ∈ (substGState gfd.tyParams θ Ω₀).abs :=
          List.mem_filterMap.mpr ⟨B, hB_mem, hsub⟩
        dsimp only [substGRegionAbs?, substGRegionAbsWith?] at hsub
        rw [hner] at hsub; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        have hAc_props : A_c.absId = id_p ∧ A_c.regions = [c] ∧
            A_c.projs.filter LLBCSharp.AbsProj.isPendingProjLoans = lowerDagPipeMap gfd.tyParams θ P_ext c := by
          subst hsub
          refine ⟨hBid, by simp [hBregs, hmr], ?_⟩
          dsimp only
          rw [filter_isPendingProjLoans_filterMap_substGAbsProj?, hBprojs, ← hpipe_map_eq]
          have hun := unmapRegion_implicit_eq hval_m hnd_id htp.1 htp.2.1 htp.2.2 (by rw [hr]; exact List.mem_cons_self)
          simp only [lowerFanoutDagPipeMap, hun]
          exact SingleRegBridge.list_filterMap_congr fun p hp =>
            (pm_proj_eq_at gfd θ hnodupRegs hnone hext hmr (List.mem_append_left _ hp)).symm
        cases b with
        | false => exact ⟨A_c, hAc_mem, hAc_props⟩
        | true =>
          refine ⟨LeanDev.LLBCSharp.Generic.taintAbsOf ids true A_c, ?_, ?_⟩
          · rw [LeanDev.LLBCSharp.Generic.taintAbsIds_true]; exact List.mem_map_of_mem hAc_mem
          · simp [hAc_props.1, hAc_props.2.1, hAc_props.2.2]
  have hnested_unfold : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∃ tp r_tp, (tp, r_tp) ∈ gfd.implicitRegions ∧ tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧
        tp.implicitRegion = some r_tp ∧ gfd.outerRegionsOfImplicit r_tp ≠ [] ∧
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [ρ] := by
    intro ρ hρ; rw [hnest_eq, List.mem_flatMap] at hρ
    rcases hρ with ⟨⟨tp, r_tp⟩, hm, hsub⟩
    have htp := mem_implicitRegions_iff.mp hm
    cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hsub
      have hmem := List.mem_eraseDups.mp hsub
      rcases allRegions_cases_of_validTySubst hval htp.1 with ⟨_, hr⟩ | ⟨c, _, hr⟩
      · rw [hr] at hmem; cases hmem
      · rw [hr, List.mem_singleton] at hmem; subst hmem
        exact ⟨tp, r_tp, hm, htp.1, htp.2.1, htp.2.2, fun h0 => by simp [h0] at he, hr⟩
    · simp [he] at hsub
  have hlinksValid : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∀ l ∈ lowerPipeLinks gfd.tyParams θ impLinks ρ,
        fd.hasNonStaticMutSignature = true ∨ (l.dataTy ρ).isSome = true := by
    intro ρ hρ l hl; rw [← hlinks_eq] at hl
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, hne, hr⟩ := hnested_unfold ρ hρ
    simp only [SubstInitFinalDagFanout.lowerPipeLinks,
      unmapRegion_implicit_eq hval_m hnd_id htp hnb hreg (by rw [hr]; exact List.mem_cons_self),
      List.mem_map] at hl
    rcases hl with ⟨gl, hgl, rfl⟩
    exact ((himpLinksValid (tp, r_tp) hm ρ hr hne gl hgl).1).imp_right
      dataTy_substGInternalLink_isSome_of_gLinkLLBCTy?
  have houter_links_c : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag →
      lowerPipeLinks gfd.tyParams θ impLinks ρ = [] := by
    intro ρ hnot; rw [← hlinks_eq]; dsimp only [SubstInitFinalDagFanout.lowerPipeLinks]
    cases hun : unmapRegion gfd.tyParams θ ρ with
    | none => rfl
    | some pair =>
      obtain ⟨htp, hnb, hreg, hmem_ρ⟩ := unmapRegion_some_mem hun
      have himp := mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩
      by_cases he : (gfd.outerRegionsOfImplicit pair.2).isEmpty
      · simp [houter_links pair.2 (.inr (List.isEmpty_iff.mp he))]
      · exfalso; exact hnot (hnest_eq ▸ List.mem_flatMap.mpr ⟨pair, himp, by simp [he, hmem_ρ]⟩)
  have hlinksOrder_c : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      LLBCSharp.InternalLink.mutBeforeSymProjDag (lowerPipeLinks gfd.tyParams θ impLinks ρ) = true := by
    intro ρ hρ; rw [← hlinks_eq]
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, _, hr⟩ := hnested_unfold ρ hρ
    simp only [SubstInitFinalDagFanout.lowerPipeLinks,
      unmapRegion_implicit_eq hval_m hnd_id htp hnb hreg (by rw [hr]; exact List.mem_cons_self)]
    exact mutBeforeSymProjDag_substGInternalLink_multi hval_m (hlinksOrder (tp, r_tp) hm)
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil_multi hval_m hnd_id hnone
    himp_complete hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
    hparamDag hretDag hexpNoNest hout htpOut
  have himp_symProj_cr : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      ∀ l ∈ impLinks p.2, match l with
        | .symProj _ τ => (substGTySym θ τ).containsRegion c = true | .mutLoan _ _ => True := by
    intro ⟨tp, r_tp⟩ hm c hc_mem l hl; cases l with
    | mutLoan _ _ => trivial
    | symProj σ τ =>
      by_cases h0 : gfd.outerRegionsOfImplicit r_tp = []
      · rw [houter_links r_tp (.inr h0)] at hl; cases hl
      · rcases allRegions_cases_of_validTySubst hval (mem_implicitRegions_iff.mp hm).1 with ⟨_, hr⟩ | ⟨_, _, hr⟩
        · rw [hr] at hc_mem; cases hc_mem
        · rw [hr, List.mem_singleton] at hc_mem; subst hc_mem
          exact (himpLinksValid (tp, r_tp) hm c hr h0 (.symProj σ τ) hl).2
  have hbig_noMut : ∀ p ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ impLinks p.2, match l with | .mutLoan _ _ => False | .symProj _ _ => True := by
    intro ⟨tp, _⟩ hm hgt
    rcases allRegions_cases_of_validTySubst hval (mem_implicitRegions_iff.mp hm).1 with ⟨_, hr⟩ | ⟨_, _, hr⟩
    · rw [hr] at hgt; cases hgt
    · rw [hr] at hgt; exact absurd hgt (Nat.not_lt_of_ge (Nat.le_refl 1))
  have hA_sig_fan := buildGenAbsList_subst_dag_fanout b absIds pipeIds mainImpIds
    A_ext P_ext M_ext impLinks hlenAbs hlenPipe hlenImp hnodupAll hval_m hnd_id hnodupRegs hnone
    himp_complete hnoStaticReg hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
    hparamDag hretDag hexpNoNest hout htpOut hA_exp hAe_meta hPe_meta hMe_meta houter_links hbig_noMut himp_symProj_cr
  dsimp only at hA_sig_fan
  let genAbs := buildGenAbsList gfd absIds pipeIds mainImpIds A_ext P_ext M_ext (fun _ => []) impLinks
  have hgen_nd : (genAbs.map GRegionAbs.absId).Nodup :=
    buildGenAbsList_absIds_nodup gfd absIds pipeIds mainImpIds A_ext P_ext M_ext impLinks
      hlenAbs hlenPipe hlenImp hnodupAll hnodupRegs
  have hgen_regs : ∀ B ∈ genAbs, ∃ r, B.regions = [r] ∧ (B.isImplicit = false → mapRegion gfd.tyParams θ r = [r]) := by
    intro B hB; dsimp only [genAbs, buildGenAbsList] at hB
    rcases List.mem_append.mp hB with hex | him
    · obtain ⟨⟨_, ρ⟩, hz, rfl⟩ := List.mem_map.mp hex
      exact ⟨ρ, rfl, fun _ => mapRegion_explicit hnodupRegs hnone θ (List.of_mem_zip hz).2⟩
    · obtain ⟨r_tp, _, hmem⟩ := List.mem_flatMap.mp him
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem; exact ⟨r_tp, rfl, fun h => by cases h⟩
      · rcases hmem with rfl | rfl <;> exact ⟨r_tp, rfl, fun h => by cases h⟩
  have hgen_projs : ∀ B ∈ genAbs, ∀ r, B.regions = [r] → ∀ c, mapRegion gfd.tyParams θ r = [c] →
      (B.isImplicit = false → B.projs.filterMap (substGAbsProjDedup? gfd.tyParams θ) =
        B.projs.filterMap (substGAbsProj? gfd.tyParams θ)) ∧
      (B.isImplicit = true → B.projs.filterMap (substGAbsProjAt? gfd.tyParams θ c) =
        B.projs.filterMap (substGAbsProj? gfd.tyParams θ)) := by
    intro B hB r hBr c hmr
    dsimp only [genAbs, buildGenAbsList] at hB
    have hlink_proj : ∀ {r_tp : LLBC.RegionVar}, r_tp ∈ gfd.implicitRegions.map Prod.snd →
        mapRegion gfd.tyParams θ r_tp = [c] →
        ∀ p ∈ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp) ++
              (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
          substGAbsProjAt? gfd.tyParams θ c p = substGAbsProj? gfd.tyParams θ p := by
      intro r_tp hr_mem hmr' p hp
      obtain ⟨⟨tp, r_tp'⟩, htp_mem, heq_r⟩ := List.mem_map.mp hr_mem
      dsimp only at heq_r; subst heq_r
      have htp := mem_implicitRegions_iff.mp htp_mem
      have hall : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] :=
        (mapRegion_implicit hnodupRegs hnone θ htp.1 htp.2.2).symm.trans hmr'
      have hc_in : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by rw [hall]; exact List.mem_cons_self
      rcases List.mem_append.mp hp with hp_p | hp_m
      · obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp_p
        cases l with
        | mutLoan _ _ => cases hpl
        | symProj σ τ =>
          simp only [GInternalLink.pipeProjs, List.mem_singleton] at hpl; subst hpl
          exact substGAbsProjAt?_eq_substGAbsProj?_of_singleton hmr' rfl
            (himp_symProj_cr (tp, r_tp') htp_mem c hc_in (.symProj σ τ) hl)
      · obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp_m
        cases l with
        | mutLoan _ _ => cases hpl
        | symProj σ τ =>
          simp only [GInternalLink.mainProjs, List.mem_singleton] at hpl; subst hpl
          exact substGAbsProjAt?_eq_substGAbsProj?_of_singleton hmr' rfl
            (himp_symProj_cr (tp, r_tp') htp_mem c hc_in (.symProj σ τ) hl)
    rcases List.mem_append.mp hB with hex | him
    · obtain ⟨⟨_, ρ⟩, hz, rfl⟩ := List.mem_map.mp hex
      injection hBr with hr_eq; subst hr_eq
      refine ⟨fun _ => SingleRegBridge.list_filterMap_congr fun p hp => ?_, fun h => by cases h⟩
      obtain ⟨_, _, rfl⟩ := initExternGenList_A_projs_adt hext ρ p hp
      exact substGAbsProjDedup?_eq_substGAbsProj?_of_singleton hval hmr rfl
    · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp him
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem; injection hBr with hr_eq; subst hr_eq
        refine ⟨(fun h => by cases h), fun _ => SingleRegBridge.list_filterMap_congr fun p hp => ?_⟩
        rcases List.mem_append.mp hp with h | h
        · exact pm_proj_eq_at gfd θ hnodupRegs hnone hext hmr (List.mem_append_right _ h)
        · exact hlink_proj hr_mem hmr p (List.mem_append_right _ h)
      · rcases hmem with rfl | rfl <;> (injection hBr with hr_eq; subst hr_eq)
        · refine ⟨(fun h => by cases h), fun _ => SingleRegBridge.list_filterMap_congr fun p hp => ?_⟩
          rcases List.mem_append.mp hp with h | h
          · exact pm_proj_eq_at gfd θ hnodupRegs hnone hext hmr (List.mem_append_left _ h)
          · exact hlink_proj hr_mem hmr p (List.mem_append_left _ h)
        · refine ⟨(fun h => by cases h), fun _ => SingleRegBridge.list_filterMap_congr fun p hp => ?_⟩
          rcases List.mem_append.mp hp with h | h
          · exact pm_proj_eq_at gfd θ hnodupRegs hnone hext hmr (List.mem_append_right _ h)
          · exact hlink_proj hr_mem hmr p (List.mem_append_right _ h)
  have hshift_gen := substGAbsListFanout_eq_map_shiftRegionAbs0 hval hgen_nd hgen_regs hgen_projs
  dsimp only at hshift_gen
  have htaint_lhs :
      (SubstInitFinalDagFanout.taintAllNoPureShr b { LLBCSharp.State.empty with
        abs := substGAbsListFanout false (fun _ => 0) gfd.tyParams θ genAbs }).abs =
      ((genAbs.filterMap (substGRegionAbs? gfd.tyParams θ
        ((genAbs.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId))).map
        (LeanDev.LLBCSharp.Generic.taintAbsNoPureShr b)).map shiftRegionAbs0 := by
    rw [hshift_gen]
    cases b with
    | false =>
      have hid : LeanDev.LLBCSharp.Generic.taintAbsNoPureShr false = id :=
        funext fun A => LeanDev.LLBCSharp.Generic.taintAbsNoPureShr_false A
      simp [hid]
    | true =>
      simp only [SubstInitFinalDagFanout.taintAllNoPureShr, ↓reduceIte, List.map_map]; rfl
  let dagCore := LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
    (flatAbsIds gfd θ absIds mainImpIds) (keptPipeIds gfd θ pipeIds)
    fd.outerRegionsOfInnerDag fd.outlives
    (fun ρ => (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
    (fun ρ => lowerDagPipeMap gfd.tyParams θ P_ext ρ ++
      (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
    (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).1 ++
      (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
    (fun ρ => (lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext ρ).2 ++
      (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
    (fun _ => []) (fun _ _ => []) (fun _ _ => []) b
  have hdag_congr :
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ P_ext ρ ++
          (SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1 ++
          (SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2 ++
          (SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b =
      dagCore.map shiftRegionAbs0 := by
    dsimp only [dagCore]
    rw [buildDagAbsList_map_shiftRegionAbs0, ← habs_map, ← hpipe_map, hlinks_eq, hpipe_map_eq]
    dsimp only [LLBCSharp.buildDagAbsList]
    refine SubstGInstSigFanout.flatMap_congr_mem _ _ fd.regions fun ρ hρ => ?_
    rw [hmain_map_eq ρ hρ]
  have hA_sig_core :
      (genAbs.filterMap (substGRegionAbs? gfd.tyParams θ
        ((genAbs.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId))).map
        (LeanDev.LLBCSharp.Generic.taintAbsNoPureShr b) = dagCore :=
    list_map_inj shiftRegionAbs0_inj (htaint_lhs.symm.trans (hA_sig_fan.trans hdag_congr))
  dsimp only [genAbs] at hA_sig_core
  rw [← hA_sig] at hA_sig_core
  have hΩ₁_eq := substGStateWith_finalSymState_taint false (fun _ => 0) b gfd θ
    (.bot gfd.retTy) A_sig dagCore hA_sig_core
  change LeanDev.LLBCSharp.Generic.taintAllNoPureShr b (substGState gfd.tyParams θ _) = _ at hΩ₁_eq
  rw [← hΩ₁] at hΩ₁_eq
  have hbot_eq : substGValWith false (fun _ => 0) θ (.bot gfd.retTy) = .bot fd.retTy := rfl
  rw [hΩ₁_eq, hbot_eq]
  have hnil_fl : ∀ {α β : Type _} (l : List α), l.flatMap (fun _ => ([] : List β)) = [] :=
    fun _ => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hnoStaticReg' : fd.regions.contains LLBCSharp.staticRegion = false := by
    rw [substGFunDecl_regions]; exact instRegions_not_contains_static θ hnoStaticReg
  have hretShape' : fd.retTy.staticShapeOk = true := substGTySym_staticShapeOk_multi hval_m hretShape
  have hparamShape' : ∀ p ∈ fd.params, p.2.staticShapeOk = true := fun ⟨_, _⟩ hp => by
    rw [substGFunDecl_params] at hp; obtain ⟨⟨_, gτ⟩, hg, heq⟩ := List.mem_map.mp hp; cases heq
    exact substGTySym_staticShapeOk_multi hval_m
      (List.all_eq_true.mp hparamShape gτ (List.mem_map.mpr ⟨(_, gτ), hg, rfl⟩))
  exact LLBCSharp.FinalSymDagPanic.mk (outlLinks := fun _ => []) hdag hself hlenPipe' hnodupAll'
    hpipe₀_c hlinksValid (fun c hc => (hremMatch c hc).symm) houter_links_c hlinksOrder_c
    (fun _ _ _ hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ _ hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ _ => rfl)
    (fun _ _ _ hrs => by rw [houtl_nil] at hrs; cases hrs)
    (fun _ _ => by dsimp only; rw [hnil_fl]; rfl)
    (fun _ _ => by dsimp only; rw [hnil_fl]; rfl)
    (noMutRemEmpty_panic_of_outlivesChildren_nil hparamShape' hretShape' houtl_nil)
    (by
      dsimp only [dagCore]; simp only [List.flatMap_nil]
      congr 1 <;> (funext ρ; rw [hnil_fl, hnil_fl]; simp only [List.append_nil]))
    hnoStaticReg' hretShape'

include hfin hlenAbs hnodupRegs hval hnd_id hnone himp_complete in
theorem substFinalSymPanic_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hni_nil : (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions = [])
    (hout_c : (substGFunDecl θ gfd).toSymbolicFunDecl.outlives = [])
    (hno_active_outer : ∀ p ∈ gfd.implicitRegions,
      (LLBCSharp.toSymbolicTy (θ p.1.id)).hasBorrows = true →
      gfd.outerRegionsOfImplicit p.2 = [])
    (Ω₀_c Ω'_c : LLBCSharp.State) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    LLBCSharp.FinalSymPanic fd (flatAbsIds gfd θ absIds (finalPanicMainImpIdsOf hfin))
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext) Ω₀_c Ω'_c
      (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω₁) := by
  intro fd
  have hval_m : ValidTySubstMulti gfd.tyParams gfd.regions θ := ValidTySubstMulti.of_validTySubst hval
  cases hfin with
  | @mk pipeIds mainImpIds impLinks A_sig _ hlenImp hnodupAll
      _ _ houter_links hA_sig hΩ₁ _ hnoStaticReg _ hretShape =>
  change LLBCSharp.FinalSymPanic fd (flatAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hA_sig_c := buildGenAbsList_subst_flat_ext expandRefMut loanOf gfd θ
    (pipeIds := pipeIds) (P_ext := P_ext) (impLinks := impLinks)
    hlenAbs hlenImp hnodupAll hnodupRegs hval hnd_id hnone himp_complete hext houter_links hno_active_outer
  dsimp only at hA_sig_c
  have hid_taint : LeanDev.LLBCSharp.Generic.taintAbsNoPureShr false = id :=
    funext fun A => LeanDev.LLBCSharp.Generic.taintAbsNoPureShr_false A
  have hA_sig_taint : (A_sig.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
      ((A_sig.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId))).map
        (LeanDev.LLBCSharp.Generic.taintAbsNoPureShr false) =
      ((flatAbsIds gfd θ absIds mainImpIds).zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext ρ).1,
          projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext ρ).2,
          noPureShr := !fd.isPureShrCallee }) := by
    rw [hid_taint, List.map_id, hA_sig]; exact hA_sig_c
  have hΩ₁_eq := substGStateWith_finalSymState_taint expandRefMut loanOf false gfd θ
    (.bot gfd.retTy) A_sig _ hA_sig_taint
  rw [LeanDev.LLBCSharp.Generic.taintAllNoPureShr_false, ← hΩ₁] at hΩ₁_eq
  have hbot_eq : substGValWith expandRefMut loanOf θ (.bot gfd.retTy) = .bot fd.retTy := rfl
  rw [hΩ₁_eq, hbot_eq]
  have hnoStaticReg' : fd.regions.contains LLBCSharp.staticRegion = false := by
    rw [substGFunDecl_regions]; exact instRegions_not_contains_static θ hnoStaticReg
  exact LLBCSharp.FinalSymPanic.mk rfl hni_nil hout_c hnoStaticReg'
    (substGTySym_staticShapeOk_multi hval_m hretShape)
end FinalPanicCore

end SubstPanicCore

export SubstPanicCore (keptImpMainIds flatAbsIds keptPipeIds dagAllAbsIds lowerFlatAbsMap
  lowerDagPipeMap lowerPipeLinks finalSymDagPanic_absIds_subset_init
  gInstSigPanic_erasedAbsEmptyVals instSigPanic_liftNoPureShr
  substGInstSigPanic substGInstSigPanic_liftNoPureShr gInstSigPanic_childOutTys_flat
  substFinalSymPanic_dag substFinalSymPanic_flat)

export SubstPanicFanout (finalPanicMainImpIdsOf finalPanicPipeIdsOf finalPanicImpLinksOf
  finalPanicSymRelOf remSlotTysPanicFor_eq_subtract_nil noMutRemEmpty_panic_of_outlivesChildren_nil)

end LeanDev.LLBCSharp.Generic
